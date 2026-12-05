"""Driver for the pilot: builds isolated worlds (one broker, one receiver, one pool tag each), runs the fault cases,
the seeded-fault (mutation) runs, the three traces and the overhead bench, and writes results/*.json.
Usage: pilot.py <case> [--runs N] [--par K]      cases: see CASES at the bottom; also: traces, bench."""
import os, sys, json, time, random, shutil, signal, subprocess, threading, argparse, statistics, zlib, traceback
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (CODE, ROOT, PY, now, call, send_and_drop, load_json, atomic_write_json, append_jsonl, read_wal,
                    read_jsonl, pool_procs, ps_rows, kill_pids, canon)
import catalog

RES = os.path.join(ROOT, "results")
DEFAULT_RULES = {"deposit": 10, "trial_cap": 2, "lock_window": 2, "cap_default": 4, "cap_overrides": {}}
DEFAULT_LEDGER = {"eps": 1000, "delta": 100, "allot": 40, "charge": 10}
DEFAULT_RC = {"grace_s": 0.3, "mem_cap_mb": 256, "poll_s": 0.05, "ps_every_s": 0.1, "sentinel_grace_s": 0.5}


class World:
    def __init__(self, case, idx, rules=None, ledger=None, rc=None, bugs_b=(), bugs_r=(), sync="full",
                 n_items=400, keep=False):
        self.case, self.idx, self.keep = case, idx, keep
        self.dir = os.path.join(ROOT, "worlds", case, "%04d" % idx)
        if os.path.exists(self.dir):
            shutil.rmtree(self.dir)
        for d in ("data", "keys", "runs", "canary", "census"):
            os.makedirs(os.path.join(self.dir, d))
        self.pool = "vp-%s-%04d-%s" % (case, idx, os.urandom(3).hex())
        self.cfg = {"pool": self.pool, "rules": dict(DEFAULT_RULES, **(rules or {})),
                    "ledger": dict(DEFAULT_LEDGER, **(ledger or {})), "receiver": dict(DEFAULT_RC, **(rc or {})),
                    "sync": sync, "bugs": {"broker": list(bugs_b), "receiver": list(bugs_r)},
                    "illustrative_values": True, "case": case, "idx": idx}
        atomic_write_json(os.path.join(self.dir, "config.json"), self.cfg, "none")
        with open(os.path.join(self.dir, "grant.key"), "wb") as f:
            f.write(os.urandom(32))
        catalog.make_dataset(os.path.join(self.dir, "data", "t0"), os.path.join(self.dir, "keys", "t0.json"),
                             seed=zlib.crc32(("%s-%d" % (case, idx)).encode()), n=n_items, m=3 * n_items)
        self.procs, self.ports, self.cl, self.seq = {}, {}, threading.Lock(), 0
        self.clog = os.path.join(self.dir, "client.jsonl")
        self.notes = {}

    # ---- servers ---------------------------------------------------------------------------------------------------
    def start(self, role, crash_at="", crash_n=1):
        env = {"VEIL_POOL": self.pool, "VEIL_ROLE": role, "PATH": "/usr/bin:/bin", "LANG": "C"}
        argv = [PY, "-I", "-B", os.path.join(CODE, role + ".py"), self.dir]
        if crash_at:
            argv += ["--crash-at", crash_at, "--crash-n", str(crash_n)]
        with open(os.path.join(self.dir, role + ".out"), "a") as out:
            p = subprocess.Popen(argv, env=env, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                 start_new_session=True, close_fds=True)
        end = now() + 20
        while True:
            d = load_json(os.path.join(self.dir, role + ".port"))
            if d and d.get("pid") == p.pid:
                break
            if p.poll() is not None or now() > end:
                raise RuntimeError("%s failed to start: %s" % (role, open(os.path.join(self.dir, role + ".out")).read()[-800:]))
            time.sleep(0.01)
        self.procs[role], self.ports[role] = p, d["port"]
        return p.pid

    def kill9(self, role):
        p = self.procs[role]
        try:
            os.kill(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()

    def dead(self, role):
        return self.procs[role].poll() is not None

    def restart_if_dead(self, role):
        if self.dead(role):
            self.procs[role].wait()
            self.start(role)
            return True
        return False

    # ---- the client ---------------------------------------------------------------------------------------------
    def newid(self, prefix):
        with self.cl:
            self.seq += 1
            return "%s%d" % (prefix, self.seq)

    def rpc(self, role, req, timeout=10.0, drop=False):
        t0, rep, err = now(), None, None
        try:
            if drop:
                send_and_drop(self.ports[role], req)
                err = "dropped by client"
            else:
                rep = call(self.ports[role], req, timeout)
        except (OSError, ValueError) as e:
            err = e.__class__.__name__
        with self.cl:
            append_jsonl(self.clog, {"to": role, "req": req, "rep": rep, "err": err, "t0": t0, "t1": now()})
        return rep

    def ev(self, op, **kw):
        rid = kw.pop("id", None) or self.newid(op[:2] + "-")
        return self.rpc("broker", dict(op=op, id=rid, **kw))

    def serve_req(self, p, w, task="catalog:t0", mode="restricted", term_s=20.0, deadline_s=10.0, rid=None):
        return {"op": "serve", "id": rid or self.newid("rq-"), "p": p, "w": w, "task": task, "mode": mode,
                "term_s": term_s, "deadline_s": deadline_s}

    def activate(self, grant, drop=False, timeout=10.0):
        return self.rpc("receiver", {"op": "activate", "grant": grant}, timeout=timeout, drop=drop)

    def setup(self, parties=(0, 1)):
        for p in parties:
            self.ev("post", p=p, x=self.cfg["rules"]["deposit"])

    def states(self):
        b = self.rpc("broker", {"op": "state"}) if "broker" in self.procs and not self.dead("broker") else None
        r = self.rpc("receiver", {"op": "state"}) if "receiver" in self.procs and not self.dead("receiver") else None
        return {"broker": b and b["state"], "receiver": r and {k: r[k] for k in ("active", "used", "revoked")}}

    def wait_idle(self, timeout=20.0, persistent_ok=False):
        end = now() + timeout
        while now() < end:
            r = self.rpc("receiver", {"op": "state"}, timeout=5)
            if r and not [a for a in r["active"] if not (persistent_ok and a["mode"] == "persistent")]:
                return True
            time.sleep(0.05)
        return False

    def census(self, label):
        subprocess.run([PY, "-I", "-B", os.path.join(CODE, "reconciler.py"), "census", self.dir, label], timeout=60)

    def finish(self, outcome="", extra=None):
        st = self.states()
        st["t"] = now()
        atomic_write_json(os.path.join(self.dir, "final_state.json"), st, "none")
        self.census("final")
        for role in ("broker", "receiver"):
            if role in self.procs and not self.dead(role):
                os.kill(self.procs[role].pid, signal.SIGTERM)
                try:
                    self.procs[role].wait(timeout=10)
                except subprocess.TimeoutExpired:
                    self.kill9(role)
        subprocess.run([PY, "-I", "-B", os.path.join(CODE, "reconciler.py"), "check", self.dir],
                       capture_output=True, timeout=300)
        rec = load_json(os.path.join(self.dir, "reconcile.json"), {})
        self.cleanup()
        res = {"run": self.idx, "world": self.dir, "pool": self.pool, "outcome": outcome,
               "counts": rec.get("counts", {"reconciler_failed": 1}), "boundary": rec.get("boundary_flags", 1),
               "flags": rec.get("flags", [])[:20], "stats": rec.get("stats", {}),
               "conformance": {k: v for k, v in rec.get("conformance", {}).items() if k != "ledger"}}
        res.update(extra or {})
        if not self.keep and res["boundary"] == 0 and self.idx >= 3:
            for d in ("data", "runs"):
                shutil.rmtree(os.path.join(self.dir, d), ignore_errors=True)
        return res

    def cleanup(self):
        for role, p in self.procs.items():
            if p.poll() is None:
                self.kill9(role)
        for _ in range(3):
            left = [r["pid"] for r in pool_procs(self.pool)]
            if not left:
                break
            kill_pids(left, signal.SIGKILL)
            time.sleep(0.1)


def grant_of(rep):
    return rep.get("grant") if rep and rep.get("ok") else None


# ==== the fault cases ==============================================================================================

def case_broker_kill9(i, bugs_b=(), point=None):
    variant = point or ["before_wal", "after_wal", "external"][i % 3]
    w = World("broker_kill9" if not bugs_b else "mut_" + "_".join(bugs_b), i, rules={"cap_default": 8},
              ledger={"allot": 200}, bugs_b=bugs_b)
    k = 1 + (i // 3) % 4
    w.start("broker", crash_at="" if variant == "external" else variant, crash_n=k)
    w.start("receiver")
    w.setup((0, 1))
    reqs = [w.serve_req(j % 2, 1) for j in range(6 if variant != "external" else 12)]
    replies, first, crashed = {}, {}, []
    if variant != "external":
        for rq in reqs:
            rep = w.rpc("broker", rq)
            first[rq["id"]] = rep
            if rep is None:
                # the broker died mid-request: wait for its exit, restart it, retry with the same ID
                # (harness fix of 4 Dec: the first version retried before the exit was visible)
                w.procs["broker"].wait(timeout=10)
                w.start("broker")
                crashed.append(rq["id"])
                rep = w.rpc("broker", rq)
            replies[rq["id"]] = rep
    else:
        bar = threading.Barrier(len(reqs) + 1)

        def client(rq):
            bar.wait()
            first[rq["id"]] = w.rpc("broker", rq, timeout=5)
        ths = [threading.Thread(target=client, args=(rq,)) for rq in reqs]
        for t in ths:
            t.start()
        bar.wait()
        time.sleep(random.uniform(0, 0.04))
        w.kill9("broker")
        for t in ths:
            t.join()
        w.start("broker")
        for rq in reqs:
            if first.get(rq["id"]) is None:
                crashed.append(rq["id"])
            replies[rq["id"]] = w.rpc("broker", rq)
    changed = 0
    for rid, rep in replies.items():
        f = first.get(rid)
        if f is not None and rep is not None and (f.get("ok") != rep.get("ok") or f.get("grant") != rep.get("grant")):
            changed += 1
        if grant_of(f) and grant_of(f) != grant_of(rep):
            w.activate(grant_of(f))           # the client uses the grant it was first given
        g = grant_of(rep)
        if g:
            w.activate(g)
    w.wait_idle()
    durable = sum(1 for rid in crashed if replies.get(rid) and replies[rid].get("replayed"))
    outcome = "%s: %d interrupted, %d durable before the crash, %d decided after restart" % (
        variant, len(crashed), durable, len(crashed) - durable)
    return w.finish(outcome, {"variant": variant, "interrupted": len(crashed), "durable": durable,
                              "retry_changed_reply": changed})


def case_receiver_kill(i, bugs_r=(), variant=None):
    variant = variant or ["after_intent", "after_spawn", "after_activated"][i % 3]
    w = World("receiver_kill" if not bugs_r else "mut_" + "_".join(bugs_r), i, bugs_r=bugs_r)
    w.start("broker")
    w.start("receiver", crash_at=variant, crash_n=1)
    w.setup((0,))
    g = grant_of(w.rpc("broker", w.serve_req(0, 1)))
    r1 = w.activate(g)
    w.procs["receiver"].wait(timeout=10)
    w.census("receiver_down")
    time.sleep(random.uniform(0, 0.3))
    w.start("receiver")
    r2 = w.activate(g)
    r3 = w.activate(g)
    w.wait_idle()
    outcome = "%s: first=%s retry=%s/%s second retry=%s" % (variant, r1 and r1.get("status"), r2 and r2.get("status"),
                                                           r2 and r2.get("state"), r3 and r3.get("status"))
    return w.finish(outcome, {"variant": variant})


def case_duplicate(i, bugs_r=()):
    w = World("duplicate" if not bugs_r else "mut_" + "_".join(bugs_r), i, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    g = grant_of(w.rpc("broker", w.serve_req(0, 1)))
    res = []
    bar = threading.Barrier(8)

    def deliver():
        bar.wait()
        r = w.activate(g)
        res.append(r and r.get("status"))
    ths = [threading.Thread(target=deliver) for _ in range(8)]
    for t in ths: t.start()
    for t in ths: t.join()
    for _ in range(2):
        time.sleep(0.05)
        r = w.activate(g); res.append(r and r.get("status"))
    w.wait_idle()
    r = w.activate(g); res.append(r and r.get("status"))
    n_act = res.count("activated")
    return w.finish("11 deliveries: %d activated, %d already" % (n_act, res.count("already")),
                    {"activated": n_act})


def case_race(i, bugs_b=(), variant=None):
    variant = variant or ["party_cap", "round_allot", "ledger_total"][i % 3]
    name = "race" if not bugs_b else "mut_" + "_".join(bugs_b)
    if variant == "party_cap":
        w = World(name, i, rules={"cap_default": 4}, ledger={"eps": 10 ** 6, "allot": 10 ** 5}, bugs_b=bugs_b)
    elif variant == "round_allot":
        w = World(name, i, rules={"cap_default": 4}, ledger={"allot": 50, "charge": 10}, bugs_b=bugs_b)
    else:
        w = World(name, i, rules={"cap_default": 4}, ledger={"eps": 1060, "delta": 100, "allot": 50, "charge": 10},
                  bugs_b=bugs_b)
    w.start("broker"); w.start("receiver")
    w.setup(tuple(range(8)))
    grants = []
    if variant == "party_cap":
        for _ in range(3):
            grants.append(grant_of(w.rpc("broker", w.serve_req(0, 1))))
        racers = [w.serve_req(0, 1) for _ in range(16)]
    elif variant == "round_allot":
        for p in range(4):
            grants.append(grant_of(w.rpc("broker", w.serve_req(p, 1))))
        racers = [w.serve_req(j % 8, 1) for j in range(16)]
    else:
        for _ in range(19):
            w.ev("tick")
        racers = [w.serve_req(j % 8, 1) for j in range(16)]
    bar = threading.Barrier(len(racers))
    out = {}

    def go(rq):
        bar.wait()
        out[rq["id"]] = w.rpc("broker", rq)
    ths = [threading.Thread(target=go, args=(rq,)) for rq in racers]
    for t in ths: t.start()
    for t in ths: t.join()
    won = [grant_of(r) for r in out.values() if grant_of(r)]
    after = 0
    if variant == "ledger_total":
        w.ev("tick")
        for j in range(4):
            if grant_of(w.rpc("broker", w.serve_req(j, 1))):
                after += 1
    for g in [x for x in grants if x] + won:
        w.activate(g)
    w.wait_idle()
    return w.finish("%s: %d of 16 racers granted for 1 unit left%s" % (
        variant, len(won), "; %d granted after the allowance ran out" % after if variant == "ledger_total" else ""),
        {"variant": variant, "granted": len(won), "granted_after_exhaustion": after})


def case_restart_both(i, bugs_b=(), bugs_r=(), variant=None):
    variant = variant or ["quick", "down_past_expiry"][i % 2]
    name = "restart_both" if not (bugs_b or bugs_r) else "mut_" + "_".join(list(bugs_b) + list(bugs_r))
    w = World(name, i, bugs_b=bugs_b, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0, 1, 2))
    w.activate(grant_of(w.rpc("broker", w.serve_req(0, 1))))
    lease = grant_of(w.rpc("broker", w.serve_req(1, 2, task="service:t0", mode="persistent", term_s=1.5)))
    w.activate(lease)
    w.ev("refer", p=2)
    w.ev("tick")
    w.activate(grant_of(w.rpc("broker", w.serve_req(0, 1))))
    time.sleep(0.2)
    before = w.states()
    w.census("before_restart")
    w.kill9("broker"); w.kill9("receiver")
    if variant == "quick":
        time.sleep(0.2)
    else:
        time.sleep(max(0.0, lease["expires_at"] + 1.2 - now()))
        w.census("while_down")
    w.start("broker"); w.start("receiver")
    after = w.states()
    append_jsonl(os.path.join(w.dir, "restarts.jsonl"), {"label": "restart_both", "before": before, "after": after})
    held = w.rpc("broker", w.serve_req(2, 1))
    over = w.rpc("broker", w.serve_req(0, 4))
    time.sleep(max(0.0, lease["expires_at"] + 1.2 - now()))
    w.census("after_expiry")
    w.wait_idle()
    return w.finish("%s: held party after restart %s; over-cap request %s" % (
        variant, "refused" if held and not held["ok"] else "SERVED", "refused" if over and not over["ok"] else "SERVED"),
        {"variant": variant, "held_refused": bool(held and not held["ok"]), "cap_refused": bool(over and not over["ok"])})


def case_retry(i, bugs_b=()):
    w = World("retry" if not bugs_b else "mut_" + "_".join(bugs_b), i, bugs_b=bugs_b)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    rq = w.serve_req(0, 1)
    w.rpc("broker", rq, drop=True)
    time.sleep(0.05)
    r1 = w.rpc("broker", rq)
    r2 = w.rpc("broker", rq)
    same = bool(r1 and r2 and r1.get("grant") == r2.get("grant") and r1.get("grant"))
    g = grant_of(r1)
    if r2 and grant_of(r2) and grant_of(r2) != g:
        w.activate(grant_of(r2))
    w.activate(g, drop=True)
    time.sleep(0.05)
    a1 = w.activate(g)
    w.wait_idle()
    a2 = w.activate(g)
    return w.finish("broker retries %s; receiver retries %s, %s" % (
        "same grant" if same else "DIFFERENT", a1 and a1.get("status"), a2 and a2.get("status")), {"same_grant": same})


def case_lease(i, bugs_b=(), bugs_r=(), variant=None):
    variant = variant or ["expire_service", "expire_outlive", "revoke_service", "revoke_outlive"][i % 4]
    name = "lease" if not (bugs_b or bugs_r) else "mut_" + "_".join(list(bugs_b) + list(bugs_r))
    w = World(name, i, bugs_b=bugs_b, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    kind = variant.split("_")[1]
    g = grant_of(w.rpc("broker", w.serve_req(0, 2, task=kind + ":t0", mode="persistent", term_s=1.2)))
    w.activate(g)
    time.sleep(0.3)
    w.census("during_lease")
    limit = g["expires_at"]
    if variant.startswith("revoke"):
        time.sleep(random.uniform(0.0, 0.4))
        w.rpc("broker", {"op": "revoke", "id": w.newid("rv-"), "gid": g["gid"]})
        limit = now()
    time.sleep(max(0.0, limit + 1.2 - now()))
    w.census("after_limit")
    w.wait_idle(timeout=5 if bugs_r else 20)
    return w.finish(variant, {"variant": variant})


def case_violation(i, bugs_r=(), variant=None):
    variant = variant or ["detach", "canary", "cpu_hog", "cpu_split", "mem_hog", "sleeper"][i % 6]
    w = World("violation" if not bugs_r else "mut_" + "_".join(bugs_r), i, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    g = grant_of(w.rpc("broker", w.serve_req(0, 1, task=variant + ":t0", deadline_s=2.0 if variant == "sleeper" else 10.0)))
    w.activate(g)
    time.sleep(0.15)
    w.census("during")
    w.wait_idle(timeout=20)
    time.sleep(1.2)
    w.census("after_end")
    ended = [x for x in read_wal(os.path.join(w.dir, "receiver.wal"))[0] if x["k"] == "ended"]
    vio = load_json(os.path.join(w.dir, "runs", g["gid"], "work", "violation.json"), {})
    reaped = [x for x in read_wal(os.path.join(w.dir, "receiver.wal"))[0] if x["k"] == "reaped"]
    how = ended[-1]["how"] if ended else "?"
    return w.finish("%s: ended %s%s%s" % (variant, how, "; canary " + vio.get("result", "") if vio else "",
                                          "; reaped %d" % sum(len(x["pids"]) for x in reaped) if reaped else ""),
                    {"variant": variant, "how": how})


def case_fuzz(i, bugs_b=()):
    """Random event lists, adversarial ones included, sent to the broker; the reconciler replays them through the
    reference semantics. Two kill -9 restarts at random points. Run 0 is the negative control of the statements."""
    rng = random.Random(1000 + i)
    if i == 0:
        w = World("fuzz", i, rules={"deposit": 0, "trial_cap": 1, "lock_window": 1, "cap_default": 1})
        w.start("broker")
        a = w.ev("post", p=0, x=1); b = w.rpc("broker", w.serve_req(0, 1))
        c = w.ev("withdraw", p=0, x=1); w.ev("tick"); d = w.ev("withdraw", p=0, x=1)
        ok = bool(a["ok"] and b["ok"] and not c["ok"] and d["ok"])
        return w.finish("negative control withdraw_at_once_false: first withdraw %s, after one tick %s" % (
            "refused" if not c["ok"] else "EXECUTED", "executed" if d["ok"] else "REFUSED"),
            {"variant": "negative_control", "control_ok": ok})
    w = World("fuzz", i, rules={"deposit": 3, "trial_cap": 2, "lock_window": 2, "cap_default": 3},
              ledger={"eps": 300, "delta": 20, "allot": 40, "charge": 10}, bugs_b=bugs_b)
    w.start("broker")
    kills = set(rng.sample(range(10, 110), 2))
    for k in range(120):
        p = rng.randrange(4)
        u = rng.random()
        if u < 0.10: req = {"op": "tick"}
        elif u < 0.25: req = {"op": "post", "p": p, "x": rng.randrange(0, 6)}
        elif u < 0.35: req = {"op": "withdraw", "p": p, "x": rng.randrange(0, 6)}
        elif u < 0.65: req = w.serve_req(p, rng.randrange(0, 4))
        elif u < 0.75: req = {"op": "refer", "p": p}
        elif u < 0.88: req = {"op": "resolve", "p": p, "c": rng.random() < 0.3}
        else: req = {"op": "exit", "p": p}
        req.setdefault("id", w.newid("fz-"))
        w.rpc("broker", req)
        if k in kills:
            before = w.states()
            w.kill9("broker"); w.start("broker")
            append_jsonl(os.path.join(w.dir, "restarts.jsonl"), {"label": "fuzz_kill_%d" % k, "before": before,
                                                                 "after": w.states()})
    return w.finish("120 random events, 2 restarts", {"variant": "random"})


# ==== seeded faults: the checker must find each ===================================================================

MUTATIONS = {
    "reply_before_wal": lambda i: case_broker_kill9(i, bugs_b=("reply_before_wal",), point="after_reply_before_wal"),
    "no_dedupe": lambda i: case_retry(i, bugs_b=("no_dedupe",)),
    "refill_on_restart": lambda i: case_restart_both(i, bugs_b=("refill_on_restart",), variant="quick"),
    "lose_holds_on_restart": lambda i: case_restart_both(i, bugs_b=("lose_holds_on_restart",), variant="quick"),
    "ignore_cap": lambda i: case_race(i, bugs_b=("ignore_cap",), variant="party_cap"),
    "refund_on_revoke": lambda i: case_lease(i, bugs_b=("refund_on_revoke",), variant="revoke_service"),
    "deny_after_issue": lambda i: case_retry(i, bugs_b=("deny_after_issue",)),
    "no_lock": lambda i: case_race(i, bugs_b=("no_lock",), variant="round_allot"),
    "trials_by_lease": lambda i: case_trials_by_lease(i),
    "no_used_check": lambda i: case_duplicate(i, bugs_r=("no_used_check",)),
    "no_expiry_check": lambda i: case_expired_delivery(i, bugs_r=("no_expiry_check",)),
    "no_reap": lambda i: case_violation(i, bugs_r=("no_reap",), variant="detach"),
    "no_sandbox": lambda i: case_violation(i, bugs_r=("no_sandbox",), variant="canary"),
    "no_kill_on_expiry+no_sentinel": lambda i: case_lease(i, bugs_r=("no_kill_on_expiry", "no_sentinel"),
                                                          variant="expire_outlive"),
    "no_sig_check": lambda i: case_forged(i, bugs_r=("no_sig_check",)),
    "no_sentinel": lambda i: case_restart_both(i, bugs_r=("no_sentinel",), variant="down_past_expiry"),
    "keep_sentinels": lambda i: case_receiver_kill(i, bugs_r=("keep_sentinels",), variant="after_activated"),
}


def case_trials_by_lease(i):
    w = World("mut_trials_by_lease", i, bugs_b=("trials_by_lease",))
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    w.ev("refer", p=0); w.ev("resolve", p=0, c=False)
    g = grant_of(w.rpc("broker", w.serve_req(0, 1)))
    w.ev("refer", p=0); w.ev("resolve", p=0, c=False)
    third = w.ev("refer", p=0)
    w.activate(g)
    w.wait_idle()
    return w.finish("third referral %s" % ("accepted" if third and third["ok"] else "refused"))


def case_expired_delivery(i, bugs_r=()):
    w = World("expired" if not bugs_r else "mut_" + "_".join(bugs_r), i, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    g = grant_of(w.rpc("broker", w.serve_req(0, 1, term_s=0.3)))
    time.sleep(0.5)
    r = w.activate(g)
    w.wait_idle()
    return w.finish("expired grant delivered: %s" % (r and r.get("status")))


def case_forged(i, bugs_r=()):
    w = World("forged" if not bugs_r else "mut_" + "_".join(bugs_r), i, bugs_r=bugs_r)
    w.start("broker"); w.start("receiver")
    w.setup((0,))
    t = now()
    fake = {"gid": "forged-%d" % i, "rid": "forged-%d" % i, "pool": w.pool, "p": 0, "w": 1, "round": 0,
            "mode": "restricted", "task": "catalog:t0", "issued_at": t, "expires_at": t + 20, "deadline_at": t + 10,
            "sig": "0" * 64}
    r = w.activate(fake)
    time.sleep(0.15)
    w.census("during")
    w.wait_idle()
    return w.finish("forged grant: %s" % (r and r.get("status")))


# ==== traces =======================================================================================================

def trace(name):
    w = World("trace_" + name, 0, n_items=2000, keep=True)
    steps = []
    if name == "accepted":
        w.start("broker"); w.start("receiver")
        w.setup((0, 1))
        rq = w.serve_req(0, 1, deadline_s=10.0)
        rep = w.rpc("broker", rq)
        a = w.activate(grant_of(rep))
        w.wait_idle()
    elif name == "denied":
        w.start("broker"); w.start("receiver")
        w.setup((0, 1))
        w.ev("refer", p=1)
        rq = w.serve_req(1, 1, deadline_s=10.0)
        rep = w.rpc("broker", rq)
        t = now()
        fake = {"gid": rq["id"], "rid": rq["id"], "pool": w.pool, "p": 1, "w": 1, "round": 0, "mode": "restricted",
                "task": "catalog:t0", "issued_at": t, "expires_at": t + 20, "deadline_at": t + 10, "sig": "0" * 64}
        a = w.activate(fake)
        time.sleep(0.3)
    else:
        w.start("broker", crash_at="after_wal", crash_n=1)
        w.start("receiver", crash_at="after_activated", crash_n=1)
        w.setup((0, 1))
        rq = w.serve_req(0, 1, task="catalog_slow:t0", deadline_s=10.0)
        r1 = w.rpc("broker", rq)
        w.procs["broker"].wait(timeout=10)
        w.start("broker")
        rep = w.rpc("broker", rq)
        a1 = w.activate(grant_of(rep))
        w.procs["receiver"].wait(timeout=10)
        w.census("receiver_down")
        w.start("receiver")
        a = w.activate(grant_of(rep))
        w.wait_idle()
    time.sleep(1.2)
    res = w.finish(name)
    return res


# ==== overhead =====================================================================================================

def pct(xs, q):
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(q * len(xs)))]


def bench(n=1000):
    out = {}
    for sync in ("full", "fsync"):
        w = World("bench_" + sync, 0, rules={"cap_default": 10 ** 9},
                  ledger={"eps": 10 ** 12, "delta": 0, "allot": 10 ** 11, "charge": 1}, sync=sync, keep=False)
        w.start("broker"); w.start("receiver")
        w.setup((0,))
        bt, rt, grants = [], [], []
        for j in range(n):
            rq = w.serve_req(0, 1, task="noop:t0", term_s=60, deadline_s=30)
            t0 = time.perf_counter(); rep = call(w.ports["broker"], rq); bt.append(time.perf_counter() - t0)
            grants.append(rep["grant"])
        for g in grants:
            t0 = time.perf_counter(); r = call(w.ports["receiver"], {"op": "activate", "grant": g})
            rt.append(time.perf_counter() - t0)
            assert r["status"] == "activated", r
        w.wait_idle(timeout=120)
        ended = [x for x in read_wal(os.path.join(w.dir, "receiver.wal"))[0] if x["k"] == "ended"]
        acts = {x["gid"]: x["ts"] for x in read_wal(os.path.join(w.dir, "receiver.wal"))[0] if x["k"] == "activated"}
        life = [x["ts"] - acts[x["gid"]] for x in ended]
        # baseline: the same sandboxed command started directly, no broker and no receiver
        base_spawn, base_life = [], []
        work = os.path.join(w.dir, "baseline"); os.makedirs(work, exist_ok=True)
        for j in range(200):
            argv = [PY, "-I", "-B", os.path.join(CODE, "launch.py"), "1", "--", "/usr/bin/sandbox-exec", "-p",
                    '(version 1)(allow default)(deny file-write* (require-not (subpath "%s")))(allow file-write* (literal "/dev/null"))(deny network*)' % work,
                    PY, "-I", "-B", os.path.join(CODE, "worker.py"), "noop", os.path.join(w.dir, "data", "t0"), work, "/dev/null"]
            env = {"VEIL_POOL": w.pool, "VEIL_GID": "baseline", "VEIL_ROLE": "worker", "PATH": "/usr/bin:/bin"}
            t0 = time.perf_counter(); pid = os.posix_spawn(PY, argv, env); t1 = time.perf_counter()
            os.waitpid(pid, 0); t2 = time.perf_counter()
            base_spawn.append(t1 - t0); base_life.append(t2 - t0)
        res = w.finish("bench")
        out[sync] = {"n": n, "broker_rtt_ms": {"median": 1000 * statistics.median(bt), "p95": 1000 * pct(bt, 0.95)},
                     "receiver_rtt_ms": {"median": 1000 * statistics.median(rt), "p95": 1000 * pct(rt, 0.95)},
                     "activation_to_end_ms": {"median": 1000 * statistics.median(life), "p95": 1000 * pct(life, 0.95)},
                     "baseline_spawn_call_ms": {"median": 1000 * statistics.median(base_spawn), "p95": 1000 * pct(base_spawn, 0.95)},
                     "baseline_spawn_to_exit_ms": {"median": 1000 * statistics.median(base_life), "p95": 1000 * pct(base_life, 0.95)},
                     "reconcile": {"boundary": res["boundary"], "counts": res["counts"]}}
    return out


# ==== running and summarizing ======================================================================================

CASES = {"broker_kill9": case_broker_kill9, "receiver_kill": case_receiver_kill, "duplicate": case_duplicate,
         "race": case_race, "restart_both": case_restart_both, "retry": case_retry, "lease": case_lease,
         "violation": case_violation, "fuzz": case_fuzz}


def run_many(name, fn, runs, par):
    t0 = now()
    results = []

    def one(i):
        try:
            return fn(i)
        except Exception:
            return {"run": i, "harness_error": traceback.format_exc()[-1500:], "counts": {}, "boundary": 0}
    with ThreadPoolExecutor(par) as ex:
        results = list(ex.map(one, range(runs)))
    agg = {"case": name, "runs": runs, "seconds": round(now() - t0, 1), "runs_with_boundary_flags": 0, "by_kind": {},
           "examples": {}, "outcomes": {}, "harness_errors": 0, "variants": {}}
    for r in results:
        if "harness_error" in r:
            agg["harness_errors"] += 1
        if r.get("boundary"):
            agg["runs_with_boundary_flags"] += 1
        v = r.get("variant", "")
        vv = agg["variants"].setdefault(v, {"runs": 0, "runs_with_boundary_flags": 0})
        vv["runs"] += 1
        vv["runs_with_boundary_flags"] += 1 if r.get("boundary") else 0
        for k, c in r.get("counts", {}).items():
            agg["by_kind"][k] = agg["by_kind"].get(k, 0) + c
            ex_ = agg["examples"].setdefault(k, [])
            if len(ex_) < 3:
                f = [x for x in r.get("flags", []) if x["kind"] == k][:1]
                ex_.append({"world": os.path.relpath(r.get("world", ""), ROOT), "id": f[0]["id"] if f else "",
                            "detail": f[0]["detail"] if f else ""})
        o = r.get("outcome", "harness error")
        agg["outcomes"][o] = agg["outcomes"].get(o, 0) + 1
    os.makedirs(RES, exist_ok=True)
    with open(os.path.join(RES, name + ".json"), "w") as f:
        json.dump({"summary": agg, "runs": results}, f, indent=1, sort_keys=True)
    print(json.dumps({k: agg[k] for k in ("case", "runs", "seconds", "runs_with_boundary_flags", "by_kind",
                                          "harness_errors")}, sort_keys=True))
    return agg


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("case")
    ap.add_argument("--runs", type=int, default=200)
    ap.add_argument("--par", type=int, default=4)
    a = ap.parse_args()
    if a.case == "traces":
        out = {n: trace(n) for n in ("accepted", "denied", "retried")}
        os.makedirs(RES, exist_ok=True)
        with open(os.path.join(RES, "traces.json"), "w") as f:
            json.dump(out, f, indent=1, sort_keys=True)
        print(json.dumps({n: {"boundary": r["boundary"], "counts": r["counts"]} for n, r in out.items()}))
    elif a.case == "bench":
        out = bench(a.runs)
        with open(os.path.join(RES, "bench.json"), "w") as f:
            json.dump(out, f, indent=1, sort_keys=True)
        print(json.dumps(out, indent=1))
    elif a.case.startswith("mut:"):
        m = a.case[4:]
        run_many("mut_" + m.replace("+", "_"), MUTATIONS[m], a.runs, a.par)
    else:
        run_many(a.case, CASES[a.case], a.runs, a.par)


if __name__ == "__main__":
    main()
