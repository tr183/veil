"""The broker: the runtime state machine of Veil.Broker plus the ledger of Section 5, behind a localhost socket.

Events (Broker_Statements.lean): tick, post p x, withdraw p x, serve p w, refer p, resolve p c, exit p. A request for
work is `serve p w`; when it is executed the broker issues a signed grant (a lease) whose ID is the request's
idempotency key. Every decision, refusals included, is written to a hash-chained write-ahead log and durably flushed
before it is applied or answered, so a crash or restart cannot reset a cap, a budget or a hold.

Ledger (Section 5; Veil.ledger): allowance L0 = eps - delta. Each round's allotment a_t = min(allot, L) is debited when
the round is entered (genesis for round 0, `tick` for later rounds) and never returned; the work admitted in round t is
charged `charge` per unit and must fit within a_t. All values are small illustrative integers (config.json).

Seeded faults (--bugs, for testing the checker only): reply_before_wal, no_dedupe, refill_on_restart,
lose_holds_on_restart, ignore_cap, refund_on_revoke, deny_after_issue, no_lock, trials_by_lease.
"""
import os, sys, json, time, threading, socketserver, signal, argparse, contextlib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (WAL, canon, now, sign_grant, call, atomic_write_json, load_json, crash_here)

LEAN_OPS = ("tick", "post", "withdraw", "serve", "refer", "resolve", "exit")


class Broker:
    def __init__(self, wdir, crash_at=None):
        self.wdir = wdir
        self.cfg = load_json(os.path.join(wdir, "config.json"))
        self.bugs = set(self.cfg.get("bugs", {}).get("broker", []))
        self.crash_at, self.crash_count = crash_at, {}
        r, l = self.cfg["rules"], self.cfg["ledger"]
        self.deposit, self.trial_cap, self.lock_window = r["deposit"], r["trial_cap"], r["lock_window"]
        self.cap_default, self.cap_over = r["cap_default"], r.get("cap_overrides", {})
        self.L0, self.allot_rule, self.charge = l["eps"] - l["delta"], l["allot"], l["charge"]
        with open(os.path.join(wdir, "grant.key"), "rb") as f:
            self.key = f.read()
        self.lock = threading.Lock() if "no_lock" not in self.bugs else contextlib.nullcontext()
        # state
        self.clock = 0
        self.parties = {}
        self.L = self.L0
        self.allot, self.spent = {}, {}
        self.grants, self.decided = {}, {}
        self.wal = WAL(os.path.join(wdir, "broker.wal"), self.cfg.get("sync", "full"))
        restarted = bool(self.wal.records)
        for rec in self.wal.records:
            self.apply(rec)
        if not restarted:
            self.apply(self.wal.append({"op": "genesis", "ts": now(), "L0": self.L0}))
        if restarted and "refill_on_restart" in self.bugs:
            self.L, self.spent = self.L0, {}
        if restarted and "lose_holds_on_restart" in self.bugs:
            for P in self.parties.values():
                P["pending"] = 0
        self.snapshot()
        threading.Thread(target=self.repush_revocations, daemon=True).start()

    # ---- the state ------------------------------------------------------------------------------------------------
    def party(self, p):
        if p not in self.parties:
            self.parties[p] = {"escrow": 0, "posted": 0, "returned": 0, "forfeited": 0, "pending": 0, "trials": 0,
                               "exited": False, "removed": False, "last_served": None, "used": {}}
        return self.parties[p]

    def cap(self, p, t):
        return self.cap_over.get("%d:%d" % (p, t), self.cap_default)

    def lock_passed(self, P):
        return P["last_served"] is None or P["last_served"] + self.lock_window <= self.clock

    def permitted(self, ev):
        """Lean `allowed`, re-written for this runtime, plus the ledger's round allotment for `serve`."""
        kind = ev[0]
        if kind == "tick":
            return True, ""
        P = self.parties.get(ev[1]) or {"escrow": 0, "pending": 0, "trials": 0, "exited": False, "removed": False,
                                         "last_served": None, "used": {}}
        held = P["pending"] > 0
        if kind == "post":
            if P["exited"]: return False, "exited"
            if P["removed"]: return False, "removed"
            if held: return False, "held"
            return True, ""
        if kind == "withdraw":
            if held: return False, "held"
            if ev[2] > P["escrow"]: return False, "exceeds escrow"
            if not self.lock_passed(P): return False, "lock window"
            return True, ""
        if kind == "serve":
            w = ev[2]
            if P["exited"]: return False, "exited"
            if P["removed"]: return False, "removed"
            if held: return False, "held"
            if P["trials"] >= self.trial_cap: return False, "trial cap"
            if P["escrow"] < self.deposit: return False, "no deposit"
            if w <= 0: return False, "w=0"
            if "ignore_cap" not in self.bugs:
                if P["used"].get(self.clock, 0) + w > self.cap(ev[1], self.clock): return False, "party cap"
                if self.spent.get(self.clock, 0) + w * self.charge > self.allot.get(self.clock, 0):
                    return False, "ledger"
            return True, ""
        if kind == "refer":
            return (True, "") if P["trials"] < self.trial_cap else (False, "trial cap")
        if kind == "resolve":
            return (True, "") if held else (False, "not held")
        if kind == "exit":
            if P["exited"]: return False, "exited"
            if P["removed"]: return False, "removed"
            if held: return False, "held"
            return True, ""
        return False, "unknown event"

    def execute(self, ev, rec):
        kind = ev[0]
        if kind == "tick":
            self.clock += 1
            a = min(self.allot_rule, self.L)
            self.L -= a
            self.allot[self.clock] = a
            return
        P = self.party(ev[1])
        if kind == "post":
            P["escrow"] += ev[2]; P["posted"] += ev[2]
        elif kind == "withdraw":
            P["escrow"] -= ev[2]; P["returned"] += ev[2]
        elif kind == "serve":
            P["used"][self.clock] = P["used"].get(self.clock, 0) + ev[2]
            P["last_served"] = self.clock
            self.spent[self.clock] = self.spent.get(self.clock, 0) + ev[2] * self.charge
            if "trials_by_lease" in self.bugs:
                P["trials"] = 0
        elif kind == "refer":
            P["pending"] += 1; P["trials"] += 1
        elif kind == "resolve":
            P["pending"] -= 1
            if ev[2]:
                P["forfeited"] += P["escrow"]; P["escrow"] = 0; P["removed"] = True
        elif kind == "exit":
            P["exited"] = True

    def apply(self, rec):
        op = rec["op"]
        if op == "genesis":
            a = min(self.allot_rule, self.L)
            self.L -= a
            self.allot[0] = a
        elif op == "revoke":
            g = self.grants.get(rec.get("gid"))
            if rec.get("ok") and g and g["status"] == "issued":
                g["status"] = "revoked"
                g["revoked_at"] = rec["ts"]
                if "refund_on_revoke" in self.bugs:
                    self.spent[g["round"]] = self.spent.get(g["round"], 0) - g["w"] * self.charge
                    P = self.party(g["p"])
                    P["used"][g["round"]] = P["used"].get(g["round"], 0) - g["w"]
        elif op in LEAN_OPS:
            if rec["id"] not in self.decided:
                self.decided[rec["id"]] = rec
            if rec["ok"]:
                self.execute(rec["ev"], rec)
            if rec.get("grant"):
                g = dict(rec["grant"])
                g["status"] = "issued"
                self.grants[g["gid"]] = g

    # ---- requests -------------------------------------------------------------------------------------------------
    def to_event(self, req):
        op = req["op"]
        if op == "tick": return ["tick"]
        if op in ("post", "withdraw"): return [op, int(req["p"]), int(req["x"])]
        if op == "serve": return ["serve", int(req["p"]), int(req["w"])]
        if op in ("refer", "exit"): return [op, int(req["p"])]
        if op == "resolve": return ["resolve", int(req["p"]), bool(req["c"])]
        raise ValueError(op)

    def reply_for(self, rec):
        return {"ok": rec["ok"], "id": rec["id"], "why": rec.get("why", ""), "grant": rec.get("grant"),
                "seq": rec["seq"], "replayed": True}

    def make_grant(self, req, rid, t):
        g = {"gid": rid, "rid": rid, "pool": self.cfg["pool"], "p": int(req["p"]), "w": int(req["w"]),
             "round": self.clock, "mode": req.get("mode", "restricted"), "task": req.get("task", ""),
             "issued_at": t, "expires_at": t + float(req.get("term_s", 20.0)),
             "deadline_at": t + float(req.get("deadline_s", 10.0))}
        g["sig"] = sign_grant(self.key, g)
        return g

    def handle(self, req, send):
        op = req.get("op")
        if op == "state":
            with self.lock:
                return {"ok": True, "state": self.export()}
        if op == "revoke":
            return self.revoke(req)
        if op not in LEAN_OPS:
            return {"ok": False, "why": "bad op"}
        rid = req["id"]
        with self.lock:
            if rid in self.decided and "no_dedupe" not in self.bugs:
                return self.reply_for(self.decided[rid])
            ev = self.to_event(req)
            ok, why = self.permitted(ev)
            t = now()
            rec = {"op": op, "id": rid, "ev": ev, "ok": ok, "why": why, "ts": t}
            if op == "serve" and ok:
                gid = rid if "no_dedupe" not in self.bugs or rid not in self.decided else rid + "~%d" % len(self.wal.records)
                rec["grant"] = self.make_grant(req, gid, t)
            if "no_lock" in self.bugs:
                time.sleep(0.005)
            if op == "serve":
                crash_here("before_wal", self.crash_at, self.crash_count)
            if "reply_before_wal" in self.bugs:
                send({"ok": ok, "id": rid, "why": why, "grant": rec.get("grant"), "seq": len(self.wal.records)})
                if op == "serve":
                    crash_here("after_reply_before_wal", self.crash_at, self.crash_count)
                rec = self.wal.append(rec)
                self.apply(rec)
                self.maybe_snapshot()
                return None
            rec = self.wal.append(rec)
            self.apply(rec)
            if op == "serve":
                crash_here("after_wal", self.crash_at, self.crash_count)
            if "deny_after_issue" in self.bugs and op == "serve" and ok:
                late = {"op": op, "id": rid, "ev": ev, "ok": False, "why": "late timeout", "ts": now(), "late": True}
                self.apply(self.wal.append(late))
            self.maybe_snapshot()
            return {"ok": rec["ok"], "id": rid, "why": rec["why"], "grant": rec.get("grant"), "seq": rec["seq"]}

    def revoke(self, req):
        with self.lock:
            rid, gid = req["id"], req["gid"]
            if rid in self.decided:
                return self.reply_for(self.decided[rid])
            g = self.grants.get(gid)
            ok = bool(g and g["status"] == "issued")
            rec = self.wal.append({"op": "revoke", "id": rid, "gid": gid, "ok": ok, "ts": now(),
                                   "why": "" if ok else "no issued grant"})
            self.decided[rid] = rec
            self.apply(rec)
            self.maybe_snapshot()
        if ok:
            threading.Thread(target=self.push_revoke, args=(gid,), daemon=True).start()
        return {"ok": ok, "id": rid, "seq": rec["seq"]}

    def push_revoke(self, gid, deadline_s=30.0):
        end = now() + deadline_s
        while now() < end:
            port = load_json(os.path.join(self.wdir, "receiver.port"))
            if port:
                try:
                    r = call(port["port"], {"op": "revoke", "gid": gid}, timeout=2.0)
                    if r.get("ok"):
                        return
                except OSError:
                    pass
            time.sleep(0.1)

    def repush_revocations(self):
        for g in list(self.grants.values()):
            if g["status"] == "revoked" and g["expires_at"] > now():
                threading.Thread(target=self.push_revoke, args=(g["gid"],), daemon=True).start()

    # ---- persistence of a snapshot (the reconciler compares it with an independent replay) --------------------
    def export(self):
        parties = {}
        for p, P in sorted(self.parties.items()):
            d = dict(P)
            d["used"] = {str(t): u for t, u in sorted(P["used"].items()) if u != 0}
            parties[str(p)] = d
        account = sorted(g["gid"] for g in self.grants.values() if g["status"] == "issued" and g["expires_at"] > now())
        return {"seq": len(self.wal.records) - 1, "clock": self.clock, "parties": parties,
                "ledger": {"L0": self.L0, "L": self.L, "allot": {str(k): v for k, v in sorted(self.allot.items())},
                           "spent": {str(k): v for k, v in sorted(self.spent.items()) if v != 0}},
                "grants": {gid: {"status": g["status"], "p": g["p"], "w": g["w"], "round": g["round"],
                                 "expires_at": g["expires_at"]} for gid, g in sorted(self.grants.items())},
                "account": account}

    def snapshot(self):
        atomic_write_json(os.path.join(self.wdir, "broker_state.json"), self.export(), self.cfg.get("sync", "full"))

    def maybe_snapshot(self):
        if len(self.wal.records) % 10 == 0:
            self.snapshot()


class Server(socketserver.ThreadingTCPServer):
    allow_reuse_address = True
    daemon_threads = True


class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        line = self.rfile.readline()
        if not line:
            return
        try:
            req = json.loads(line)
        except ValueError:
            return

        def send(obj):
            try:
                self.wfile.write((canon(obj) + "\n").encode())
                self.wfile.flush()
            except OSError:
                pass
        try:
            rep = self.server.app.handle(req, send)
        except Exception as e:  # report, never crash the server on a bad request
            rep = {"ok": False, "why": "error: %s" % e}
        if rep is not None:
            send(rep)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("wdir")
    ap.add_argument("--crash-at", default="")
    ap.add_argument("--crash-n", type=int, default=1)
    a = ap.parse_args()
    crash = {"point": a.crash_at, "n": a.crash_n} if a.crash_at else None
    app = Broker(a.wdir, crash)
    srv = Server(("127.0.0.1", 0), Handler)
    srv.app = app

    def on_term(signum, frame):
        with app.lock:
            app.snapshot()
        os._exit(0)
    signal.signal(signal.SIGTERM, on_term)
    atomic_write_json(os.path.join(a.wdir, "broker.port"), {"pid": os.getpid(), "port": srv.server_address[1]}, "none")
    srv.serve_forever(poll_interval=0.05)


if __name__ == "__main__":
    main()
