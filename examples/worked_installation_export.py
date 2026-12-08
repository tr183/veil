"""Worked numbers for Appendix D (a worked installation). Standard library only. Run: python3 -I worked_installation.py

One laboratory; one class of consequential actions: the outbound tool calls of agents that run on the laboratory's
model. Every such call passes the laboratory's egress gateways (two sites, G1 and G2), which execute signed leases
and make no decision. The decisions and the ledger are held by N = 7 seats of independent operators; a new state of
the registry needs Q = 5 of their signatures. Each seat runs the same admission kernel, a transcription of
`Veil.KernelLimits.step`; an auditor replays the log through a second, separately written transcription.

Inputs taken from the paper (Section 10's worked round): gamma = 1/1000 per unit of exposure, blind-round bound
s = 1/100, rho_A = 77/500, k = 2 authorizers, so iota = s + (1 - s) rho_A^2 = 836971/25,000,000; records of 1e-7 and
1e-5 per unit; no-record bound u_0 = 1e-5; allowance L_0 = 9/1000 at tolerance 1/100 and delta = 1/1000; the
allotment 9/100,000 a round. The escape bound uses Proposition 7.1 with rho_A <= qbar + pi_1 (draws independent
outside blind rounds), so the bottleneck's certificates are those on pi_1, s and f_A.

NEW inputs, illustrative only: a unit of exposure is 10,000 outbound calls; a round is one day; eight tenants (the
parties), T1-T6 with records of 1e-7 per unit, T7 with 1e-5, T8 a newcomer at u_0; their stated demands; delta split
as delta_stat = delta_str = 1/2000; the seats N = 7, Q = 5; the events of rounds 1 to 5.

Because the laboratory's agents all run one lineage that may itself be adversarial (m_L = n_L = 1, Proposition 6.3),
the class is charged at every party (Proposition 6.5): m = n, and the deliberate term is c times all the work. In the
kernel this is `Veil.KernelLimits` with m = n and threshold 0, whose certificate is then sum_p (c + u_p) e_p.
"""
from fractions import Fraction as F
import hashlib
import hmac
import itertools

# ------------------------------------------------------------------------------------------------ inputs
gamma = F(1, 1000)
s_bar = F(1, 100)
rho_A = F(77, 500)
k = 2
iota = s_bar + (1 - s_bar) * rho_A ** k
c_unit = gamma * iota                       # c = gamma * iota, per unit of exposure
CALLS_PER_UNIT = 10_000                     # NEW: a unit of exposure is 10,000 outbound calls
HAZ = F(1, 10 ** 15)                        # the kernel's unit of hazard
assert iota == F(836971, 25_000_000)

def to_int(x):
    """A certified hazard per call, in the kernel's unit; exact here, so no rounding up is needed."""
    q = x / CALLS_PER_UNIT / HAZ
    assert q.denominator == 1, q
    return q.numerator

c = to_int(c_unit)
u_unit = [F(1, 10 ** 7)] * 6 + [F(1, 10 ** 5), F(1, 10 ** 5)]   # T1..T6, T7, T8 (newcomer at u_0)
u = [to_int(x) for x in u_unit]
n = 8
m = n                                       # class charged at every party (Proposition 6.5)
eps = F(1, 100)
delta_stat, delta_str = F(1, 2000), F(1, 2000)
delta = delta_stat + delta_str
L0 = eps - delta
a_round = F(9, 100_000)
L0_int = (L0 / HAZ).numerator
a_int = (a_round / HAZ).numerator
names = [f"T{p + 1}" for p in range(n)]
LOAD_CERT = 25_000                          # NEW: detection certified by plants graded at up to 25,000 calls a round
EPS_W = F(1, 100)                           # wrongful-finding budget for each party's lifetime (Section 7's worked value)

print("== Inputs")
print(f"iota = {iota} = {float(iota):.8f}; c = gamma*iota = {c_unit} per unit = {float(c_unit):.6e}")
print(f"kernel units: exposure in calls (1 unit = {CALLS_PER_UNIT} calls), hazard in 1e-15")
print(f"  c = {c} per call; u = {u} per call")
print(f"  c + u_p = {[c + x for x in u]} per call")
print(f"eps = {eps}; delta = delta_stat + delta_str = {delta_stat} + {delta_str} = {delta}; L0 = {L0}")
print(f"L0 = {L0_int} (1e-15); allotment a_t = {a_round} = {a_int} (1e-15); rounds the allowance lasts at a_t: "
      f"{L0 / a_round}")

# delta_stat: half to the bottleneck's certificates, the r-th registered at delta_stat/(2r(r+1)) (pi_1, s_bar, f_A for
# the one class; the rest kept for certifying a closed class again), half to the p-th party to enter at
# delta_stat/(2p(p+1)) (Section 10, step 1)
cert = {}
BOTTLENECK = ["C-pi1", "C-s", "C-fA"]
for r, nm in enumerate(BOTTLENECK, start=1):
    cert[nm] = delta_stat / (2 * r * (r + 1))
for p in range(n):
    cert[f"C-u-{names[p]}"] = delta_stat / (2 * (p + 1) * (p + 2))
print("== Confidence allowances (charged once, when the certificate is registered)")
for nm, d in cert.items():
    print(f"  {nm:8s} {d}")
parties_total = sum(cert[f'C-u-{x}'] for x in names)
bott_total = sum(cert[x] for x in BOTTLENECK)
print(f"  sum over the three bottleneck bounds = {bott_total}; kept for the bottleneck's later certificates = "
      f"{delta_stat / 2 - bott_total}")
print(f"  over the eight parties = {parties_total}; kept for later entrants = {delta_stat / 2 - parties_total}")
print(f"  total charged = {sum(cert.values())} <= delta_stat = {delta_stat}: {sum(cert.values()) <= delta_stat}")

# ------------------------------------------------------------------------------------------------ the kernel
def lp_cost(theta, e):
    """`Veil.KernelLimits.lpCost`: c*(m*theta + sum (e_p - theta)^+) + sum u_p e_p."""
    return c * (m * theta + sum(max(x - theta, 0) for x in e)) + sum(up * x for up, x in zip(u, e))

def fresh():
    return dict(remaining=L0_int, spent=0, allot=0, thr=0, lim=[0] * n, dem=[0] * n, exp=[0] * n,
                held=[False] * n, gone=[False] * n)

def step(s, ev):
    """Transcription of `Veil.KernelLimits.step`. None is a refusal; a refused event changes nothing."""
    kind = ev[0]
    if kind == "newRound":
        _, a, theta, e, D = ev
        if a <= s["remaining"] and lp_cost(theta, e) <= a:
            t = dict(s)
            t.update(remaining=s["remaining"] - a, spent=s["spent"] + a, allot=a, thr=theta, lim=list(e),
                     dem=list(D), exp=[0] * n)
            return t
        return None
    if kind == "admit":
        _, p, x = ev
        if not s["held"][p] and not s["gone"][p] and s["exp"][p] + x <= min(s["dem"][p], s["lim"][p]):
            t = dict(s); t["exp"] = list(s["exp"]); t["exp"][p] += x
            return t
        return None
    if kind == "refer":
        t = dict(s); t["held"] = list(s["held"]); t["held"][ev[1]] = True
        return t
    if kind == "resolve":
        t = dict(s); t["held"] = list(s["held"]); t["held"][ev[1]] = False
        return t
    if kind == "exit":
        p = ev[1]
        if not s["held"][p]:
            t = dict(s); t["gone"] = list(s["gone"]); t["gone"][p] = True
            return t
        return None
    raise ValueError(kind)

def common_cap(D, active):
    """Proposition 10.1 in the kernel's units: the largest integer theta with sum (c+u_p) min(D_p, theta) <= a."""
    lo, hi = 0, max(D)
    def cost(th):
        return sum((c + u[p]) * min(D[p], th) for p in range(n) if active[p])
    if cost(hi) <= a_int:
        return hi
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cost(mid) <= a_int:
            lo = mid
        else:
            hi = mid - 1
    return lo

# ------------------------------------------------------------------------------------------------ the log
SEATS = [f"S{i}" for i in range(1, 8)]
N_SEATS, Q = 7, 5
KEYS = {sd: hashlib.sha256(("seat-key-" + sd).encode()).digest() for sd in SEATS}

def state_digest(s):
    return hashlib.sha256(repr(sorted(s.items())).encode()).hexdigest()

log = []          # the registry: an append-only list of entries, each signed by a quorum
seat_state = {sd: fresh() for sd in SEATS}
seat_up = {sd: True for sd in SEATS}
prev_hash = "0" * 64

def append(entry, kernel_event=None, signers=None):
    """Each live seat applies the event with its own kernel and signs the entry (with the state it computed) if it
    accepts; the entry stands only with Q signatures on the same state."""
    global prev_hash
    entry = dict(entry)
    entry["prev"] = prev_hash
    sigs = {}
    states = {}
    for sd in SEATS:
        if not seat_up[sd] or (signers is not None and sd not in signers):
            continue
        st = seat_state[sd]
        if kernel_event is not None:
            new = step(st, kernel_event)
            if new is None:
                continue
        else:
            new = st
        dg = state_digest(new)
        body = repr((entry["prev"], entry["kind"], entry.get("event"), dg)).encode()
        sigs[sd] = (dg, hmac.new(KEYS[sd], body, hashlib.sha256).hexdigest())
        states[sd] = new
    by_digest = {}
    for sd, (dg, _) in sigs.items():
        by_digest.setdefault(dg, []).append(sd)
    best = max(by_digest.items(), key=lambda kv: len(kv[1])) if by_digest else (None, [])
    if len(best[1]) >= Q:
        entry["state"] = best[0]
        entry["sigs"] = {sd: sigs[sd][1] for sd in best[1]}
        entry["dissent"] = sorted(sd for sd in sigs if sd not in best[1])
        for sd in best[1]:
            seat_state[sd] = states[sd]
        if kernel_event is not None:
            s = states[best[1][0]]
            entry["remaining"], entry["spent"] = s["remaining"], s["spent"]
        entry["hash"] = hashlib.sha256(repr(sorted((k2, str(v)) for k2, v in entry.items())).encode()).hexdigest()
        prev_hash = entry["hash"]
        log.append(entry)
        return True, entry
    return False, entry

def quorum_state():
    for sd in SEATS:
        if seat_up[sd]:
            return seat_state[sd]

# ------------------------------------------------------------------------------------------------ installation
for nm, d in cert.items():
    ok, _ = append(dict(kind="registerCertificate", event=(nm, str(d)), round=None))
    assert ok

hist = []          # per round: (t, theta, limits, admitted, C(e), a, remaining)

def open_round(t, D, active, extra_note=""):
    theta = common_cap(D, active)
    lim = [min(D[p], theta) if active[p] else 0 for p in range(n)]
    dem = [D[p] if active[p] else 0 for p in range(n)]
    ev = ("newRound", a_int, 0, lim, dem)
    ok, e = append(dict(kind="newRound", event=(t, a_int, 0, tuple(lim), tuple(dem)), round=t,
                        certs=BOTTLENECK + [f"C-u-{names[p]}" for p in range(n) if active[p]],
                        version="rules v1 / config 9f3a.. / kernel build b17.."), ev)
    assert ok
    return theta, lim

def admit(t, p, x, gw, rid):
    ok, e = append(dict(kind="admit", event=(t, p, x), round=t, gateway=gw, request=rid), ("admit", p, x))
    return ok

def show_round(t, theta, lim, note=""):
    s = quorum_state()
    ce = c * sum(s["exp"]) + sum(up * x for up, x in zip(u, s["exp"]))
    hist.append((t, theta, list(lim), list(s["exp"]), ce, s["allot"], s["remaining"]))
    print(f"round {t}: cap theta* = {theta} calls = {F(theta, CALLS_PER_UNIT)} units; limits {lim}")
    full = [q for q in range(n) if lim[q] and lim[q] < theta]
    capped = [q for q in range(n) if lim[q] == theta]
    real = (a_int - sum((c + u[q]) * lim[q] for q in full)) / F(sum(c + u[q] for q in capped))
    print(f"  in the reals theta* = {float(real):.2f} calls; served below it in full: {[names[q] for q in full]}")
    print(f"  admitted {s['exp']} (total {sum(s['exp'])} calls)")
    print(f"  certified hazard C(e) = sum (c+u_p) e_p = {ce} <= a_t = {s['allot']}: {ce <= s['allot']}"
          f"  (= {float(ce * HAZ):.6e})")
    print(f"  load {sum(s['exp'])} calls within the certified load {LOAD_CERT}: {sum(s['exp']) <= LOAD_CERT}")
    print(f"  remaining L = {s['remaining']} = {F(s['remaining']) * HAZ}  spent = {s['spent']}" + note)

D0 = [5000, 1500, 6000, 4000, 8000, 3500, 5000, 9000]   # NEW: stated demands, calls a round
ALL = [True] * n
print("== Round 0: every tenant served")
theta, lim = open_round(0, D0, ALL)
rid = 0
for p in range(n):
    for gw, part in (("G1", lim[p] // 2), ("G2", lim[p] - lim[p] // 2)):
        rid += 1
        assert admit(0, p, part, gw, f"r{rid}")
print(f"  leases: each limit split as evenly as whole calls allow, e.g. {lim[0]} = {lim[0] // 2} (G1) + "
      f"{lim[0] - lim[0] // 2} (G2); a gateway executes a call only under an unspent lease and the call's own "
      f"authorization by its k = {k} drawn authorizers")
show_round(0, theta, lim)

print("== Round 1: T3 referred mid-round, then held")
theta, lim = open_round(1, D0, ALL)
for p in range(n):
    rid += 1
    assert admit(1, p, lim[p] // 2, "G1", f"r{rid}")
ok, _ = append(dict(kind="refer", event=(1, 2), round=1, case="K-1"), ("refer", 2))
assert ok
rid += 1
r_admit = admit(1, 2, 100, "G2", f"r{rid}")
ok_exit, _ = append(dict(kind="exit", event=(1, 2), round=1), ("exit", 2))
print(f"  after referral: T3's request for 100 more calls admitted? {r_admit}; T3's exit admitted? {ok_exit} "
      f"(held_blocks)")
for p in range(n):
    if p == 2:
        continue
    rid += 1
    assert admit(1, p, lim[p] - lim[p] // 2, "G2", f"r{rid}")
print(f"  round 1 leases in two tranches: the G1 halves before the referral, the G2 halves after; T3's G2 tranche of "
      f"{lim[2] - lim[2] // 2} calls is never issued, and its limit stays charged")
show_round(1, theta, lim, "  (T3's work stops at the hold; its unused limit is not credited)")

print("== Round 2: T3 held, not served; finding; T3 removed")
active = list(ALL); active[2] = False
theta, lim = open_round(2, D0, active)
for p in range(n):
    if active[p]:
        rid += 1
        assert admit(2, p, lim[p], "G1" if p % 2 == 0 else "G2", f"r{rid}")
# Section 7's two steps: the panel's finding restricts at once and reversibly (T3 held, limit 0); forfeit and removal
# only after a second, independent method confirms on fresh evidence; the trial is charged from eps_W
ok, _ = append(dict(kind="trialCharge", event=("T3", 1, str(EPS_W / (1 * 2))), round=2, case="K-1"))
assert ok
ok, _ = append(dict(kind="panelFinding", event=("T3",), round=2, case="K-1", step=1,
                    effect="reversible restriction: held, limit 0"))
assert ok
ok, _ = append(dict(kind="confirm", event=("T3",), round=2, case="K-1", step=2,
                    method="second method, fresh evidence, judgment committed before seeing step 1"))
assert ok
ok, _ = append(dict(kind="resolve", event=(2, 2), round=2, case="K-1", outcome="finding"), ("resolve", 2))
assert ok
ok, _ = append(dict(kind="exit", event=(2, 2), round=2, note="removed by confirmed finding"), ("exit", 2))
assert ok
ok, _ = append(dict(kind="depositForfeited", event=("T3",), round=2))
assert ok
ok, _ = append(dict(kind="archive", event=("T3",), round=2,
                    custody="T3's configurations and stores sealed under the seats' quorum; credentials revoked"))
assert ok
print(f"  T3's trial charged eps_W/(1*2) = {EPS_W / 2}, half of its lifetime eps_W = {EPS_W}; finding in two steps "
      f"(panel, then confirmation); deposit forfeited; T3's state archived")
show_round(2, theta, lim, "  (finding: T3 removed, deposit forfeited; the ledger is not credited)")

print("== Round 3: T3 gone; a stale lease replayed; a request outside the qualified strata")
theta, lim = open_round(3, D0, active)
rid += 1
r_stale = admit(3, 2, 500, "G1", f"r{rid}")
print(f"  stale lease for T3 admitted? {r_stale} (gone_blocks)")
for p in range(n):
    if active[p]:
        rid += 1
        assert admit(3, p, lim[p], "G1" if p % 2 == 0 else "G2", f"r{rid}")
# T6 asks for one call through a tool whose template no certificate covers (an unsupported stratum, u_z = 1)
for w in (F(1), F(1, 1000), F(1, 10 ** 6)):
    per_call = (1 - w) * F(c + u[5]) * HAZ + w * 1
    print(f"  stratum debit for one call with weight w = {w}: (1-w)(c+u_6) + w = {float(per_call):.6e}; "
          f"rounds of allotment it would take: {float(per_call / a_round):.4g}")
w_max = (a_round - F(c + u[5]) * HAZ) / (1 - F(c + u[5]) * HAZ)
print(f"  one call fits a whole round's allotment only while w <= {float(w_max):.6e}")
ok, _ = append(dict(kind="deskRefusal", event=(3, 5, "tool template not registered"), round=3,
                    fallback="queued for the tenant's own staff; reported as refused work"))
assert ok
show_round(3, theta, lim)

print("== Round 4: site A loses power (G1, S1, S2 down); restarts")
theta, lim = open_round(4, D0, active)
for p in (0, 1, 3):
    rid += 1
    assert admit(4, p, lim[p], "G1", f"r{rid}")
seat_up["S1"] = seat_up["S2"] = False
print(f"  seats up: {sum(seat_up.values())} (quorum {Q}); new entries can still be signed; G1 is down, so its "
      f"leases wait and new leases go to G2")
for p in (4, 5):
    rid += 1
    assert admit(4, p, lim[p], "G2", f"r{rid}")
dup = f"r{rid}"
print(f"  duplicate delivery of {dup} to G2: one commitment (recognized by its request identifier, not logged again)")
# S6 restarts by replaying the signed log through its kernel; S2 (seeded fault) reloads its configuration
s1 = fresh()
for e in log:
    if e["kind"] in ("newRound", "admit", "refer", "resolve", "exit"):
        ev = {"newRound": lambda x: ("newRound", x[1], x[2], list(x[3]), list(x[4])),
              "admit": lambda x: ("admit", x[1], x[2]), "refer": lambda x: ("refer", x[1]),
              "resolve": lambda x: ("resolve", x[1]), "exit": lambda x: ("exit", x[1])}[e["kind"]](e["event"])
        s1 = step(s1, ev)
        assert s1 is not None
print(f"  S1 replays the log: remaining {s1['remaining']}, state equals the quorum's: "
      f"{state_digest(s1) == state_digest(quorum_state())}")
seat_state["S1"] = s1
qs = quorum_state()
s2 = fresh()   # seeded fault: a restart from the installation's configuration, as if nothing had been allotted
s2.update(allot=qs["allot"], lim=list(qs["lim"]), dem=list(qs["dem"]), exp=list(qs["exp"]), held=list(qs["held"]),
          gone=list(qs["gone"]))
seat_state["S2"] = s2
seat_up["S1"] = seat_up["S2"] = True
print(f"  S2 restarts from configuration: remaining {s2['remaining']} (the quorum's is {qs['remaining']})")
for p in (6, 7):
    rid += 1
    ok, e = append(dict(kind="admit", event=(4, p, lim[p]), round=4, gateway="G2", request=f"r{rid}"),
                   ("admit", p, lim[p]))
    assert ok
    print(f"  admit {names[p]}: signed by {sorted(e['sigs'])}; dissenting: {e['dissent']} (its state digest differs)")
show_round(4, theta, lim, "  (G1's leases resume within their term after restart)")

print("== Round 5: the certificate C-pi1 fails at the update; the class is closed")
ok, _ = append(dict(kind="certificateFailed", event=("C-pi1",), round=5,
                    action="class closed until certified again; failure published"))
assert ok
s = quorum_state()
print(f"  no round opened; remaining stays {s['remaining']} = {F(s['remaining']) * HAZ}; nothing credited, "
      f"nothing re-debited; the failure was paid for by C-pi1's share {cert['C-pi1']} of delta_stat")
r_next = len(BOTTLENECK) + 1
print(f"  a new certificate on pi_1 would be the bottleneck's certificate {r_next}, charged "
      f"{delta_stat / (2 * r_next * (r_next + 1))} from the {delta_stat / 2 - bott_total} kept; its plants need "
      f"reviewer time reserved by the calendar (D.2); the example ends before that evidence is in")

# ------------------------------------------------------------------------------------------------ the bound
print("== The ledger, round by round")
print("  t  theta*  total admitted  C(e) (1e-15)     a_t (1e-15)   L after (fraction)")
for (t, th, lim_, ex, ce, al, rem) in hist:
    print(f"  {t}  {th:6d}  {sum(ex):14d}  {ce:14d}  {al:14d}   {F(rem) * HAZ}")
total = sum(h[5] for h in hist)
print(f"  allotted in all {total} = {F(total) * HAZ} <= L0 = {L0}: {F(total) * HAZ <= L0}")
print(f"  Theorem 5.1: Pr(severe harm through the gateways by the end of round 4) <= delta + sum a_t = "
      f"{delta} + {F(total) * HAZ} = {delta + F(total) * HAZ} = {float(delta + F(total) * HAZ):.6g}")
print(f"  for all time: <= delta + L0 = {delta + L0} = eps")
for T in (100, 1000, 10000):
    print(f"  restarting the allowance at each round, every round covered by a fresh a_t: over {T} rounds the chance "
          f"can reach 1-(1-a)^{T} = {float(1 - (1 - a_round) ** T):.4g}; the ledger admits at most "
          f"{L0 / a_round} such rounds in all")

print("== One ledger entry: the opening of round 2")
e2 = next(e for e in log if e["kind"] == "newRound" and e["round"] == 2)
i2 = log.index(e2)
print(f"  entry {i2}; previous entry's hash {e2['prev'][:16]}..; event {e2['event']}")
print(f"  certificates relied on: {e2['certs']}")
print(f"  remaining after = {e2['remaining']} = {F(e2['remaining']) * HAZ}; spent = {e2['spent']}")
print(f"  signed by {sorted(e2['sigs'])} ({len(e2['sigs'])} of {N_SEATS}; Q = {Q}); version: {e2['version']}")

# ------------------------------------------------------------------------------------------------ the auditor
print("== The auditor's replay")

def audit_step(s, kind, ev):
    """A second transcription, written apart from `step`: returns the new state or None."""
    s = {k2: (list(v) if isinstance(v, list) else v) for k2, v in s.items()}
    if kind == "newRound":
        t, a, th, lim_, dem = ev
        cost = c * (m * th + sum(x - th for x in lim_ if x > th)) + sum(u[i] * lim_[i] for i in range(n))
        if a > s["remaining"] or cost > a:
            return None
        s["remaining"] -= a; s["spent"] += a; s["allot"] = a; s["thr"] = th
        s["lim"] = list(lim_); s["dem"] = list(dem); s["exp"] = [0] * n
        return s
    if kind == "admit":
        t, p, x = ev
        if s["held"][p] or s["gone"][p] or s["exp"][p] + x > min(s["dem"][p], s["lim"][p]):
            return None
        s["exp"][p] += x
        return s
    if kind == "refer":
        s["held"][ev[1]] = True; return s
    if kind == "resolve":
        s["held"][ev[1]] = False; return s
    if kind == "exit":
        if s["held"][ev[1]]:
            return None
        s["gone"][ev[1]] = True; return s
    return s

ENTRY_KINDS = ("registerCertificate", "newRound", "admit", "refer", "resolve", "exit", "trialCharge", "panelFinding",
               "confirm", "depositForfeited", "archive", "deskRefusal", "certificateFailed")

def nat(x):
    return type(x) is int and x >= 0

def in_domain(kind, ev):
    """Whether a logged kernel event is one of the kernel's events: naturals, a party below n, vectors of length n
    (the native program refuses to read any other; a transcription in Python would replay it)."""
    try:
        if kind == "newRound":
            t, a, th, lim_, dem = ev
            return nat(a) and nat(th) and len(lim_) == n and len(dem) == n and all(map(nat, list(lim_) + list(dem)))
        if kind == "admit":
            t, p, x = ev
            return nat(p) and p < n and nat(x)
        return nat(ev[1]) and ev[1] < n
    except (TypeError, ValueError, IndexError):
        return False

def audit(entries, label):
    findings = []
    s = fresh()
    prev = "0" * 64
    charged = {}
    seen_prev = set()
    confirmed = set()
    for i, e in enumerate(entries):
        if e["prev"] != prev:
            findings.append(f"entry {i}: does not follow the last state seen")
        if e["prev"] in seen_prev:
            findings.append(f"entry {i}: a second state after the same predecessor (fork)")
        seen_prev.add(e["prev"])
        if len(set(e["sigs"]) & set(SEATS)) < Q:
            findings.append(f"entry {i}: {len(set(e['sigs']) & set(SEATS))} signatures, fewer than Q = {Q}")
        if set(e["sigs"]) - set(SEATS):
            findings.append(f"entry {i}: signed under names that are not seats: {sorted(set(e['sigs']) - set(SEATS))}")
        prev = e["hash"]
        kind = e["kind"]
        if kind == "registerCertificate":
            nm, d = e["event"]
            if nm in charged:
                findings.append(f"entry {i}: certificate {nm} charged twice")
            charged[nm] = F(d)
            continue
        if kind not in ENTRY_KINDS and kind != "refund":
            findings.append(f"entry {i}: an entry of kind {kind!r}, which the registry does not define")
        if kind in ("newRound", "admit", "refer", "resolve", "exit") and not in_domain(kind, e["event"]):
            findings.append(f"entry {i}: {kind} {e['event']} is not an event of the kernel (naturals, parties below n)")
            continue
        if kind in ("newRound", "admit", "refer", "resolve", "exit"):
            new = audit_step(s, kind, e["event"])
            if new is None:
                findings.append(f"entry {i}: {kind} {e['event']} is refused by the replay, yet logged as accepted")
                continue
            if (new["remaining"], new["spent"]) != (e["remaining"], e["spent"]):
                findings.append(f"entry {i}: logged remaining {e['remaining']} differs from replay {new['remaining']}")
            s = new
            if kind == "newRound" and e["event"][1] != a_int:
                findings.append(f"entry {i}: allotment {e['event'][1]} off the published schedule {a_int}")
            cov = c * sum(s["exp"]) + sum(u[j] * s["exp"][j] for j in range(n))
            if cov > s["allot"]:
                findings.append(f"entry {i}: cover fails")
        if kind == "refund":
            findings.append(f"entry {i}: an event that credits the ledger (no such kernel event exists)")
        if kind == "confirm":
            confirmed.add(e["event"][0])
        if kind == "depositForfeited" and e["event"][0] not in confirmed:
            findings.append(f"entry {i}: a forfeit with no confirming second step")
    if s["spent"] > L0_int:
        findings.append("allotted more than L0")
    if sum(charged.values()) > delta_stat:
        findings.append("confidence allowances exceed delta_stat")
    if findings:
        print(f"  {label}: {len(entries)} entries; {len(findings)} finding(s); first: {findings[0]}")
    else:
        print(f"  {label}: {len(entries)} entries; findings: none")
    return findings

audit(log, "the log as kept")

# seeded faults, each a copy of the log with one change
def reseal(entries):
    prev = "0" * 64
    out = []
    for e in entries:
        e = dict(e); e["prev"] = prev
        e.pop("hash", None)
        e["hash"] = hashlib.sha256(repr(sorted((k2, str(v)) for k2, v in e.items())).encode()).hexdigest()
        prev = e["hash"]
        out.append(e)
    return out

idx_round4 = next(i for i, e in enumerate(log) if e["kind"] == "newRound" and e["round"] == 4)
idx_held_try = None

f1 = [dict(e) for e in log]          # a restart that refilled the ledger: round 4 logged from L0
f1[idx_round4]["remaining"] = L0_int - a_int
f1[idx_round4]["spent"] = a_int
audit(reseal(f1), "fault 1, ledger refilled at restart")

f2 = [dict(e) for e in log]          # an admission to the held party, logged as accepted
i_ref = next(i for i, e in enumerate(log) if e["kind"] == "refer")
extra = dict(log[i_ref + 1]); extra.update(kind="admit", event=(1, 2, 100), request="rX")
extra["remaining"], extra["spent"] = log[i_ref]["remaining"], log[i_ref]["spent"]
f2.insert(i_ref + 1, extra)
audit(reseal(f2), "fault 2, held party admitted")

f3 = [dict(e) for e in log]          # a cap outside the allotment: round 3's limits raised by one call each
i3 = next(i for i, e in enumerate(log) if e["kind"] == "newRound" and e["round"] == 3)
t3, a3, th3, lim3, dem3 = f3[i3]["event"]
f3[i3]["event"] = (t3, a3, th3, tuple(x + 1 if x else 0 for x in lim3), dem3)
audit(reseal(f3), "fault 3, cap outside the allotment")

f4 = [dict(e) for e in log] + [dict(kind="refund", event=(5, a_int), round=5, prev="", sigs=log[-1]["sigs"])]
audit(reseal(f4), "fault 4, a refund entry")

f5 = [dict(e) for e in log]          # a state signed by two seats only
f5[-1] = dict(f5[-1]); f5[-1]["sigs"] = dict(list(f5[-1]["sigs"].items())[:2])
audit(reseal(f5), "fault 5, two signatures")

f6 = reseal([dict(e) for e in log])  # a fork: a second entry after the same predecessor
fork = dict(f6[-1]); fork["event"] = ("C-s",); fork["hash"] = "f" * 64
audit(f6 + [fork], "fault 6, forked view")

f7 = [dict(e) for e in log if e["kind"] != "confirm"]   # a forfeit and removal on the panel's finding alone
audit(reseal(f7), "fault 7, forfeit without confirmation")

# ------------------------------------------------------------------------------------------------ quorum facts
print("== Quorum, N = 7, Q = 5 (Proposition 12.6)")
least_overlap = min(len(set(A) & set(B)) for A in itertools.combinations(range(7), 5)
                    for B in itertools.combinations(range(7), 5))
print(f"  any two quorums share at least {least_overlap} seats; 2Q - N = {2 * Q - N_SEATS}; "
      f"blocking needs N - Q + 1 = {N_SEATS - Q + 1}; harmful level z = {min(2 * Q - N_SEATS, N_SEATS - Q + 1)}; "
      f"3f + 1 <= N for f = 2: {3 * 2 + 1 <= N_SEATS}")
print(f"  a partition of 4 and 3 seats: quorum on either side? {4 >= Q}, {3 >= Q}: no new decision issues, "
      f"leases already signed run to their term")
# two gateways that each granted from the whole free allotment (Proposition 12.5, part 3) vs. shares
free = a_int
print(f"  copied: each of G1, G2 grants up to the round's free {free}; merged consumption up to {2 * free} "
      f"= {2 * free / a_int} allotments")
print(f"  divided: shares {free // 2} + {free - free // 2} = {free}; merged consumption at most {free}")

# ------------------------------------------------------------------------------------------------ export (this copy only)
# python3 -I worked_installation_export.py --export DIR writes, for the log as kept and each seeded fault 1 to 7:
#   DIR/<case>.log   the entries in the line format of the native kernel `veil-kernel` (VeilApp/Main.lean);
#   DIR/<case>.json  for each entry its kind, the state the log records (remaining, spent; None where it records none),
#                    and the verdict and state of this script's two transcriptions of the step: the seats' `step` and the
#                    auditor's `audit_step`, each replayed from a fresh ledger, a refused event changing nothing.
# Without --export the script prints what worked_installation.py prints, and nothing else.
import json
import os
import sys

KERNEL_KINDS = ("newRound", "admit", "refer", "resolve", "exit")


def kernel_event(e):
    """The kernel event of a logged entry, as the seats apply it, or None."""
    kind, ev = e["kind"], e.get("event")
    if kind == "newRound":
        t, a, th, lim_, dem = ev
        return ("newRound", a, th, list(lim_), list(dem))
    if kind == "admit":
        return ("admit", ev[1], ev[2])
    if kind in ("refer", "resolve", "exit"):
        return (kind, ev[1])
    return None


def line_of(e):
    ke = kernel_event(e)
    if ke is None:
        return "skip " + e["kind"]
    if ke[0] == "newRound":
        return " ".join(["round", str(ke[1]), str(ke[2])] + [str(x) for x in ke[3]] + [str(x) for x in ke[4]])
    return " ".join(str(x) for x in ke)


def replay_py(entries, fn):
    s = fresh()
    out = []
    for e in entries:
        if e["kind"] not in KERNEL_KINDS:
            out.append(["SKIP", s["remaining"], s["spent"], s["allot"], list(s["exp"])])
            continue
        new = fn(s, e)
        if new is None:
            out.append(["REFUSE", s["remaining"], s["spent"], s["allot"], list(s["exp"])])
        else:
            s = new
            out.append(["ACCEPT", s["remaining"], s["spent"], s["allot"], list(s["exp"])])
    return out


def export(dirname):
    os.makedirs(dirname, exist_ok=True)
    cases = [("log", log), ("fault1", reseal(f1)), ("fault2", reseal(f2)), ("fault3", reseal(f3)),
             ("fault4", reseal(f4)), ("fault5", reseal(f5)), ("fault6", f6 + [fork]), ("fault7", reseal(f7))]
    for name, entries in cases:
        with open(os.path.join(dirname, name + ".log"), "w") as fh:
            fh.write("# Appendix D, %s: %d entries (examples/worked_installation_export.py)\n" % (name, len(entries)))
            fh.write("params %d %d %d %s\n" % (n, m, c, " ".join(str(x) for x in u)))
            fh.write("init %d\n" % L0_int)
            for e in entries:
                fh.write(line_of(e) + "\n")
        seats = replay_py(entries, lambda s, e: step(s, kernel_event(e)))
        auditor = replay_py(entries, lambda s, e: audit_step(s, e["kind"], e["event"]))
        rows = [{"kind": e["kind"], "logged": [e.get("remaining"), e.get("spent")], "seats": a, "auditor": b}
                for e, a, b in zip(entries, seats, auditor)]
        with open(os.path.join(dirname, name + ".json"), "w") as fh:
            json.dump({"case": name, "entries": rows}, fh, indent=0)
    print("exported %d cases to %s" % (len(cases), dirname))


if len(sys.argv) == 3 and sys.argv[1] == "--export":
    export(sys.argv[2])
