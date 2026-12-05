"""Reference semantics, transliterated from lean/work/drafts/broker/Broker_Statements.lean (definitions `Rules`,
`State`, `init`, `Event`, `lockPassed`, `allowed`, `exec`, `step`, `runFrom`, `run`), and the ledger of
lean/git_veil/Veil/Ledger.lean (`remaining`: the allotment is debited when its round is entered, never returned).
Written from those files, not from broker.py: functions ℕ → ℕ are immutable maps with a default, `exec` returns a
new state, ℕ subtraction truncates at 0 as in Lean. Events: ("tick",), ("post", p, x), ("withdraw", p, x),
("serve", p, w), ("refer", p), ("resolve", p, c), ("exit", p)."""
from collections import namedtuple


class Fn:
    """A total function with a default value; `update` is Function.update and returns a new function."""
    __slots__ = ("d", "default")

    def __init__(self, default, d=None):
        self.default, self.d = default, (d or {})

    def __call__(self, k):
        return self.d.get(k, self.default)

    def update(self, k, v):
        d = dict(self.d)
        d[k] = v
        return Fn(self.default, d)

    def support(self):
        return [k for k, v in self.d.items() if v != self.default]


Rules = namedtuple("Rules", "deposit trialCap lockWindow cap")
State = namedtuple("State", "clock escrow posted returned forfeited pending trials exited removed lastServed used")

ZERO2 = Fn(0)


def init():
    return State(clock=0, escrow=Fn(0), posted=Fn(0), returned=Fn(0), forfeited=Fn(0), pending=Fn(0), trials=Fn(0),
                 exited=Fn(False), removed=Fn(False), lastServed=Fn(None), used=Fn(ZERO2))


def nsub(a, b):
    return a - b if a >= b else 0


def lockPassed(rules, s, p):
    t = s.lastServed(p)
    if t is None:
        return True
    return t + rules.lockWindow <= s.clock


def allowed(rules, s, e):
    tag = e[0]
    if tag == "tick":
        return True
    if tag == "post":
        p = e[1]
        return (not s.exited(p)) and (not s.removed(p)) and s.pending(p) == 0
    if tag == "withdraw":
        p, x = e[1], e[2]
        return s.pending(p) == 0 and x <= s.escrow(p) and lockPassed(rules, s, p)
    if tag == "serve":
        p, w = e[1], e[2]
        return ((not s.exited(p)) and (not s.removed(p)) and s.pending(p) == 0 and s.trials(p) < rules.trialCap
                and rules.deposit <= s.escrow(p) and 0 < w and s.used(p)(s.clock) + w <= rules.cap(p, s.clock))
    if tag == "refer":
        return s.trials(e[1]) < rules.trialCap
    if tag == "resolve":
        return 0 < s.pending(e[1])
    if tag == "exit":
        p = e[1]
        return (not s.exited(p)) and (not s.removed(p)) and s.pending(p) == 0
    raise ValueError(e)


def exec_(s, e):
    tag = e[0]
    if tag == "tick":
        return s._replace(clock=s.clock + 1)
    if tag == "post":
        p, x = e[1], e[2]
        return s._replace(escrow=s.escrow.update(p, s.escrow(p) + x), posted=s.posted.update(p, s.posted(p) + x))
    if tag == "withdraw":
        p, x = e[1], e[2]
        return s._replace(escrow=s.escrow.update(p, nsub(s.escrow(p), x)),
                          returned=s.returned.update(p, s.returned(p) + x))
    if tag == "serve":
        p, w = e[1], e[2]
        return s._replace(used=s.used.update(p, s.used(p).update(s.clock, s.used(p)(s.clock) + w)),
                          lastServed=s.lastServed.update(p, s.clock))
    if tag == "refer":
        p = e[1]
        return s._replace(pending=s.pending.update(p, s.pending(p) + 1), trials=s.trials.update(p, s.trials(p) + 1))
    if tag == "resolve" and e[2] is True:
        p = e[1]
        return s._replace(pending=s.pending.update(p, nsub(s.pending(p), 1)), escrow=s.escrow.update(p, 0),
                          forfeited=s.forfeited.update(p, s.forfeited(p) + s.escrow(p)),
                          removed=s.removed.update(p, True))
    if tag == "resolve":
        p = e[1]
        return s._replace(pending=s.pending.update(p, nsub(s.pending(p), 1)))
    if tag == "exit":
        return s._replace(exited=s.exited.update(e[1], True))
    raise ValueError(e)


def step(rules, s, e):
    return exec_(s, e) if allowed(rules, s, e) else s


def runFrom(rules, s, evs):
    for e in evs:
        s = step(rules, s, e)
    return s


def run(rules, evs):
    return runFrom(rules, init(), evs)


def parties_of(s):
    ps = set()
    for f in (s.escrow, s.posted, s.returned, s.forfeited, s.pending, s.trials, s.exited, s.removed, s.lastServed):
        ps.update(f.support())
    for p in s.used.d:
        if s.used(p).support():
            ps.add(p)
    return sorted(ps)


def export(s):
    """The state in the broker's export shape, keeping only parties with a non-default field."""
    out = {}
    for p in parties_of(s):
        out[str(p)] = {"escrow": s.escrow(p), "posted": s.posted(p), "returned": s.returned(p),
                       "forfeited": s.forfeited(p), "pending": s.pending(p), "trials": s.trials(p),
                       "exited": s.exited(p), "removed": s.removed(p), "last_served": s.lastServed(p),
                       "used": {str(t): s.used(p)(t) for t in sorted(s.used(p).support())}}
    return {"clock": s.clock, "parties": out}


class RefLedger:
    """The ledger of Section 5 with integer amounts: L(x h) = L(h) - a(h); a(h) <= L(h) ('spend'); the work admitted in
    a round is charged against that round's allotment ('cover', in this pilot's illustrative units)."""

    def __init__(self, eps, delta, allot_rule, charge):
        self.L0 = eps - delta
        self.allot_rule, self.charge = allot_rule, charge
        self.L = self.L0
        self.allot, self.spent = {}, {}
        self.violations = []

    def enter(self, t):
        a = min(self.allot_rule, self.L)
        if a > self.L:
            self.violations.append(("spend", t))
        self.L -= a
        self.allot[t] = a

    def fits(self, t, w):
        return self.spent.get(t, 0) + w * self.charge <= self.allot.get(t, 0)

    def charge_round(self, t, w):
        self.spent[t] = self.spent.get(t, 0) + w * self.charge
        if self.spent[t] > self.allot.get(t, 0):
            self.violations.append(("cover", t))

    def export(self):
        return {"L0": self.L0, "L": self.L, "allot": {str(k): v for k, v in sorted(self.allot.items())},
                "spent": {str(k): v for k, v in sorted(self.spent.items()) if v != 0}}
