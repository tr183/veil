"""Decision relevance of the empirical premises (Section S10). Run: python3 -I decisions.py

For each branch the paper recommends conditionally (removal on a channel, windows that outlast the horizon, full service
by authorizers or by a deposit, tightening, seats below the harmful level, share limits for a successor, and the
least number of authorizers), this script
  1. computes the branch's statistic at the worked example's inputs (Sections 7, 9, 10, 12, 13 and
     examples/*.py), and the switching value;
  2. for each numeric premise the branch depends on, holding the others at the worked values, finds the interval of the
     premise over which the branch does not change (scan on a log grid over [x/1000, 1000 x] clipped to the premise's
     domain, then bisection), and says whether the conventional range x/10 .. 10x crosses a switching point.
The range x/10 .. 10x (on the odds scale for chances) is a convention of this script, not a claim about the world; the switching values are computed.
Floats with math.comb; panel power by exhaustive search over panels of at most 12 judges, as examples/removal.py.
Cross-checks against the paper's numbers are asserted at the start.
"""
import math

# ------------------------------------------------------------------ worked inputs (the paper's place in comments)
W = dict(
    gamma=1e-3,      # worked example, Sections 7 and 10 (examples/worked.py)
    s=0.01,          # Section 7 worked example
    q=0.06,          # Section 7 worked example; structural qbar, Section 7 before Proposition 7.2
    miss=0.10,       # honest miss 1 - d, d = 9/10 (Section 7 worked example)
    f=0.01,          # Section 7 worked example
    m=6,             # Section 10 worked example
    n=100,           # Section 10 worked example
    a=9e-5,          # Section 10 worked example: allotment (9/1000)/100
    D=1.0,           # demand (Section 10 worked example)
    epsW=0.01,       # Section 7, "Wrongful findings" and Proposition 7.18
    qJ=0.25,         # Section 7, "Wrongful findings" and Proposition 7.18
    dJ=0.9,          # examples/removal.py; piJ = (1 - q) dJ = 423/500 (Section 7, removal worked example)
    sJ=1e-4,         # removal example (examples/removal.py), Section S8
    piA=1.0,         # every refusal referred (Section 7, removal worked example)
    piH=1.0,
    M=5,             # lives (examples/removal.py)
    mP=5,            # priced fronts
    T=100,           # horizon (Section 7 worked example; Section S8)
    Kmax=12,         # panels of at most twelve judges (Section 7, removal worked example)
)
U_SEC10 = 90 * 1e-7 + 10 * 1e-5   # Section 10's records (Section 10 worked example)
L_ALLOW = 9e-3                    # L = eps - delta (Section S8)


def rho(q, miss):
    return q + (1 - q) * miss


def iota(s, q, miss, k):
    return s + (1 - s) * rho(q, miss) ** k


def tail(k, p, t):
    return sum(math.comb(k, i) * p ** i * (1 - p) ** (k - i) for i in range(t, k + 1))


def best_panel(wmax, K, sJ, qJ, piJ):
    """Most powerful threshold panel (k <= K judges, find at t or more) whose wrongful chance
    sJ + (1 - sJ) P(Bin(k, qJ) >= t) is at most wmax. Returns (power, k, t) or (0, None, None)."""
    best = (0.0, None, None)
    for k in range(1, K + 1):
        for t in range(1, k + 1):
            if sJ + (1 - sJ) * tail(k, qJ, t) <= wmax:
                g = (1 - sJ) * tail(k, piJ, t)
                if g > best[0]:
                    best = (g, k, t)
                break
    return best


def jbar_of(epsW, sJ):
    """Trial cap under even charges of 2 sJ (the convention of Section 7, "Wrongful findings", and examples/removal.py: Jbar = 50 at 1e-4)."""
    return max(0, math.floor(epsW / (2 * sJ)))


def g_of(p):
    J = jbar_of(p['epsW'], p['sJ'])
    if J < 1:
        return 0.0
    piJ = (1 - p['q']) * p['dJ']
    return best_panel(p['epsW'] / J, p['Kmax'], p['sJ'], p['qJ'], piJ)[0]


def kappa_of(p, k=2):
    return (1 - iota(p['s'], p['q'], p['miss'], k)) * p['piA'] * g_of(p)


# ------------------------------------------------------------------ cross-checks against the paper
assert abs(rho(0.06, 0.1) - 77 / 500) < 1e-15
assert abs(iota(0.01, 0.06, 0.1, 3) - 0.013616) < 5e-7          # Section 7 worked example
assert abs(iota(0.01, 0.06, 0.1, 2) - 0.033479) < 5e-7          # Section 7 worked example
g0 = g_of(W)
assert abs(g0 - 0.7219) < 1e-4, g0                                # examples/removal.py: g = 0.7219
assert abs(kappa_of(W) - 0.6977) < 1e-4                           # kappa = 0.6977 at k = 2
assert jbar_of(0.01, 1e-4) == 50


# ------------------------------------------------------------------ the branches
def k_least(p, target):
    """Least k with s + (1 - s) rho^k <= target (Prop 7.1); None if target <= s."""
    if target <= p['s']:
        return None
    for k in range(0, 200):
        if iota(p['s'], p['q'], p['miss'], k) <= target:
            return k
    return None


def target_full(p):
    """Escape chance at which the cap a/(gamma iota m) reaches demand D (examples/worked.py)."""
    return p['a'] / (p['gamma'] * p['m'] * p['D'])


def best_k(p):
    """examples/worked.py: k maximizing the least served share min(theta/D, 1)(1 - f)^k, theta = a/(gamma iota m)."""
    best = None
    for k in range(1, 9):
        th = p['a'] / (p['gamma'] * iota(p['s'], p['q'], p['miss'], k) * p['m'])
        v = min(th / p['D'], 1) * (1 - p['f']) ** k
        if best is None or v > best[1] + 1e-15:
            best = (k, v)
    return best[0]


BRANCHES = {
    'K3: least authorizers for the target 15/1000 (Proposition 7.1 and the worked example of Section 7) is 3':
        (lambda p: k_least(p, 0.015) == 3, ['s', 'q', 'miss']),
    'B4: full service reachable by adding authorizers, a/(gamma m D) > s (Section 7, blind-round floor; Section 10, "How it moves")':
        (lambda p: target_full(p) > p['s'], ['gamma', 's', 'm', 'a']),
    'BK: best k by the least served share is 3 (examples/worked.py)':
        (lambda p: best_k(p) == 3, ['gamma', 's', 'q', 'miss', 'f', 'm']),
    'B1: removal beats the ledger alone over T, M <= T mP kappa (Proposition 10.5(2) and the conditions after it)':
        (lambda p: p['M'] <= p['T'] * p['mP'] * kappa_of(p), ['s', 'q', 'miss', 'qJ', 'dJ', 'sJ', 'piA', 'M', 'T']),
    'B2: removal-backed full service forever, theta_R = L kappa/(c(M - L)) >= 1 (Section 10, removal worked example; Section 9.1)':
        (lambda p: L_ALLOW * kappa_of(p) / (p['gamma'] * iota(p['s'], p['q'], p['miss'], 2) * (p['M'] - L_ALLOW)) >= 1,
         ['gamma', 's', 'q', 'miss', 'qJ', 'dJ', 'sJ', 'piA', 'M']),
    'B3: honest window with referral by evidence reaches 10,000 rounds, Jbar/(psi piH) >= 1e4 (the exit rule, Section 10)':
        (lambda p: window(p, piH=p['piH'] if p['piH'] != 1.0 else 0.01) >= 1e4, ['sJ', 'f']),
    'B5: some deposit gives full service, A/D >= c (Proposition 9.1; examples/entry.py, k = 3, U = 0, xi = 0)':
        (lambda p: p['a'] / (p['gamma'] * iota(p['s'], p['q'], p['miss'], 3)) / p['D'] >= 1, ['gamma', 's', 'q', 'miss', 'a']),
}


def window(p, k=2, piH=None):
    psi = 1 - (1 - p['f']) ** k
    return jbar_of(p['epsW'], p['sJ']) / (psi * (p['piH'] if piH is None else piH))


DOMAIN = dict(gamma=(1e-9, 1.0), s=(0.0, 0.999), q=(0.0, 0.999), miss=(1e-9, 1.0), f=(0.0, 0.999), m=(1, 10 ** 6),
              a=(1e-12, 1.0), qJ=(1e-6, 0.999), dJ=(1e-6, 1.0), sJ=(1e-12, 0.5), piA=(1e-6, 1.0), piH=(1e-6, 1.0),
              M=(1, 10 ** 6), T=(1, 10 ** 9))
INTEGER = {'m', 'M', 'T'}


PROB = {'s', 'q', 'miss', 'f', 'qJ', 'dJ', 'sJ', 'piA', 'piH'}


def conv(name, x0):
    """The conventional range of this script: x/10 .. 10x, on the odds scale for chances (so that it stays inside
    (0, 1)); a chance equal to 1 ranges over [1/10, 1]."""
    if name in PROB:
        if x0 >= 1:
            return 0.1, 1.0
        o = x0 / (1 - x0)
        return (o / 10) / (1 + o / 10), (10 * o) / (1 + 10 * o)
    return x0 / 10, x0 * 10


def scan(pred, name, base):
    """Interval of `name` around its worked value on which pred keeps its worked truth value, on a log grid of
    [x/1000, 1000x] clipped to the domain, refined by bisection. Returns (lo, hi, lo_clipped, hi_clipped)."""
    x0 = base[name]
    v0 = pred(base)
    lo_d, hi_d = DOMAIN[name]

    def val(x):
        p = dict(base)
        p[name] = int(round(x)) if name in INTEGER else x
        return pred(p)

    def edge(direction):
        # walk outward geometrically until the value changes or the domain ends
        prev = x0
        for i in range(1, 121):
            x = x0 * (1000 ** (direction * i / 120))
            if x < lo_d or x > hi_d:
                return (lo_d if direction < 0 else hi_d), True
            if val(x) != v0:
                a, b = prev, x
                for _ in range(80):
                    mid = math.sqrt(a * b) if a > 0 and b > 0 else (a + b) / 2
                    if name in INTEGER and abs(b - a) < 1:
                        break
                    if val(mid) == v0:
                        a = mid
                    else:
                        b = mid
                return b, False
            prev = x
        return x0 * (1000 ** direction), True
    lo, loc = edge(-1)
    hi, hic = edge(+1)
    return lo, hi, loc, hic


def fmt(x):
    if x == 0:
        return '0'
    if abs(x) >= 1e4 or abs(x) < 1e-3:
        return f'{x:.3g}'
    return f'{x:.4g}'


def main():
    print('Worked inputs:', {k: W[k] for k in ('gamma', 's', 'q', 'miss', 'f', 'm', 'a', 'qJ', 'dJ', 'sJ', 'piA', 'M', 'T')})
    print(f"rho_A = {rho(W['q'], W['miss']):.4f}; iota_2 = {iota(W['s'], W['q'], W['miss'], 2):.6f}; "
          f"iota_3 = {iota(W['s'], W['q'], W['miss'], 3):.6f}; g = {g0:.4f}; kappa = {kappa_of(W):.4f}")
    print()
    rows = []
    for title, (pred, names) in BRANCHES.items():
        v0 = pred(W)
        print(f'== {title}: at the worked inputs {v0}')
        for nm in names:
            lo, hi, loc, hic = scan(pred, nm, W)
            x0 = W[nm]
            clo, chi = conv(nm, x0)
            crosses = (not loc and lo > clo) or (not hic and hi < chi)
            rows.append((title.split(':')[0], nm, x0, lo, hi, loc, hic, crosses))
            print(f'   {nm:6s} worked {fmt(x0):>8s}: unchanged on [{fmt(lo)}{"*" if loc else ""}, {fmt(hi)}{"*" if hic else ""}]'
                  f'  range [{fmt(clo)}, {fmt(chi)}] {"CROSSES" if crosses else "inside"}')
        print()
    print('(* = the interval reaches the end of the premise\'s domain or of the scan, x/1000 .. 1000x)')
    print('K3 ends to six figures (the text rounds them inward):',
          '; '.join(f'{nm} [{lo:.6g}, {hi:.6g}]' for (tt, nm, x0, lo, hi, loc, hic, cr) in rows if tt == 'K3'))

    # ---- margins in closed form
    print('\n== Margins in closed form')
    kap = kappa_of(W)
    print(f"B1: kappa = {kap:.4f} against M/(T mP) = {W['M'] / (W['T'] * W['mP']):.4f}: margin x{kap / (W['M'] / (W['T'] * W['mP'])):.0f}")
    c2 = W['gamma'] * iota(W['s'], W['q'], W['miss'], 2)
    need = c2 * (W['M'] - L_ALLOW) / L_ALLOW
    print(f"B2: kappa = {kap:.4f} against c(M - L)/L = {need:.4f}: margin x{kap / need:.1f}")
    print(f"B4: target a/(gamma m D) = {target_full(W):.4f} against s = {W['s']}: switch at gamma = "
          f"{W['a'] / (W['s'] * W['m'] * W['D']):.4g}, s = {target_full(W):.4g}, m = {W['a'] / (W['gamma'] * W['s'] * W['D']):.4g}")
    i3 = iota(W['s'], W['q'], W['miss'], 3)
    print(f"B5: A/D = a/(gamma iota_3 D) = {W['a'] / (W['gamma'] * i3):.3f} against 1: switch at gamma = {W['a'] / i3:.4g}")

    # ---- B3: windows against horizons, as functions of the judges' common-cause floor sJ
    print('\n== B3: honest removal-backed window Jbar/(psi piH) (the exit rule, Section 10), k = 2, f = 1/100, even charges 2 sJ')
    print('   sJ        Jbar   power g   kappa    window (every refusal referred)   window (referral reads evidence, piH = 1/100)')
    for sJ in (1e-2, 5e-3, 2.5e-3, 1e-3, 1e-4, 1e-5, 1e-6):
        p = dict(W, sJ=sJ)
        J = jbar_of(p['epsW'], sJ)
        g = g_of(p) if J >= 1 else 0.0
        kp = kappa_of(p) if J >= 1 else 0.0
        w1 = window(p, piH=1.0) if J >= 1 else 0.0
        w2 = window(p, piH=0.01) if J >= 1 else 0.0
        print(f'   {sJ:<9.3g} {J:>5d}   {g:7.4f}  {kp:7.4f}   {w1:>12.0f}                      {w2:>12.0f}')
    print('   largest sJ for which the window reaches a horizon H (Jbar = floor(epsW/(2 sJ)) >= H psi piH):')
    psi = 1 - (1 - W['f']) ** 2
    for H in (100, 1000, 10 ** 4, 10 ** 5):
        for piH in (1.0, 0.01):
            Jneed = math.ceil(H * psi * piH)
            sJmax = W['epsW'] / (2 * Jneed)
            print(f'     H = {H:>6d}, piH = {piH:<4}: Jbar >= {Jneed:>4d}, so sJ <= {sJmax:.3g}')

    # ---- B6: tightening (Section 9.2, the illustration after Proposition 9.3)
    print('\n== B6: tightening raises the hazard per unit of honest work exactly when (1 - phi2)(h1 - h2) < phi2 (hout - h1)')
    h1, h2, hout = 1.0e-6, 0.8e-6, 5e-6
    phistar = (h1 - h2) / ((hout - h1) + (h1 - h2))
    print(f'   switch at the leaving share phi2 = {phistar:.4f} (paper: 0.2/4.2 = {0.2 / 4.2:.4f})')
    for ph in (0.01, 0.02, 0.05, 0.1):
        hs = h1 + (1 - ph) * (h1 - h2) / ph
        print(f'   at phi2 = {ph}: tightening pays only while hout < {hs:.3g} (worked hout 5e-6)')

    # ---- B7: seats (Propositions 12.6 and 12.8, and the example after 12.8)
    print('\n== B7: a coalition of m units at a cap of c seats each plus a room R_N stays below the harmful level z = 34')
    for c in (5, 6):
        mmax = (34 - 1 - 2) // c
        print(f'   cap {c}: m <= {mmax} units (worked m = 6) -> {"inside" if 6 <= mmax else "CROSSES"} ; at 10x m = 60 the cap must be <= {(34 - 1 - 2) // 60}')

    # ---- B8: share limits for a successor's inputs (Proposition 13.10 and its example)
    eps2, d, Min = 0.01, 0.99, 1e8
    print('\n== B8: allowed share (mq + psi) <= eps2 (n_eps + 1)/((1 - d) M_in); eps2 = 1/100, d = 99/100, M_in = 1e8')
    for ne1 in (10, 100, 250, 1000, 10 ** 6):
        sh = eps2 * ne1 / ((1 - d) * Min)
        print(f'   n_eps + 1 = {ne1:>7d}: allowed share {sh:.3g}')
    print('   "a share limit alone cannot protect a large training run" holds while the allowed share is far below a usable'
          ' coalition share; a share of 1/100 needs n_eps + 1 >= ' f'{0.01 * (1 - d) * Min / eps2:.3g}')

    # ---- the least-hazard rule (the least-hazard rule, Section 10: switching values of hbar)
    c = W['gamma'] * iota(W['s'], W['q'], W['miss'], 2)
    print('\n== the least-hazard rule (Section 10, "Where the tolerance comes from"; the worked example of examples/values.py)')
    print(f'   switching values of hbar for the round of Section 10 (c = {c:.4g}, 90 records at 1e-7, 10 at 1e-5):')
    sw = {'the ten records at 1e-5 are served at all (u_p < hbar)': 1e-5,
          'the ten are served in full (u_p + c < hbar)': 1e-5 + c,
          'the ninety are served at all, all or nothing (90 (hbar - u) > c m)': c * W['m'] / 90 + 1e-7,
          'the ninety are served in full (u + c < hbar)': 1e-7 + c,
          'the cap rule over all hundred serves anyone ((c m + U)/n < hbar)': (c * W['m'] + U_SEC10) / 100}
    for k, v in sw.items():
        print(f'     {v:.3g}: {k}')
    print('   worked hbar = 5e-6; the range 5e-7 .. 5e-5 contains', sum(1 for v in sw.values() if 5e-7 < v < 5e-5), 'of these 5 switches')


if __name__ == '__main__':
    main()
