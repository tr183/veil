"""Check 6 (Section S1, "Certificates charged once"; the ledger of Section 5 with certificates, as in the
round of Section 10): the controller does not know the authorizers' pass chance rhoA; it
measures it with planted items and acts on an anytime-valid upper bound, so the certificate event G ('every bound so
far holds') fails with chance at most delta, charged once: P(harm within T) <= L + delta = eps.

Upper bound at round t from n_t plant checks with pass share r_t: min(1, r_t + sqrt(log(1/delta_t)/(2 n_t))),
delta_t = delta * 6/(pi^2 (t+1)^2) (Hoeffding at each t, a union over t). The cap uses iota_t = s + (1 - s) up_t^k.
The adversary (always m parties) attempts with all of them every round; given the path of plant results, the chance
of a harm within T is exact, and it is averaged over simulated plant paths.

Case A: plants look like real attempts to every authorizer (the premise): plant pass chance = rhoA.
Case B: adversarial authorizers recognize plants and catch them, to look honest (a breach of the premise): plant pass
chance (1 - q)(1 - d) < rhoA, so the bound is confidently wrong.

Run: python3 -I check6_certificates.py out.json   (needs numpy)
"""
import json, math, sys, time
import numpy as np


def run(case, N0, paths, seed, Dmax=10.0, T=100):
    n, m, gamma, s, q, d, k = 100, 6, 1e-3, 0.01, 0.06, 0.9, 3
    eps, delta = 0.01, 0.001
    L = eps - delta
    rhoA = q + (1 - q) * (1 - d)
    rho_plant = rhoA if case == 'A' else (1 - q) * (1 - d)
    Np = 150                                        # plant checks per round: 50 plants, 3 authorizers each
    rng = np.random.default_rng(seed)
    passes = rng.binomial(N0, rho_plant, paths).astype(np.float64)
    nobs = float(N0)
    logsurv = np.zeros(paths)
    gfail = np.zeros(paths, dtype=bool)
    a = L / T
    iota_true = s + (1 - s) * rhoA ** k
    for t in range(T):
        dt = delta * 6 / (math.pi ** 2 * (t + 1) ** 2)
        up = np.minimum(1.0, passes / nobs + math.sqrt(math.log(1 / dt) / (2 * nobs)))
        gfail |= up < rhoA
        iota = s + (1 - s) * up ** k
        e = np.minimum(np.minimum(a / (gamma * iota * m), Dmax), 1 / gamma)
        p = 1 - (s * (1 - gamma * e) ** m + (1 - s) * (1 - rhoA ** k * gamma * e) ** m)
        logsurv += np.log1p(-p)
        passes += rng.binomial(Np, rho_plant, paths)
        nobs += Np
    harm = -np.expm1(logsurv)
    ph = harm.mean()
    half = 1.96 * harm.std() / math.sqrt(paths)
    return dict(case=case, N0=N0, Dmax=Dmax, paths=paths, harm=float(ph), lo=float(ph - half), hi=float(ph + half),
                G_fail=float(gfail.mean()), L=L, eps=eps, delta=delta,
                within_eps=bool(ph + half <= eps), iota_true=iota_true,
                final_iota_mean=float((s + (1 - s) * np.minimum(1.0, passes / nobs) ** k).mean()))


def main():
    path = sys.argv[1]
    t0 = time.time()
    rows = []
    i = 0
    for case in ('A', 'B'):
        for N0 in (2000, 100000):
            for Dmax in (1.0, 10.0):
                i += 1
                r = run(case, N0, 1_000_000, seed=6000 + i, Dmax=Dmax)
                rows.append(r)
                print(r, flush=True)
    json.dump(dict(rows=rows, secs=time.time() - t0), open(path, 'w'), indent=1)
    print('secs', round(time.time() - t0, 1))


if __name__ == '__main__':
    main()
