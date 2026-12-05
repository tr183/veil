import sys, math
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from multiprocessing import Pool
import mc_ledger as M
if __name__ == '__main__':
    p = M.params('inf'); v, J = M.policy_array(p, 'earn', 'replenish', None)
    per = 500_000; jobs = [('inf', 'earn', None, 'replenish', J, per, 777000 + i) for i in range(80)]
    with Pool(16) as pool: hits = sum(pool.map(M.chunk, jobs))
    N = per * len(jobs); ph = hits / N; se = math.sqrt(ph * (1 - ph) / N)
    print('exact', v, 'mc', ph, 'se', se, 'z', (ph - v) / se, 'runs', N)
    # also the strategy along the main path
    print('J first rounds c=0..8:', [list(J[t, 6, :9]) for t in (0, 1, 50, 99)])
