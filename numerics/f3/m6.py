import numpy as np, json, time, itertools
from f3lib import *
def adj(M, kind, rng):
    A = np.zeros((M, M))
    if kind in ('chain', 'ring', 'ringdiag'):
        for i in range(M - 1): A[i, i+1] = A[i+1, i] = 1
        if kind != 'chain': A[0, M-1] = A[M-1, 0] = 1
        if kind == 'ringdiag': A[0, 2] = A[2, 0] = 1
    elif kind == 'complete':
        A = np.ones((M, M)) - np.eye(M)
    return A

def pairW(Umat):
    return lambda c: sum(Umat[i, j] for i, j in itertools.combinations(c, 2))

M = 6
f = open('survey_6.jsonl', 'a')
for N in (2, 3):
    rng = np.random.default_rng(6000 + N)
    syst = []
    for k in ('ring', 'complete'):
        A = adj(M, k, rng)
        syst.append((f'{k} U_nn=1', -A, pairW(A)))
        Ur = np.triu(rng.uniform(0, 2, (M, M)), 1); Ur = Ur + Ur.T
        syst.append((f'{k} Wrand', -A, pairW(Ur)))
    for name, h, W in syst:
        s = System(h, W, N); t = time.time()
        for k in range(30):
            rho = sample_hypersimplex(M, N, rng); o = analyse(s, rho)
            f.write(json.dumps(dict(M=M, N=N, sys=name, rho=rho.tolist(), v=o['v'].tolist(), d=o['d'], e=o['e'].tolist(),
                    re=o['res_ens'], rc=o['res_pure_c'], rr=o['res_pure_r'])) + '\n'); f.flush()
        print(M, N, name, '%.0fs' % (time.time() - t), flush=True)
