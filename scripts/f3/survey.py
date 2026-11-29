import numpy as np, json, sys, time, itertools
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

def systems(M, N, rng):
    out = []
    kinds = ['chain', 'ring', 'complete'] + (['ringdiag'] if M >= 4 else [])
    if M == 3: kinds = ['chain', 'ring']
    for k in kinds:
        A = adj(M, k, rng)
        if k in ('ring', 'complete'):
            out.append((f'{k} free', -A, lambda c: 0.0))
        out.append((f'{k} U_nn=1', -A, pairW(A)))
        Ur = rng.uniform(0, 2, (M, M)); Ur = np.triu(Ur, 1); Ur = Ur + Ur.T
        out.append((f'{k} Wrand', -A, pairW(Ur)))
    for r in range(2):
        h = rng.normal(size=(M, M)); h = (h + h.T) / 2
        Ur = np.triu(rng.uniform(0, 2, (M, M)), 1); Ur = Ur + Ur.T
        out.append((f'genericR#{r}', h, pairW(Ur)))
    for r in range(2):
        h = rng.normal(size=(M, M)) + 1j * rng.normal(size=(M, M)); h = (h + h.conj().T) / 2
        Ur = np.triu(rng.uniform(0, 2, (M, M)), 1); Ur = Ur + Ur.T
        out.append((f'genericC#{r}', h, pairW(Ur)))
    return out

S = int(sys.argv[1]) if len(sys.argv) > 1 else 40
Ms = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [3, 4, 5, 6]
f = open(f'survey_{"_".join(map(str,Ms))}.jsonl', 'a')
for M in Ms:
    for N in range(1, M):
        rng = np.random.default_rng(1000 * M + N)
        for name, h, W in systems(M, N, rng):
            s = System(h, W, N)
            t = time.time()
            for k in range(S):
                rho = sample_hypersimplex(M, N, rng)
                o = analyse(s, rho)
                rec = dict(M=M, N=N, sys=name, rho=rho.tolist(), v=o['v'].tolist(), d=o['d'],
                           e=o['e'].tolist(), re=o['res_ens'], rc=o['res_pure_c'], rr=o['res_pure_r'])
                f.write(json.dumps(rec) + '\n'); f.flush()
            print(M, N, name, '%.1fs' % (time.time() - t), flush=True)
