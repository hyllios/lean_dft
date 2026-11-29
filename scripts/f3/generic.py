"""Many random generic H0 (complex or real), count failures. Usage: generic.py C|R M N nH S"""
import numpy as np, json, sys, itertools, time
from f3lib import *
kind, M, N, nH, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = np.random.default_rng((7 if kind == 'C' else 11) * 1000 + 10 * M + N)
f = open(f'generic_{kind}_{M}_{N}.jsonl', 'a')
for r in range(nH):
    h = rng.normal(size=(M, M)) + (1j * rng.normal(size=(M, M)) if kind == 'C' else 0)
    h = (h + h.conj().T) / 2
    Ur = np.triu(rng.uniform(0, 2, (M, M)), 1); Ur = Ur + Ur.T
    s = System(h, lambda c: sum(Ur[i, j] for i, j in itertools.combinations(c, 2)), N)
    t = time.time(); nd = fc = fr = 0; bad = 0
    for k in range(S):
        rho = sample_hypersimplex(M, N, rng)
        o = analyse(s, rho)
        if o['res_ens'] > 1e-6: bad += 1; continue
        nd += o['d'] > 1; fc += o['res_pure_c'] > 1e-4; fr += o['res_pure_r'] > 1e-4
        if o['d'] > 1:
            f.write(json.dumps(dict(H=r, rho=rho.tolist(), v=o['v'].tolist(), d=o['d'], e=o['e'].tolist(),
                                    re=o['res_ens'], rc=o['res_pure_c'], rr=o['res_pure_r'])) + '\n'); f.flush()
    print(kind, M, N, 'H#%d' % r, 'S=%d deg=%d failC=%d failR=%d bad=%d  %.0fs' % (S, nd, fc, fr, bad, time.time() - t), flush=True)
