"""Perturb the explicit complex M=4,N=1 example H0 = -(J + w w^*)/4 and check the failure region persists."""
import numpy as np
from f3lib import *
w = np.array([1, 1j, -1 - 1j, 0]); H0 = -(np.ones((4, 4)) + np.outer(w, w.conj())) / 4
rng = np.random.default_rng(42)
for eps in (0.0, 0.05, 0.2):
    X = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)); X = (X + X.conj().T) / 2
    s = System(H0 + eps * X, lambda c: 0.0, 1)
    fails = 0; S = 15
    for k in range(S):
        rho = np.array([.25, .25, .375, .125]) + 0.03 * rng.normal(size=4); rho += (1 - rho.sum()) / 4
        o = analyse(s, rho); fails += (o['d'] > 1 and o['res_pure_c'] > 1e-4 and o['res_ens'] < 1e-6)
        if k == 0: print('eps', eps, 'v*', np.round(o['v'], 4), 'd', o['d'], 'pureC %.2e' % o['res_pure_c'])
    print('eps', eps, 'fail near rho*:', fails, '/', S)
