"""Explicit complex counterexample: M=4, N=1, H0 = -(|phi1><phi1| + |phi2><phi2|)."""
import numpy as np, sympy as sp
from f3lib import *
I = sp.I
p1 = sp.Matrix([1, 1, 1, 1]) / 2
p2 = sp.Matrix([1, I, -1 - I, 0]) / 2
H0 = -(p1 * p1.H + p2 * p2.H)
print('H0 =', H0)
print('eigs', H0.eigenvals())
rho = sp.Matrix([(abs(p1[j])**2 + abs(p2[j])**2) / 2 for j in range(4)]).applyfunc(sp.nsimplify)
print('rho* =', rho.T)
# Bloch map: rho(r) = rho* + 1/2 (rz*z + rx*x + ry*y)
z = sp.Matrix([sp.simplify(abs(p1[j])**2 - abs(p2[j])**2) for j in range(4)])
c = [sp.expand(sp.conjugate(p1[j]) * p2[j]) for j in range(4)]
x = sp.Matrix([2 * sp.re(cj) for cj in c]); y = sp.Matrix([2 * sp.im(cj) for cj in c])
B = sp.Matrix.hstack(z, x, y)
print('Bloch map columns (z,x,y):', B.T, ' rank', B.rank())
# numerics: Lieb dual for rho near rho*
s = System(np.array(H0.evalf(), dtype=complex), lambda c: 0.0, 1)
rng = np.random.default_rng(0)
r0 = np.array(rho, dtype=float).ravel()
for k in range(5):
    r = rng.normal(size=3); r *= 0.6 * rng.random() / np.linalg.norm(r)
    rh = r0 + 0.5 * np.array(B.evalf(), dtype=float) @ r
    o = analyse(s, rh)
    print(np.round(rh, 4), '|r|=%.2f' % np.linalg.norm(r), 'd', o['d'], 'v', np.round(o['v'], 6),
          'ens %.1e pureC %.1e' % (o['res_ens'], o['res_pure_c']))
