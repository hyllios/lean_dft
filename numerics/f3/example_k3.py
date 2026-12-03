"""Real-state counterexample: K3, N=2 spinless fermions, H0 = -A (t=1), no interaction."""
import numpy as np, sympy as sp
from f3lib import build
A = np.ones((3, 3)) - np.eye(3)
H0, occ = build(-A, lambda c: 0.0, 2)
H = sp.Matrix(H0.astype(int)); print('configs (0,1),(0,2),(1,2); H0 =', H.tolist())
print('eigs', H.eigenvals())
u = [vec for val, m, vecs in H.eigenvects() for vec in vecs if val == 2][0]
print('excited vector u (ground space = u^perp):', u.T)
print('occ', occ.tolist())
# densities: rho_i = sum_c occ[c,i] psi_c^2 ; ground-space ensemble P/2 gives
P = sp.eye(3) - u * u.T / (u.T * u)[0]
rho = [sp.simplify(sum(occ[c, i] * P[c, c] for c in range(3)) / 2) for i in range(3)]
print('rho of P/2 =', rho)
