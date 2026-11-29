"""F3 numerics: pure vs ensemble v-representability for spinless lattice fermions.

H(v) = sum_{ij} h_ij c_i^dag c_j + W(config) + sum_i v_i n_i on N fermions, M sites.
h may be real symmetric or complex Hermitian.
"""
import itertools
import numpy as np
from scipy.optimize import minimize


def configs(M, N):
    return [c for c in itertools.combinations(range(M), N)]


def build(h, W, N):
    """Return (H0 matrix in config basis, occupation array occ[k, i])."""
    M = h.shape[0]
    C = configs(M, N)
    idx = {c: k for k, c in enumerate(C)}
    D = len(C)
    H0 = np.zeros((D, D), dtype=complex if np.iscomplexobj(h) else float)
    occ = np.zeros((D, M))
    for k, c in enumerate(C):
        s = set(c)
        for i in c:
            occ[k, i] = 1
        H0[k, k] += sum(h[i, i] for i in c) + W(c)
        for j in c:            # c_i^dag c_j
            for i in range(M):
                if i == j or i in s or h[i, j] == 0:
                    continue
                new = sorted((s - {j}) | {i})
                # sign: annihilate j then create i
                lst = list(c)
                pj = lst.index(j)
                sign = (-1) ** pj
                lst.pop(pj)
                pi = sum(1 for x in lst if x < i)
                sign *= (-1) ** pi
                H0[idx[tuple(new)], k] += sign * h[i, j]
    return H0, occ


class System:
    def __init__(self, h, W, N, name=""):
        self.h, self.N, self.M, self.name = h, N, h.shape[0], name
        self.H0, self.occ = build(h, W, N)
        self.complex = np.iscomplexobj(self.H0)
        assert np.allclose(self.H0, self.H0.conj().T)

    def eig(self, v):
        H = self.H0 + np.diag(self.occ @ v)
        return np.linalg.eigh(H)

    def dens_vecs(self, U):
        """density of each column of U."""
        return (np.abs(U) ** 2).T @ self.occ

    def A_ops(self, U):
        """projected occupation operators P n_i P in basis U (d columns): shape (M, d, d)."""
        return np.einsum('ka,ki,kb->iab', U.conj(), self.occ, U)


def sample_hypersimplex(M, N, rng, margin=0.0):
    while True:
        x = rng.dirichlet(np.ones(M)) * N
        if np.all(x < 1 - margin) and np.all(x > margin):
            return x


def lieb_dual(sys, rho, betas=(2, 10, 50, 250, 1e3, 4e3, 1.6e4, 6.4e4), v0=None):
    """Maximise F_beta(v) - v.rho with continuation in beta (smoothed Lieb dual).
    Returns v (sum zero), eigen-decomposition at v."""
    M = sys.M
    v = np.zeros(M) if v0 is None else v0.copy()

    for beta in betas:
        def f(v):
            e, U = sys.eig(v)
            e0 = e[0]
            w = np.exp(-beta * (e - e0))
            Z = w.sum()
            F = e0 - np.log(Z) / beta
            p = w / Z
            rb = p @ sys.dens_vecs(U)
            # minimise -(F - v.rho)
            return -(F - v @ rho), -(rb - rho)
        res = minimize(f, v, jac=True, method='L-BFGS-B',
                       options=dict(maxiter=3000, gtol=1e-12, ftol=1e-16, maxcor=30))
        v = res.x - res.x.mean()
    e, U = sys.eig(v)
    return v, e, U


def ensemble_fit(A, rho):
    """min over density matrices gamma (d x d) of |tr(gamma A_i) - rho_i|^2; returns residual, gamma.
    Parametrise gamma = B B^dag / tr."""
    M, d, _ = A.shape
    cplx = np.iscomplexobj(A)

    def unpack(x):
        if cplx:
            B = (x[:d * d] + 1j * x[d * d:]).reshape(d, d)
        else:
            B = x.reshape(d, d)
        G = B @ B.conj().T
        return G / np.trace(G).real
    best = None
    rng = np.random.default_rng(0)
    for _ in range(10):
        x0 = rng.normal(size=(2 if cplx else 1) * d * d)
        r = minimize(lambda x: np.sum((np.einsum('ab,iba->i', unpack(x), A).real - rho) ** 2), x0,
                     method='BFGS', options=dict(gtol=1e-14))
        if best is None or r.fun < best.fun:
            best = r
    return np.sqrt(best.fun), unpack(best.x)


def pure_fit(A, rho, complex_states=True, starts=40, seed=1):
    """min over unit psi in C^d (or R^d) of |<psi|A_i|psi> - rho_i|."""
    M, d, _ = A.shape
    rng = np.random.default_rng(seed)

    def unpack(x):
        psi = x[:d] + 1j * x[d:] if complex_states else x.astype(complex)
        return psi / np.linalg.norm(psi)

    def obj(x):
        psi = unpack(x)
        r = np.einsum('a,iab,b->i', psi.conj(), A, psi).real - rho
        return np.sum(r ** 2)
    best = None
    for _ in range(starts):
        x0 = rng.normal(size=(2 if complex_states else 1) * d)
        r = minimize(obj, x0, method='BFGS', options=dict(gtol=1e-14))
        if best is None or r.fun < best.fun:
            best = r
    return np.sqrt(best.fun), unpack(best.x)


def analyse(sys, rho, gap_tol=1e-3, v0=None):
    v, e, U = lieb_dual(sys, rho, v0=v0)
    d = int(np.sum(e - e[0] < gap_tol))
    Ud = U[:, :d]
    A = sys.A_ops(Ud)
    re, _ = ensemble_fit(A, rho)
    out = dict(v=v, e=e[:d + 1] - e[0], d=d, res_ens=re)
    if d == 1:
        out['res_pure_c'] = out['res_pure_r'] = np.linalg.norm(sys.dens_vecs(Ud)[0] - rho)
    else:
        out['res_pure_c'] = pure_fit(A, rho, True)[0]
        out['res_pure_r'] = pure_fit(A, rho, False)[0]
    return out
