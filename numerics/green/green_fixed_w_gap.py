"""Charge gaps and the uniqueness of h given the ground-state Green's function (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`), item C.2, and QM/Green/FixedInteraction.lean
(C.1, `eq_of_greenEns_eq_of_gap`): with the interaction V fixed, ground-state ensembles whose levels have a
chemical-potential gap, E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0, are determined by their retarded Green's function
(the weight below the gap is gamma^T, then h = M1[G] - Sigma_HF[gamma]). C.2 asks what happens without a gap.

Conventions: modes i = 0..M-1, H = sum h_ij c_i^dag c_j + V, G_ij(z) = sum_n <c_i|n><n|c_j^dag>/(z - (E_n - E))
+ hole part; degenerate ground levels are averaged with equal weights (zero-temperature Gibbs state).

Findings (2026-11-29):
  * Repulsion and the gap. For generic repulsive V (random density-density with all U_ij > 0, or a random V
    that is positive semidefinite on every sector), minimizing E_{N+1}+E_{N-1}-2E_N over h never closed the
    gap; for M = 3..6 the minimum always stayed above lambda_2 = min spec(V on the two-particle sector) (for
    N = 1 this is immediate: E_2 + E_0 - 2E_1 >= lambda_2). With non-interacting pairs (Hubbard-type V,
    lambda_2 = 0) the gap can close, e.g. on decoupled degenerate sites.
  * The bound gap >= lambda_2 is false in general, and repulsion does not imply a gap: the 4-site Hubbard ring
    (8 modes, N = 3) has a negative gap for 0 < U <~ 4.6 (pair binding, White et al., PRB 45, 5062 (1992));
    adding eps sum_{i<j} n_i n_j shifts the gap by exactly eps, so eps = 0.01 gives a strictly repulsive V
    (lambda_2 = 0.01) with gap -0.027 at U = 2. The gap hypothesis of C.1 is genuinely needed.
  * In the non-convex ring particle and hole poles interleave (a particle pole at 0.381 below a hole pole at
    0.418), so the cut argument of C.1 fails; but no cut has cumulative trace exactly N, so no gapped h' can
    have the same G.
  * Near the symmetric ring (perturbations of size 0.004 that lift the degeneracy and keep the gap negative)
    the map h -> G has full-rank Jacobian (64/64, condition ~1e3): h is locally determined by G.
  * Global least-squares search (64 real parameters) found no h' != h with the same G: at a non-convex
    point 1 of 16 starts reached zero residual (back at h), the others stalled at residual 0.4-5 or ran off to
    |h| ~ 1e3; at a gapped control point all starts within 0.3 of h returned to h. This is weak evidence (the
    non-convex landscape is rugged), not a proof.
  * At exactly gapless points with a degenerate ground level the equal-weight G jumps as h moves, so local
    searches there are ill-posed; not analysed further.

Usage: python3 numerics/green/green_fixed_w_gap.py [--global]   (the global search takes ~15 min)
"""
import sys

import numpy as np
from scipy.optimize import least_squares, minimize


def ann_ops(M):
    """Jordan-Wigner annihilation operators on 2^M configurations (bit i = occupation of mode i)."""
    D = 2 ** M
    out = []
    for i in range(M):
        A = np.zeros((D, D), complex)
        for s in range(D):
            if s >> i & 1:
                A[s ^ (1 << i), s] = (-1) ** bin(s & ((1 << i) - 1)).count("1")
        out.append(A)
    return out


class System:
    """Fock space of M modes with a fixed two-body operator V (given as a 2^M x 2^M matrix)."""

    def __init__(self, M, Vop):
        self.M = M
        self.a = ann_ops(M)
        self.ad = [x.conj().T for x in self.a]
        self.Nop = np.real(np.diag(sum(x.conj().T @ x for x in self.a))).round().astype(int)
        self.Vop = Vop(self) if callable(Vop) else Vop
        self.hop = np.array([[self.ad[i] @ self.a[j] for j in range(M)] for i in range(M)])

    def block(self, h, K):
        idx = np.where(self.Nop == K)[0]
        H = np.einsum("ij,ijab->ab", h, self.hop[:, :, idx][:, :, :, idx]) + self.Vop[np.ix_(idx, idx)]
        return idx, H

    def e0(self, h, K):
        if K < 0 or K > self.M:
            return None
        return np.linalg.eigvalsh(self.block(h, K)[1])[0]

    def gap(self, h, N):
        """E_{N+1}^0 + E_{N-1}^0 - 2 E_N^0."""
        return self.e0(h, N + 1) + self.e0(h, N - 1) - 2 * self.e0(h, N)

    def lambda2(self):
        """Lowest eigenvalue of V on the two-particle sector."""
        idx = np.where(self.Nop == 2)[0]
        return np.linalg.eigvalsh(self.Vop[np.ix_(idx, idx)])[0]


def density_density(Uij):
    """V = sum_{i<j} U_ij n_i n_j."""
    def build(S):
        n = [S.ad[i] @ S.a[i] for i in range(S.M)]
        return sum(Uij[i, j] * n[i] @ n[j] for i in range(S.M) for j in range(i + 1, S.M))
    return build


def psd_pair(M, rng):
    """A random interaction that is positive semidefinite on every particle-number sector."""
    pairs = [(i, j) for i in range(M) for j in range(i + 1, M)]
    B = rng.normal(size=(len(pairs),) * 2) + 1j * rng.normal(size=(len(pairs),) * 2)
    P = B @ B.conj().T / len(pairs)

    def build(S):
        out = 0
        for a, (i, j) in enumerate(pairs):
            for b, (k, l) in enumerate(pairs):
                out = out + P[a, b] * S.ad[i] @ S.ad[j] @ S.a[l] @ S.a[k]
        return out
    return build


class Green:
    """Ground-state (equal-weight) Green's function in the N-particle sector, from the N, N +- 1 blocks."""

    def __init__(self, S, N):
        self.S, self.N = S, N
        I = {K: np.where(S.Nop == K)[0] for K in (N - 1, N, N + 1)}
        self.cd = [S.ad[j][np.ix_(I[N + 1], I[N])] for j in range(S.M)]
        self.c = [S.a[i][np.ix_(I[N - 1], I[N])] for i in range(S.M)]

    def poles(self, h, tol=1e-9):
        S, N, M = self.S, self.N, self.S.M
        w0, v0 = np.linalg.eigh(S.block(h, N)[1])
        deg = int(np.sum(w0 < w0[0] + tol))
        psi = v0[:, :deg]
        wp, vp = np.linalg.eigh(S.block(h, N + 1)[1])
        wm, vm = np.linalg.eigh(S.block(h, N - 1)[1])
        A = np.array([vp.conj().T @ (self.cd[j] @ psi) for j in range(M)]).transpose(1, 0, 2)
        B = np.array([vm.conj().T @ (self.c[i] @ psi) for i in range(M)]).transpose(1, 0, 2)
        Wp = np.einsum("nis,njs->nij", A.conj(), A) / deg
        Wh = np.einsum("nis,njs->nij", B, B.conj()) / deg
        return (wp - w0[0], Wp), (w0[0] - wm, Wh), deg

    def __call__(self, h, zs):
        (pp, Wp), (ph, Wh), _ = self.poles(h)
        p, W = np.concatenate([pp, ph]), np.concatenate([Wp, Wh])
        return np.einsum("zk,kij->zij", 1 / (zs[:, None] - p[None, :]), W)


def hermitian(x, M):
    h = np.zeros((M, M), complex)
    iu = np.triu_indices(M, 1)
    k = len(iu[0])
    h[np.diag_indices(M)] = x[:M]
    h[iu] = x[M:M + k] + 1j * x[M + k:]
    return h + np.triu(h, 1).conj().T


def coords(h):
    iu = np.triu_indices(h.shape[0], 1)
    return np.concatenate([np.real(np.diag(h)), np.real(h[iu]), np.imag(h[iu])])


def rand_h(M, rng, s=1.0):
    X = rng.normal(size=(M, M)) + 1j * rng.normal(size=(M, M))
    return s * (X + X.conj().T) / 2


def min_gap(S, N, rng, starts=8):
    M = S.M
    return min(minimize(lambda x: S.gap(hermitian(x, M), N), rng.normal(size=M * M) * rng.uniform(.3, 5),
                        method="Nelder-Mead", options={"maxiter": 3000}).fun for _ in range(starts))


def hubbard_ring(L, U, eps=0.0):
    """L-site Hubbard ring (mode 2 s + spin), hopping -1, plus a uniform repulsion eps sum_{i<j} n_i n_j."""
    M = 2 * L
    Uij = np.triu(np.full((M, M), eps), 1)
    for s in range(L):
        Uij[2 * s, 2 * s + 1] = U + eps
    h = np.zeros((M, M), complex)
    for s in range(L):
        for sp in (0, 1):
            i, j = 2 * s + sp, 2 * ((s + 1) % L) + sp
            h[i, j] = h[j, i] = -1
    return System(M, density_density(Uij)), h


def main():
    rng = np.random.default_rng(0)
    print("1. Smallest gap over h versus lambda_min(V on pairs)")
    for M in (3, 4, 5):
        for kind in ("density-density", "psd"):
            S = System(M, density_density(np.triu(rng.uniform(.2, 2, (M, M)), 1)) if kind == "density-density"
                       else psd_pair(M, rng))
            gaps = [min_gap(S, N, rng) for N in range(1, M)]
            print(f"   M={M} {kind:15s} lambda2={S.lambda2():.4f} min gap per N:", np.round(gaps, 4))
    print("2. Hubbard ring L=4, U=2, plus uniform repulsion eps (shifts the gap by exactly eps)")
    for eps in (0.0, 0.01, 0.03, 0.05):
        S, h = hubbard_ring(4, 2.0, eps)
        print(f"   eps={eps}: lambda2={S.lambda2():.4f}  gap(N=3)={S.gap(h, 3):.4f}")
    print("3. Pole structure of the symmetric ring (N=3, U=2): particle and hole poles interleave")
    S, h = hubbard_ring(4, 2.0)
    G = Green(S, 3)
    (pp, Wp), (ph, Wh), deg = G.poles(h)
    rows = sorted([(p, "particle", np.trace(W).real) for p, W in zip(pp, Wp) if np.trace(W).real > 1e-9]
                  + [(p, "hole", np.trace(W).real) for p, W in zip(ph, Wh) if np.trace(W).real > 1e-9])
    cum = 0.0
    for p, kind, t in rows:
        cum += t
        if -2.5 < p < 2.5:
            print(f"   pole {p:8.4f} {kind:8s} trace {t:.4f}  cumulative {cum:.4f}")
    print(f"   ground degeneracy {deg}; no cut has cumulative trace exactly N = 3")
    print("4. Local injectivity of h -> G at non-degenerate non-convex points (Jacobian rank)")
    zs = np.concatenate([np.linspace(-6, 6, 13) + .6j, np.linspace(-6, 6, 7) + 2j])
    found = 0
    while found < 3:
        hp = h + 0.004 * rand_h(8, rng)
        if G.poles(hp)[2] != 1 or S.gap(hp, 3) >= 0:
            continue
        found += 1
        x0, G0 = coords(hp), G(hp, zs)
        J = []
        for k in range(64):
            x = x0.copy()
            x[k] += 1e-6
            d = (G(hermitian(x, 8), zs) - G0) / 1e-6
            J.append(np.concatenate([d.real.ravel(), d.imag.ravel()]))
        sv = np.linalg.svd(np.array(J).T, compute_uv=False)
        print(f"   gap {S.gap(hp, 3):.4f}: rank {np.sum(sv > 1e-6 * sv[0])}/64, condition {sv[0] / sv[-1]:.1e}")
    if "--global" in sys.argv:
        print("5. Global least-squares search for h' != h with the same G (non-convex point)")
        G0, x0 = G(hp, zs), coords(hp)
        res = lambda x: (lambda d: np.concatenate([d.real.ravel(), d.imag.ravel()]))(G(hermitian(x, 8), zs) - G0)
        for t in range(16):
            scale = [0.1, 0.3, 1.0, 2.0][t % 4]
            r = least_squares(res, x0 + scale * rng.normal(size=64), max_nfev=300, xtol=1e-14, ftol=1e-14)
            print(f"   start {t:2d} scale {scale}: residual {np.linalg.norm(r.fun):.1e}, "
                  f"|h' - h| {np.linalg.norm(hermitian(r.x, 8) - hp):.1e}")


if __name__ == "__main__":
    main()
