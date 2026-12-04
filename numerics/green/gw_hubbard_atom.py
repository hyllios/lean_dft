"""Self-consistent GW for the half-filled Hubbard atom on the Matsubara axis (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`), item R3, and QM/Green/TwoMode/Ensemble.lean.
The exact Green's function is G = 1/2 [1/(iw + U/2) + 1/(iw - U/2)] at every temperature (two poles).

Conventions (particle-hole symmetry, Hartree cancels the chemical potential, G0 = 1/(iw)):
  chi(iv)      = -(2/beta) sum_n G(iw_n) G(iw_n + iv)        (both spins)
  W(iv)        = U / (1 + U chi(iv)),   Wc = W - U
  Sigma_c(iw)  = -(1/beta) sum_m G(iw + iv_m) Wc(iv_m)
  G            = 1 / (iw - Sigma_c)

Representability tests on a Green's function sampled at Matsubara points:
  * Pick matrix  [(-G(z_i) + conj G(z_j)) / (z_i - conj z_j)] must be positive semidefinite (Herglotz, S2);
  * the numerical rank of the Loewner matrix is the number of poles; a two-mode, one-particle ensemble has at
    most 4 (QM.Green.isNRepGreen_two_mode_four_poles), a pure state at most 2.

Findings (beta = 10..40, particle-hole symmetric paramagnetic sector):
  * the undamped iteration G_{k+1} = D[G_k] falls into a 2-cycle above U_c with U_c * beta ~ 20 (the
    threshold moves slightly with the frequency cutoff), and its
    iterates leave the physical set (Im G(i w_0) > 0): the analogue of the oscillation of the one-point model
    (Berger et al., NJP 16, 113025 (2014)), with beta playing the role of y0^2 (chi0 = beta/2);
  * damped iteration converges from every start to one metallic solution, Herglotz but with ~5 poles
    (exact: 2), hence not representable by any two-mode ensemble;
  * Newton (scipy newton_krylov) from unphysical starts finds an extra fixed point at U = 4 that fails
    the Pick test (that probe is not part of this script), like the
    unphysical roots of the one-point GW quartic.
R2 (second Born, T-matrix, representability-projected iteration), same setting, beta = 20:
  * all three self-consistent approximations (GW, second Born = opposite-spin bubble, T-matrix =
    opposite-spin particle-particle ladder) converge, damped, to Herglotz metallic solutions with 4-5 poles
    (exact: 2 poles at +-U/2), so the N-representability conditions barely detect them;
  * projecting onto the two-mode representable set (at most two particle-hole-symmetric pole pairs, weights
    >= 0 adding up to 1) at every step, with or without the exact second moment, does not repair them: the
    projected fixed point stays next to the unprojected one;
  * the interaction-dependent second-order coefficient Sigma_2 (Sigma = Sigma_HF + Sigma_2/z + ..., exact
    U^2 n(1-n) = U^2/4, QM.Green.tendsto_selfEnergy_hubH_eps_second) separates them: GW and second Born
    satisfy it within ~4%, the T-matrix misses it by ~40% (U = 1, 2). Read Sigma_2 from a fit at mid
    frequencies: at the edge of the frequency grid the truncated sums distort it.
Usage: python3 numerics/green/gw_hubbard_atom.py
"""
import numpy as np
from scipy.optimize import least_squares


class Grid:
    def __init__(self, beta, N):
        self.beta, self.N = beta, N
        self.n = np.arange(-N, N)
        self.wn = (2 * self.n + 1) * np.pi / beta
        self.m = np.arange(-N + 1, N)

    def shift(self, G, mm):
        """G(i w_n + i v_m), with the free tail 1/(iw) outside the grid."""
        idx = np.arange(2 * self.N) + mm
        ok = (idx >= 0) & (idx < 2 * self.N)
        out = np.empty_like(G)
        out[ok] = G[idx[ok]]
        out[~ok] = 1 / (1j * (2 * (self.n[~ok] + mm) + 1) * np.pi / self.beta)
        return out

    def sigma(self, G, U):
        chi = np.array([-(2 / self.beta) * np.sum(G * self.shift(G, mm)) for mm in self.m]).real
        Wc = U / (1 + U * chi) - U
        S = np.zeros(2 * self.N, complex)
        for j, mm in enumerate(self.m):
            S += self.shift(G, mm) * Wc[j]
        return -(1 / self.beta) * S

    def dyson(self, S):
        return 1 / (1j * self.wn - S)

    def exact(self, U):
        a = U / 2
        return 0.5 * (1 / (1j * self.wn + a) + 1 / (1j * self.wn - a))


def pick_min_eig(g, G, npts=8):
    k = g.N
    z = 1j * g.wn[k:k + npts]; x = G[k:k + npts]
    P = (-(x[:, None]) + np.conj(x[None, :])) / (z[:, None] - np.conj(z[None, :]))
    return np.linalg.eigvalsh((P + P.conj().T) / 2).min()


def loewner_rank(g, G, npts=20, tol=1e-8):
    k = g.N
    z = 1j * g.wn[k:k + 2 * npts]; x = G[k:k + 2 * npts]
    L = (x[::2, None] - x[None, 1::2]) / (z[::2, None] - z[None, 1::2])
    sv = np.linalg.svd(L, compute_uv=False)
    return int((sv > tol * sv[0]).sum())


def iterate(g, U, G, alpha=1.0, iters=300):
    hist = []
    for _ in range(iters):
        Gn = g.dyson(g.sigma(G, U))
        hist.append(Gn[g.N].imag)
        G = alpha * Gn + (1 - alpha) * G
    return G, hist


class Approximations(Grid):
    """GW, second Born and T-matrix self-energies for the half-filled atom."""

    def bubble(self, G):
        """Single-spin particle-hole bubble chi1(iv) = -(1/beta) sum_n G(iw_n) G(iw_n + iv)."""
        return np.array([-(1 / self.beta) * np.sum(G * self.shift(G, mm)) for mm in self.m]).real

    def reflect(self, G, mm):
        """G(iv_m - iw_n) = G(iw_{mm - n - 1}), with the free tail outside the grid."""
        idx = mm - self.n - 1 + self.N
        ok = (idx >= 0) & (idx < 2 * self.N)
        tail = 1 / (1j * (2 * (mm - self.n - 1) + 1) * np.pi / self.beta)
        return np.where(ok, G[np.clip(idx, 0, 2 * self.N - 1)], tail)

    def sigma_kind(self, G, U, kind):
        if kind == "GW":
            return self.sigma(G, U)
        if kind == "2B":
            Wc = -U ** 2 * self.bubble(G)
            S = sum(self.shift(G, mm) * Wc[j] for j, mm in enumerate(self.m))
            return -(1 / self.beta) * S
        if kind == "T":
            phi = np.array([(1 / self.beta) * np.sum(G * self.reflect(G, mm)) for mm in self.m])
            Tc = U / (1 + U * phi) - U
            S = sum(self.reflect(G, mm) * Tc[j] for j, mm in enumerate(self.m))
            return (1 / self.beta) * S
        raise ValueError(kind)


def rep_form(g, p):
    """At most two particle-hole-symmetric pole pairs: c f(e1) + (1 - c) f(e2)."""
    e1, e2, c = p
    f = lambda e: 0.5 * (1 / (1j * g.wn - e) + 1 / (1j * g.wn + e))
    return c * f(e1) + (1 - c) * f(e2)


def project(g, G, p0, U=None):
    """Least-squares projection onto rep_form; with U, also impose the exact second moment U^2/4."""
    sl = slice(g.N, g.N + 60)

    def res(p):
        r = rep_form(g, p)[sl] - G[sl]
        extra = [] if U is None else [50 * (p[2] * p[0] ** 2 + (1 - p[2]) * p[1] ** 2 - U ** 2 / 4)]
        return np.concatenate([r.real, r.imag, extra])
    x = least_squares(res, p0, bounds=([0, 0, 0], [np.inf, np.inf, 1])).x
    return rep_form(g, x), x


def sigma2_fit(g, G, wlo=4.0, whi=15.0):
    """Sigma_c(iw) = Sigma_2/(iw) + Sigma_4/(iw)^3 fitted at mid frequencies."""
    S = 1j * g.wn - 1 / G
    sel = (g.wn > wlo) & (g.wn < whi)
    w = g.wn[sel]
    A = np.vstack([-1 / w, 1 / w ** 3]).T
    return np.linalg.lstsq(A, S[sel].imag, rcond=None)[0][0]


if __name__ == "__main__":
    g = Grid(20.0, 200)
    for U in [1.0, 2.0, 4.0]:
        G, h = iterate(g, U, 1 / (1j * g.wn))
        plain = "oscillates" if np.ptp(h[-10:]) > 1e-6 else "converges"
        Gd, _ = iterate(g, U, 1 / (1j * g.wn), alpha=0.3, iters=400)
        print("U=%.0f  plain iteration %s; damped solution: Pick min eig %.1e, poles ~%d (exact %d)"
              % (U, plain, pick_min_eig(g, Gd), loewner_rank(g, Gd), loewner_rank(g, g.exact(U))))
    a = Approximations(20.0, 150)
    for U in [1.0, 2.0]:
        for kind in ["GW", "2B", "T"]:
            G = 1 / (1j * a.wn)
            for _ in range(400):
                G = 0.3 * a.dyson(a.sigma_kind(G, U, kind)) + 0.7 * G
            Gp, p = 1 / (1j * a.wn), np.array([0.1, U, 0.5])
            for _ in range(100):
                Gp, p = project(a, 0.3 * a.dyson(a.sigma_kind(Gp, U, kind)) + 0.7 * Gp, p)
            print("U=%.0f %-2s: Sigma_2 = %.3f (exact %.3f); error vs exact %.2f, projected %.2f"
                  % (U, kind, sigma2_fit(a, G), U ** 2 / 4, np.abs(G - a.exact(U)).max(),
                     np.abs(Gp - a.exact(U)).max()))
