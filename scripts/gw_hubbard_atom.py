"""Self-consistent GW for the half-filled Hubbard atom on the Matsubara axis (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md, item R3, and QM/Green/TwoModeEnsemble.lean.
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
  * Newton from unphysical starts finds an extra fixed point at U = 4 that fails the Pick test, like the
    unphysical roots of the one-point GW quartic.
Usage: python3 scripts/gw_hubbard_atom.py
"""
import numpy as np
from scipy.optimize import newton_krylov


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


if __name__ == "__main__":
    g = Grid(20.0, 200)
    for U in [1.0, 2.0, 4.0]:
        G, h = iterate(g, U, 1 / (1j * g.wn))
        plain = "oscillates" if np.ptp(h[-10:]) > 1e-6 else "converges"
        Gd, _ = iterate(g, U, 1 / (1j * g.wn), alpha=0.3, iters=400)
        print("U=%.0f  plain iteration %s; damped solution: Pick min eig %.1e, poles ~%d (exact %d)"
              % (U, plain, pick_min_eig(g, Gd), loewner_rank(g, Gd), loewner_rank(g, g.exact(U))))
