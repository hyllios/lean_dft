"""Self-consistent second Born, GW and T-matrix for the Hubbard dimer on the Matsubara axis, measured by
representability conditions (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`) (R4.6 follow-up), numerics/green/green_hubbard_dimer.py
(the same approximations one-shot, in pole form), numerics/green/gw_hubbard_atom.py (conventions).

Setting: h = [[e1, -t], [-t, e2]] per spin, on-site U, N = 2, spin-restricted, inverse temperature beta,
Matsubara frequencies w_n, G(iw) = [(iw + mu) - h - U diag(n) - Sigma_c(iw)]^-1 per spin (2 x 2 in sites),
mu adjusted at every step so that the total density is 2. Self-energies (matrix versions of the atom
script; U acts between opposite spins on the same site):
  bubble   chi_ij(iv)  = -(1/beta) sum_n G_ij(iw_n + iv) G_ji(iw_n)           (one spin)
  2B       Sigma_ij(iw) = -(1/beta) sum_m G_ij(iw + iv_m) Wc_ij(iv_m),  Wc = -U^2 chi
  GW       W = (1 + U P)^-1 U with P = 2 chi (both spins), Wc = W - U, same convolution
  T-matrix phi_ij(iv) = (1/beta) sum_n G_ij(iw_n) G_ij(iv - iw_n),  Tc = (1 + U phi)^-1 U - U,
           Sigma_ij(iw) = (1/beta) sum_m G_ji(iv_m - iw) Tc_ij(iv_m)
The conventions are checked against the exact pole formulas of green_hubbard_dimer.py (one-shot on HF).

Tests: Pick matrix (Herglotz); the B.1 inversion, which here reduces exactly to U |n_H - n[G]| because
the static part is U diag(n_H) (n_H: the density used in the Hartree-Fock term, n[G]: the density of the
final G); a gap indicator -Im tr G(i pi/beta) (-> 0 linearly in T for a gapped G); the distance to the
exact G (zero-temperature Lehmann form, same mu).

Findings (2026-11-29, beta = 40, 320 frequencies; 'exact' calibrates the noise: B.1 <= 5e-5):
  * B.1: every one-shot approximation violates it on the asymmetric dimer (U|n_H - n[G]| = 0.08-0.53: the
    occupations under its poles are not the HF occupations of its static part); every self-consistent one
    satisfies it to 1e-9-1e-16 (self-consistent 2B also satisfies D exactly, by construction: its Sigma_2 is
    U^2 n(1-n) with its own n).
  * accuracy moves the other way: one-shot 2B on HF is exact for the symmetric dimer (|G - Gex| = 0); the
    self-consistent 2B is off by 0.06 (U = 2) and 0.20 (U = 4); self-consistency also moves GW away from
    the exact G, and the T-matrix away except at e2 = 1, U = 2 (0.078 -> 0.075) and e1 = -0.5, U = 4
    (0.21 -> 0.19); in the asymmetric U = 4 case one-shot 2B is closest (0.031 vs 0.117 sc) and all
    self-consistent schemes over-polarize (n_1 = 0.62 vs exact 0.57; one-shot 0.53-0.56).
  * all solutions are Herglotz and gapped (-Im G(i pi/beta) ~ T): unlike the half-filled atom (R2), no
    approximation turns the dimer metallic.
  * the self-consistent runs need damping of both Sigma_c and the Hartree density (alpha = 0.1); with
    only Sigma_c damped the asymmetric U = 4 case falls into a density oscillation.
  * not measured: D for self-consistent GW and T-matrix. With frequency-domain convolutions the high-frequency
    Sigma_c is truncation-limited (~30% at w ~ 15-48) and equal-time kernels accumulate O(1) errors; an
    imaginary-time implementation would be needed.

Usage: python3 numerics/green/green_dimer_selfconsistent.py
"""
import importlib.util
import pathlib

import numpy as np

_spec = importlib.util.spec_from_file_location(
    "dimer", pathlib.Path(__file__).with_name("green_hubbard_dimer.py"))
dimer = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(dimer)

I2 = np.eye(2)


class Solver:
    def __init__(self, h, U, beta, Nw):
        self.h, self.U, self.beta, self.N = h, U, beta, Nw
        self.n = np.arange(-Nw, Nw)
        self.wn = (2 * self.n + 1) * np.pi / beta
        self.m = np.arange(-Nw + 1, Nw)
        self.iw = 1j * self.wn

    # ---- grid helpers (free 1/(iw) tail outside the grid)
    def _at(self, G, idx, freq_index):
        ok = (idx >= 0) & (idx < 2 * self.N)
        out = np.empty((len(idx), 2, 2), complex)
        out[ok] = G[idx[ok]]
        w = (2 * freq_index[~ok] + 1) * np.pi / self.beta
        out[~ok] = (1 / (1j * w))[:, None, None] * I2
        return out

    def shift(self, G, mm):
        """G(iw_n + iv_m)."""
        idx = np.arange(2 * self.N) + mm
        return self._at(G, idx, self.n + mm)

    def reflect(self, G, mm):
        """G(iv_m - iw_n) = G(iw_{mm - n - 1})."""
        k = mm - self.n - 1
        return self._at(G, k + self.N, k)

    # ---- self-energies
    def chi(self, G):
        return np.array([-(1 / self.beta) * np.einsum("nij,nji->ij", self.shift(G, mm), G)
                         for mm in self.m])

    def sigma_c(self, G, kind, with_s2=False):
        """Correlation self-energy; with_s2 also returns Sigma_2 = -(1/beta) sum_m K(iv_m), the equal-time
        kernel (the 1/(iw) coefficient of Sigma_c, free of the frequency truncation of the tail)."""
        U = self.U
        if kind in ("2B", "GW"):
            ch = self.chi(G)
            if kind == "2B":
                K = -U ** 2 * ch
            else:
                K = np.array([np.linalg.solve(I2 + U * 2 * c, U * I2) - U * I2 for c in ch])
            S = -(1 / self.beta) * sum(self.shift(G, mm) * K[j][None] for j, mm in enumerate(self.m))
        elif kind == "T":
            phi = np.array([(1 / self.beta) * np.einsum("nij,nij->ij", G, self.reflect(G, mm))
                            for mm in self.m])
            K = np.array([np.linalg.solve(I2 + U * p, U * I2) - U * I2 for p in phi])
            S = (1 / self.beta) * sum(np.transpose(self.reflect(G, mm), (0, 2, 1)) * K[j][None]
                                      for j, mm in enumerate(self.m))
        else:
            raise ValueError(kind)
        if with_s2:
            return S, (-(1 / self.beta) * K.sum(0)).real
        return S

    # ---- Dyson, density, chemical potential
    def dyson(self, Sc, nd, mu):
        A = (self.iw + mu)[:, None, None] * I2 - self.h - self.U * np.diag(nd) - Sc
        return np.linalg.inv(A)

    def density(self, G, M1):
        """n_ij = <c_j^dag c_i>... returned as the matrix (1/beta) sum_n G(iw_n) e^{iw_n 0+}."""
        tail = 1 / self.iw[:, None, None] * I2 + M1[None] / (self.iw ** 2)[:, None, None]
        return 0.5 * I2 - (self.beta / 4) * M1 + (1 / self.beta) * (G - tail).sum(0).real

    def solve_mu(self, Sc, nd):
        def ntot(mu):
            G = self.dyson(Sc, nd, mu)
            M1 = self.h - mu * I2 + self.U * np.diag(nd)
            return 2 * np.trace(self.density(G, M1)), G
        lo, hi = -20.0, 20.0
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if ntot(mid)[0] > 2:
                hi = mid
            else:
                lo = mid
        return 0.5 * (lo + hi)

    def run(self, kind, iters=1500, alpha=0.1, selfconsistent=True, G0=None, nd0=None):
        """Self-consistent (or one-shot from (G0, nd0)) solution with N = 2."""
        eps, phi, nsite, hHF = dimer.rhf(self.h, self.U)
        nd = nsite.copy() if nd0 is None else nd0.copy()
        mu = 0.5 * (eps[0] + eps[1])
        G = self.dyson(np.zeros((2 * self.N, 2, 2)), nd, mu) if G0 is None else G0
        Sc = np.zeros((2 * self.N, 2, 2), complex)
        for it in range(iters if selfconsistent else 1):
            G_old = G
            Sc_new = self.sigma_c(G, kind)
            Sc = Sc_new if (it == 0 or not selfconsistent) else alpha * Sc_new + (1 - alpha) * Sc
            mu = self.solve_mu(Sc, nd)
            G = self.dyson(Sc, nd, mu)
            if selfconsistent:
                M1 = self.h - mu * I2 + self.U * np.diag(nd)
                nd = alpha * np.real(np.diag(self.density(G, M1))) + (1 - alpha) * nd
                if it > 5 and np.abs(G - G_old).max() < 1e-10:
                    break
        self.last = (it + 1, float(np.abs(G - G_old).max()))
        return G, Sc, mu, nd


def pick_min_eig(s, G, npts=8):
    k = s.N
    z = s.iw[k:k + npts]
    worst = np.inf
    for v in (np.array([1, 0]), np.array([0, 1]), np.array([1, 1]) / np.sqrt(2), np.array([1, -1]) / np.sqrt(2)):
        x = np.einsum("i,nij,j->n", v, G[k:k + npts], v)
        P = (-(x[:, None]) + np.conj(x[None, :])) / (z[:, None] - np.conj(z[None, :]))
        worst = min(worst, np.linalg.eigvalsh((P + P.conj().T) / 2).min())
    return worst


def exact_matsubara(s, h, U, mu):
    poles, weights, gamma = dimer.exact_poles(h, U)
    G = np.array([sum(W / (z + mu - p) for p, W in zip(poles, weights)) for z in s.iw])
    return G, np.real(np.diag(gamma))


def tests(s, G, mu, nd, label, Gex, extra=""):
    """B.1 defect U|n_H - n[G]| (the static part is U diag(n_H))."""
    M1 = s.h - mu * I2 + s.U * np.diag(nd)
    n = np.real(np.diag(s.density(G, M1)))
    print(f"   {label:12s} Pick {pick_min_eig(s, G):+.1e}  B.1 {s.U * np.abs(nd - n).max():.2e}"
          f"  n {np.round(n, 4)}"
          f"  -ImtrG(iw0) {-np.trace(G[s.N]).imag:.3f}  |G-Gex| {np.abs(G - Gex).max():.3f}{extra}")


def main():
    # convention check: one-shot on HF, low temperature, versus the pole formulas
    h = np.array([[0.0, -1.0], [-1.0, 1.0]])
    U = 2.0
    s = Solver(h, U, 60.0, 600)
    eps, phi, nsite, hHF = dimer.rhf(h, U)
    mu = 0.5 * (eps[0] + eps[1])
    G0 = s.dyson(np.zeros((2 * s.N, 2, 2)), nsite, mu)
    print("1. Convention check (one-shot on HF, beta = 60): |Sigma_Matsubara - Sigma_poles| at the first 40 w_n")
    for kind, fn in (("2B", dimer.sigma_2b), ("GW", dimer.sigma_gw), ("T", dimer.sigma_tmatrix)):
        Sm = s.sigma_c(G0, kind)
        ws, vs = fn(eps, phi, U)
        k = s.N
        Sp = np.array([sum(np.outer(v, v) / (z + mu - w) for w, v in zip(ws, vs)) for z in s.iw[k:k + 40]])
        print(f"   {kind}: {np.abs(Sm[k:k + 40] - Sp).max():.2e}")
    print("2. One-shot versus self-consistent (N = 2), tests on the Matsubara axis")
    print("   (B.1 = U |n_Hartree - n[G]|; 'exact' calibrates the test noise)")
    for (e1, e2, t, U) in [(0, 0, 1, 2), (0, 0, 1, 4), (0, 1, 1, 2), (-0.5, 1.5, 1, 4)]:
        h = np.array([[e1, -t], [-t, e2]], float)
        print(f"  e1={e1} e2={e2} t={t} U={U}")
        beta = 40.0
        s = Solver(h, U, beta, int(8 * beta))
        for kind in ("2B", "GW", "T"):
            for sc in (False, True):
                G, Sc, mu, nd = s.run(kind, selfconsistent=sc)
                Gex, nex = exact_matsubara(s, h, U, mu)
                if kind == "2B" and not sc:
                    tests(s, Gex, mu, nex, "exact", Gex)
                conv = f"  iters {s.last[0]} dG {s.last[1]:.0e}" if sc else ""
                tests(s, G, mu, nd, f"{kind}{' sc' if sc else ' 1s'}", Gex, conv)


if __name__ == "__main__":
    main()
