"""Hubbard rings at finite temperature: approximate Green's functions measured against V-representability
(exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`) §5g (B4.9/B4.10, L.1-L.3), Lean
QM/Green/Thermal.lean and QM/Green/LocalGreen.lean; numerics/green/green_dimer_selfconsistent.py (the same
approximations on the dimer, conventions checked there against pole formulas).

Setting: L-site ring, h = -t (nearest neighbours) + diag(eps), on-site U, spin-restricted, grand canonical at
fixed (beta, mu). Exact thermal G by exact diagonalization in (N_up, N_dn) sectors; approximations (HF, second
Born, GW, T-matrix; one-shot on HF and self-consistent) on the Matsubara axis at the same (beta, mu).

What B4.10 adds. At T > 0 the thermal G determines h (fixed V, beta, mu), so V-representability of a G is
decided by a round trip: h_rec = M1[G] - Sigma_HF[gamma[G]] (B.1; here h_rec = h + U diag(n_H - n[G])), then
G is V-representable iff G = G_exact[h_rec]. For a self-consistent (Phi-derivable) scheme n_H = n[G], so
h_rec = h, and the approximate G is V-representable only if it is exact. The numbers below measure *how far*:
  rt    = |G - G_exact[h_rec]|            (round-trip defect; 0 iff representable)
  d_rep = min_{h'} |G - G_exact[h']|      (distance to the V-representable set, h' real symmetric)
  d_loc = min_{v'} |G_aa - G_exact[t + diag v']_aa|   (local G against fixed hopping, L.2: the DMFT question)
with |.| the max-abs over the first NFIT Matsubara frequencies; 'exact' calibrates the noise of the fits.

Findings (2026-11-30, L = 4, t = 1, mu = U/2, 240 frequencies at beta = 5; conventions checked: at U = 0 every
scheme equals the exact G to 4e-15, HF errors scale as U^2 and one-shot 2B errors as U^3):
  * every approximation is Herglotz (Pick test >= -7e-14) and the self-consistent ones satisfy B.1 (h_rec = h to
    1e-9), yet none is V-representable: rt = |G - Gex| = 0.15-0.94, as B4.10 predicts for a Phi-derivable scheme;
  * the distance to the whole V-representable set (d_rep, an upper bound: local least-squares fit over all real
    symmetric h') is 0.015-0.55, i.e. roughly a third to two thirds of the error, and the nearest representable G
    belongs to an h' far from h (|h_fit - h| = 0.1-2.5): fitting a "best h" to an approximate G is a poor guide;
  * the local test (d_loc, fixed hopping, on-site potentials only: the L.2 / DMFT question) is of the same size:
    no approximate local G is the local G of any on-site potential;
  * one-shot 2B is the closest to both the exact G and the representable set (0.015-0.06); self-consistency moves
    every scheme away from both (2B: 0.03 -> 0.16 at U = 2, 0.12 -> 0.67 at U = 4, beta = 10), and GW and the
    T-matrix are farther still. HF is the worst (up to 1.5).
  * L = 6 (--nofit): the same ordering (one-shot 2B best, self-consistency worse, HF worst; all Herglotz; sc
    schemes satisfy B.1 to 1e-9), but errors 5-10x smaller (rt 0.007-0.21). The 4-site ring at half filling is
    special: its HF levels k = +-pi/2 are degenerate at the Fermi level, which makes it strongly correlated.

Usage: python3 numerics/green/green_ring_thermal.py [L] [--nofit]   (L = 6 with fits takes hours; use --nofit)
"""
import itertools
import sys

import numpy as np
from scipy.optimize import least_squares

NFIT = 24


# ---------------------------------------------------------------- exact diagonalization by sectors
def sector_states(L, n):
    return [s for s in range(1 << L) if bin(s).count("1") == n]


def hop_sign(s, i, j):
    """Sign of c_i^dag c_j on bitmask s (j occupied, i empty or i == j)."""
    if i == j:
        return 1
    lo, hi = min(i, j), max(i, j)
    mask = ((1 << hi) - 1) ^ ((1 << (lo + 1)) - 1)
    return -1 if bin(s & mask).count("1") % 2 else 1


def sector_ham(h, U, ups, dns):
    L = h.shape[0]
    iu = {s: k for k, s in enumerate(ups)}
    idn = {s: k for k, s in enumerate(dns)}
    nd = len(dns)
    H = np.zeros((len(ups) * nd, len(ups) * nd))
    for a, u in enumerate(ups):
        for b, d in enumerate(dns):
            r = a * nd + b
            H[r, r] += U * bin(u & d).count("1")
            for i in range(L):
                for j in range(L):
                    if h[i, j] == 0:
                        continue
                    if (u >> j) & 1 and (i == j or not (u >> i) & 1):
                        u2 = u ^ (1 << j) ^ (1 << i) if i != j else u
                        H[iu[u2] * nd + b, r] += h[i, j] * hop_sign(u, i, j)
                    if (d >> j) & 1 and (i == j or not (d >> i) & 1):
                        d2 = d ^ (1 << j) ^ (1 << i) if i != j else d
                        H[r - b + idn[d2], r] += h[i, j] * hop_sign(d, i, j)
    return H


class ExactThermal:
    """Exact thermal G_up(i w_n) (L x L) for h + U at (beta, mu); poles measured from mu."""

    def __init__(self, L):
        self.L = L
        self.st = {n: sector_states(L, n) for n in range(L + 1)}
        # annihilation c_{i up}: sector (nu, nd) -> (nu - 1, nd), configuration basis, only on the up part
        self.ann = {}
        for nu in range(1, L + 1):
            src, dst = self.st[nu], self.st[nu - 1]
            idst = {s: k for k, s in enumerate(dst)}
            for i in range(L):
                A = np.zeros((len(dst), len(src)))
                for k, u in enumerate(src):
                    if (u >> i) & 1:
                        sgn = -1 if bin(u & ((1 << i) - 1)).count("1") % 2 else 1
                        A[idst[u ^ (1 << i)], k] = sgn
                self.ann[nu, i] = A

    def green(self, h, U, beta, mu, iw):
        """sum over transitions b (one more up electron) -> a of (w_a + w_b) X X^T / (i w - (K_b - K_a))."""
        L = self.L
        iw = np.atleast_1d(iw)
        eig = {}
        for nu in range(L + 1):
            for nd in range(L + 1):
                E, V = np.linalg.eigh(sector_ham(h, U, self.st[nu], self.st[nd]))
                eig[nu, nd] = (E - mu * (nu + nd), V)
        Kmin = min(E.min() for E, _ in eig.values())
        Z = sum(np.exp(-beta * (E - Kmin)).sum() for E, _ in eig.values())
        G = np.zeros((len(iw), L, L), complex)
        for nu in range(1, L + 1):
            for nd in range(L + 1):
                Eb, Vb = eig[nu, nd]
                Ea, Va = eig[nu - 1, nd]
                wb = np.exp(-beta * (Eb - Kmin)) / Z
                wa = np.exp(-beta * (Ea - Kmin)) / Z
                Id = np.eye(len(self.st[nd]))
                X = np.array([Va.T @ np.kron(self.ann[nu, i], Id) @ Vb for i in range(L)])
                F = (wa[:, None] + wb[None, :])[None] / (iw[:, None, None] - (Eb[None, :] - Ea[:, None])[None])
                G += np.einsum("iab,jab,nab->nij", X, X, F)
        return G


# ---------------------------------------------------------------- Matsubara approximations (L x L)
class Solver:
    def __init__(self, h, U, beta, mu, Nw):
        self.h, self.U, self.beta, self.mu, self.N = h, U, beta, mu, Nw
        self.L = h.shape[0]
        self.I = np.eye(self.L)
        self.n = np.arange(-Nw, Nw)
        self.iw = 1j * (2 * self.n + 1) * np.pi / beta
        self.m = np.arange(-Nw + 1, Nw)

    def _at(self, G, idx, freq_index):
        ok = (idx >= 0) & (idx < 2 * self.N)
        out = np.empty((len(idx), self.L, self.L), complex)
        out[ok] = G[idx[ok]]
        w = (2 * freq_index[~ok] + 1) * np.pi / self.beta
        out[~ok] = (1 / (1j * w))[:, None, None] * self.I
        return out

    def shift(self, G, mm):
        return self._at(G, np.arange(2 * self.N) + mm, self.n + mm)

    def reflect(self, G, mm):
        k = mm - self.n - 1
        return self._at(G, k + self.N, k)

    def chi(self, G):
        return np.array([-(1 / self.beta) * np.einsum("nij,nji->ij", self.shift(G, mm), G) for mm in self.m])

    def sigma_c(self, G, kind):
        U, I = self.U, self.I
        if kind == "HF":
            return np.zeros_like(G)
        if kind in ("2B", "GW"):
            ch = self.chi(G)
            K = -U ** 2 * ch if kind == "2B" else \
                np.array([np.linalg.solve(I + U * 2 * c, U * I) - U * I for c in ch])
            return -(1 / self.beta) * sum(self.shift(G, mm) * K[j][None] for j, mm in enumerate(self.m))
        phi = np.array([(1 / self.beta) * np.einsum("nij,nij->ij", G, self.reflect(G, mm)) for mm in self.m])
        K = np.array([np.linalg.solve(I + U * p, U * I) - U * I for p in phi])
        return (1 / self.beta) * sum(np.transpose(self.reflect(G, mm), (0, 2, 1)) * K[j][None]
                                     for j, mm in enumerate(self.m))

    def dyson(self, Sc, nd):
        A = (self.iw + self.mu)[:, None, None] * self.I - self.h - self.U * np.diag(nd) - Sc
        return np.linalg.inv(A)

    def density(self, G, nd):
        M1 = self.h - self.mu * self.I + self.U * np.diag(nd)
        tail = 1 / self.iw[:, None, None] * self.I + M1[None] / (self.iw ** 2)[:, None, None]
        return 0.5 * self.I - (self.beta / 4) * M1 + (1 / self.beta) * (G - tail).sum(0).real

    def hf(self, iters=2000, alpha=0.3):
        nd = np.full(self.L, 0.5)
        for _ in range(iters):
            G = self.dyson(np.zeros((2 * self.N, self.L, self.L)), nd)
            new = np.real(np.diag(self.density(G, nd)))
            if np.abs(new - nd).max() < 1e-12:
                break
            nd = alpha * new + (1 - alpha) * nd
        return nd

    def run(self, kind, sc, iters=1500, alpha=0.15):
        nd = self.hf()
        Sc = np.zeros((2 * self.N, self.L, self.L), complex)
        G = self.dyson(Sc, nd)
        if kind == "HF":
            return G, nd
        for it in range(iters if sc else 1):
            G_old = G
            new = self.sigma_c(G, kind)
            Sc = new if (it == 0 or not sc) else alpha * new + (1 - alpha) * Sc
            G = self.dyson(Sc, nd)
            if sc:
                nd = alpha * np.real(np.diag(self.density(G, nd))) + (1 - alpha) * nd
                if it > 5 and np.abs(G - G_old).max() < 1e-9:
                    break
        return G, nd


def pick_min_eig(iw, G, npts=8):
    z = iw[:npts]
    L = G.shape[1]
    vecs = [np.eye(L)[i] for i in range(L)] + [np.ones(L) / np.sqrt(L)]
    worst = np.inf
    for v in vecs:
        x = np.einsum("i,nij,j->n", v, G[:npts], v)
        P = (-(x[:, None]) + np.conj(x[None, :])) / (z[:, None] - np.conj(z[None, :]))
        worst = min(worst, np.linalg.eigvalsh((P + P.conj().T) / 2).min())
    return worst


# ---------------------------------------------------------------- representability distances
def sym_from(p, L):
    A = np.zeros((L, L))
    A[np.triu_indices(L)] = p
    return A + np.triu(A, 1).T


def d_rep(ex, G, h0, U, beta, mu, iw):
    L = h0.shape[0]

    def res(p):
        d = ex.green(sym_from(p, L), U, beta, mu, iw) - G
        return np.concatenate([d.real.ravel(), d.imag.ravel()])
    x0 = h0[np.triu_indices(L)]
    r = least_squares(res, x0, bounds=(x0 - 5, x0 + 5), xtol=1e-12, ftol=1e-12, gtol=1e-12)
    hfit = sym_from(r.x, L)
    return np.abs(ex.green(hfit, U, beta, mu, iw) - G).max(), hfit


def d_loc(ex, G, t_hop, v0, U, beta, mu, iw):
    def res(v):
        Gx = ex.green(t_hop + np.diag(v), U, beta, mu, iw)
        d = np.einsum("nii->ni", Gx) - np.einsum("nii->ni", G)
        return np.concatenate([d.real.ravel(), d.imag.ravel()])
    r = least_squares(res, v0, bounds=(v0 - 5, v0 + 5), xtol=1e-12, ftol=1e-12, gtol=1e-12)
    Gx = ex.green(t_hop + np.diag(r.x), U, beta, mu, iw)
    return np.abs(np.einsum("nii->ni", Gx) - np.einsum("nii->ni", G)).max(), r.x


def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    fit = "--nofit" not in sys.argv
    ex = ExactThermal(L)
    rng = np.random.default_rng(1)
    t_hop = np.zeros((L, L))
    for i in range(L):
        t_hop[i, (i + 1) % L] = t_hop[(i + 1) % L, i] = -1.0
    print(f"Hubbard ring, L = {L}, t = 1; |.| = max over the first {NFIT} Matsubara frequencies")
    for U, beta, disorder in [(2.0, 5.0, 0.0), (2.0, 5.0, 0.5), (4.0, 5.0, 0.5), (4.0, 10.0, 0.5)]:
        eps = disorder * rng.standard_normal(L)
        eps -= eps.mean()
        h = t_hop + np.diag(eps)
        mu = U / 2
        s = Solver(h, U, beta, mu, int(10 * beta))
        k = s.N
        iw = s.iw[k:k + NFIT]
        Gex = ex.green(h, U, beta, mu, iw)
        print(f"  U={U} beta={beta} eps={np.round(eps, 3)} mu={mu}")
        nex = None
        for kind, sc in [("exact", None), ("HF", True), ("2B", False), ("2B", True), ("GW", False), ("GW", True),
                         ("T", False), ("T", True)]:
            if kind == "exact":
                G = Gex
                hrec = h
            else:
                Gfull, nd = s.run(kind, sc)
                G = Gfull[k:k + NFIT]
                n = np.real(np.diag(s.density(Gfull, nd)))
                hrec = h + U * np.diag(nd - n)
            rt = np.abs(G - ex.green(hrec, U, beta, mu, iw)).max()
            if fit:
                dr, hfit = d_rep(ex, G, hrec, U, beta, mu, iw)
                dl, vfit = d_loc(ex, G, t_hop, np.diag(hrec).copy(), U, beta, mu, iw)
            else:
                dr, hfit, dl, vfit = np.nan, h, np.nan, eps
            label = kind if kind == "exact" else f"{kind} {'sc' if sc else '1s'}"
            print(f"   {label:9s} Pick {pick_min_eig(iw, G):+.1e}  |h_rec-h| {np.abs(hrec - h).max():.1e}"
                  f"  |G-Gex| {np.abs(G - Gex).max():.1e}  rt {rt:.1e}  d_rep {dr:.1e}"
                  f" (|h_fit-h| {np.abs(hfit - h).max():.2f})  d_loc {dl:.1e}"
                  f" (|v_fit-eps| {np.abs(vfit - eps).max():.2f})")


if __name__ == "__main__":
    main()
