"""Hubbard dimer at half filling: exact Green's function versus HF, second Born, GW and T-matrix,
measured by representability conditions (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`), item R4.6, and QM/Green/HubbardDimer.lean
(R4.1-R4.5, symmetric dimer). Here the dimer may be asymmetric: h = [[e1, -t], [-t, e2]] per spin,
on-site U, N = 2, zero temperature, spin-restricted.

Every approximation is one-shot on top of restricted Hartree-Fock (orbitals phi_a, energies eps_a,
occupations f_a) and gives a self-energy with simple poles, Sigma(z) = Sigma_HF + sum_k v_k v_k^T/(z - w_k).
The Green's function G = (z - h_HF - Sigma_c(z))^-1 is then computed exactly by "upfolding":
the eigenvalues of [[h_HF, V], [V^T, diag w]] are the poles of G and the first block of the
eigenvectors gives the rank-one weights. Approximations (opposite-spin interaction U n_up n_dn):
  * HF: Sigma_c = 0.
  * 2B (second Born): Sigma_ij = U^2 sum_{abc} phi_a(i)phi_a(j) phi_b(i)phi_b(j) phi_c(i)phi_c(j)
    [(1-f_a)(1-f_b)f_c + f_a f_b (1-f_c)] / (z - (eps_a + eps_b - eps_c)).
  * GW (spin-summed RPA bubble, as in numerics/green/gw_hubbard_atom.py): one plasmon Omega^2 = D^2 + 4 D U |rho|^2,
    D = eps_1 - eps_0, rho(i) = phi_0(i) phi_1(i); Sigma_c = U^2 (2D/Omega) sum_a phi_a phi_a^T rho rho^T
    / (z - eps_a +- Omega) (+ for occupied a, - for empty a; entrywise products).
  * T-matrix (opposite-spin particle-particle ladder): pp-RPA on the pair densities phi_a(i)^2; the pp poles
    enter Sigma through the occupied hole line and the hh poles through the empty line.

Tests (all from the Lean development):
  * Herglotz: the residues v_k v_k^T of Sigma_c are positive semidefinite (S2).
  * C.1 cut: a gapped N-particle ground state has a cut x with weight trace exactly N below it
    (QM.Green.eq_of_greenEns_eq_of_gap); report min_x |tr C(x) - N| over cuts between poles.
  * B.1 inversion: h_rec = M1[G] - Sigma_HF[gamma_cut] (QM.Green.eq_of_hasFirstMoment) versus the true h.
  * D (Sigma_2): for an on-site interaction, (Sigma_2)_{ii,sigma} = U^2 n_i(1 - n_i) with n_i the opposite-spin
    density of the state (QM.Green.sigma2_eq_kV); compare with gamma_cut.
  * symmetric dimer: exact poles, weights and self-energy against QM.Green.Dimer.greenMat_hubbardDimer and
    selfEnergy_hubbardDimer.

Findings (2026-11-29; one-shot approximations on restricted HF, five parameter sets):
  * symmetric dimer: the exact G and Sigma agree with the Lean closed forms to ~1e-15;
  * the exact G passes all tests to rounding (cut trace exactly 2, h_rec = h, diag Sigma_2 = U^2 n(1-n));
  * HF passes the cut and inversion tests trivially but has Sigma_2 = 0, so it fails D at every U;
  * second Born passes all three tests exactly in the symmetric case (there gamma_cut = gamma_HF and its
    Sigma_2 is U^2 n^HF (1 - n^HF)); for an asymmetric dimer it keeps an exact particle-number cut but fails
    the inversion (|h_rec - h| ~ 0.1-0.5) and D, because the gamma under its poles differs from the HF
    gamma that builds its static part: one-shot non-self-consistency is detected by B.1;
  * GW (spin-summed bubble, which also screens the same-spin channel) keeps the particle-number cut but
    fails D already in the symmetric case (diag Sigma_2 off by 0.1-0.5) and B.1 when asymmetric;
  * the T-matrix (opposite-spin pp ladder, checked against the Matsubara implementation of
    green_dimer_selfconsistent.py) keeps the particle-number cut, fails D badly (diag Sigma_2 off by up to
    1.7 at U = 4, also in the symmetric case) and fails B.1 when asymmetric. (A first version of this script
    had a sign error in the pp propagator and wrongly reported a failure of the C.1 cut.)
  * all three one-shot approximations keep an exact particle-number cut (trace 2 below the gap): the C.1 cut
    does not separate them here; B.1 detects non-self-consistency, D detects the wrong interaction channels.
  Caveats: one-shot only (self-consistent versions not explored here); the GW and T-matrix channels are one
  convention each, not unique.

Usage: python3 numerics/green/green_hubbard_dimer.py
"""
import itertools

import numpy as np


# ---------------------------------------------------------------- exact solution (4 modes)

def ann_ops(M):
    D = 2 ** M
    out = []
    for i in range(M):
        A = np.zeros((D, D))
        for s in range(D):
            if s >> i & 1:
                A[s ^ (1 << i), s] = (-1) ** bin(s & ((1 << i) - 1)).count("1")
        out.append(A)
    return out


def exact_poles(h2, U, N=2):
    """Exact ground-state Lehmann data (spin-up block): modes 0 = 1up, 1 = 1dn, 2 = 2up, 3 = 2dn."""
    a = ann_ops(4)
    ad = [x.T for x in a]
    n = [ad[i] @ a[i] for i in range(4)]
    up, dn = [0, 2], [1, 3]
    H = U * (n[0] @ n[1] + n[2] @ n[3])
    for (i, j) in itertools.product(range(2), repeat=2):
        H = H + h2[i, j] * (ad[up[i]] @ a[up[j]] + ad[dn[i]] @ a[dn[j]])
    Nop = np.diag(sum(n)).round().astype(int)
    idx = np.where(Nop == N)[0]
    w, v = np.linalg.eigh(H[np.ix_(idx, idx)])
    assert w[1] - w[0] > 1e-9, "degenerate ground state"
    psi = np.zeros(16)
    psi[idx] = v[:, 0]
    E0 = w[0]
    W, V = np.linalg.eigh(H)
    poles, weights = [], []
    for k in range(16):
        x = np.array([V[:, k] @ ad[m] @ psi for m in up])   # particle <k|c_m^dag|psi>
        if np.abs(x).max() > 1e-12:
            poles.append(W[k] - E0)
            weights.append(np.outer(x, x))
        y = np.array([V[:, k] @ a[m] @ psi for m in up])    # hole <k|c_m|psi>
        if np.abs(y).max() > 1e-12:
            poles.append(E0 - W[k])
            weights.append(np.outer(y, y))
    gamma = np.array([[psi @ ad[up[i]] @ a[up[j]] @ psi for j in range(2)] for i in range(2)])
    return np.array(poles), np.array(weights), gamma


# ---------------------------------------------------------------- restricted Hartree-Fock

def rhf(h2, U, iters=500):
    """Restricted HF for N = 2 (one doubly occupied orbital). Returns eps, phi (columns), n_i, h_HF."""
    nsite = np.full(2, 0.5)
    for _ in range(iters):
        hHF = h2 + np.diag(U * nsite)
        eps, phi = np.linalg.eigh(hHF)
        new = phi[:, 0] ** 2
        if np.abs(new - nsite).max() < 1e-14:
            break
        nsite = 0.5 * nsite + 0.5 * new
    hHF = h2 + np.diag(U * nsite)
    eps, phi = np.linalg.eigh(hHF)
    return eps, phi, phi[:, 0] ** 2, hHF


# ---------------------------------------------------------------- self-energies as pole sums

def sigma_2b(eps, phi, U):
    f = np.array([1.0, 0.0])
    ws, vs = [], []
    for a, b, c in itertools.product(range(2), repeat=3):
        occ = (1 - f[a]) * (1 - f[b]) * f[c] + f[a] * f[b] * (1 - f[c])
        if occ == 0:
            continue
        ws.append(eps[a] + eps[b] - eps[c])
        vs.append(U * phi[:, a] * phi[:, b] * phi[:, c])
    return np.array(ws), np.array(vs)


def sigma_gw(eps, phi, U):
    D = eps[1] - eps[0]
    rho = phi[:, 0] * phi[:, 1]
    Om = np.sqrt(D ** 2 + 4 * D * U * rho @ rho)
    amp = U * np.sqrt(2 * D / Om)
    ws, vs = [], []
    for a, sgn in ((0, -1), (1, +1)):
        ws.append(eps[a] + sgn * Om)
        vs.append(amp * phi[:, a] * rho)
    return np.array(ws), np.array(vs)


def sigma_tmatrix(eps, phi, U):
    """Opposite-spin particle-particle ladder, T = (1 + U phi_pp)^-1 U with
    phi_pp(w) = -[r11 r11^T/(w - 2 eps_1) - r00 r00^T/(w - 2 eps_0)], r_aa(i) = phi_a(i)^2 (the Matsubara
    convention of green_dimer_selfconsistent.py). Poles of T: eigenvalues of diag(E) + U R diag(sigma);
    Sigma(z) = sum_m sum_c (f_c + n_B(Omega_m - 2mu)) (R_m o P_c)/(z - (Omega_m - eps_c)) at T = 0."""
    r = [phi[:, 1] ** 2, phi[:, 0] ** 2]
    E = np.array([2 * eps[1], 2 * eps[0]])
    sig = np.array([1.0, -1.0])
    R = np.array([[a @ b for b in r] for a in r])
    Om = np.real(np.linalg.eigvals(np.diag(E) + U * R * sig[None, :]))
    two_mu = eps[0] + eps[1]
    phipp = lambda w: -sum(sig[q] * np.outer(r[q], r[q]) / (w - E[q]) for q in range(2))
    Tc = lambda w: np.linalg.solve(np.eye(2) + U * phipp(w), U * np.eye(2)) - U * np.eye(2)
    f = np.array([1.0, 0.0])
    ws, vs = [], []
    for O in Om:
        d = 1e-7j
        Rm = (d * Tc(O + d)).real
        nB = 0.0 if O > two_mu else -1.0
        for c in range(2):
            fac = f[c] + nB
            if fac == 0:
                continue
            W = fac * Rm * np.outer(phi[:, c], phi[:, c])
            lam, vec = np.linalg.eigh(W)
            k = np.argmax(np.abs(lam))
            ws.append(O - eps[c])
            vs.append(np.sqrt(max(lam[k], 0.0)) * vec[:, k])
            if lam[k] < -1e-12:
                raise ValueError("negative self-energy residue: not Herglotz")
    return np.array(ws), np.array(vs)


def upfold(hHF, ws, vs):
    """Poles and weights of G = (z - hHF - sum v v^T/(z - w))^-1."""
    k = len(ws)
    big = np.zeros((2 + k, 2 + k))
    big[:2, :2] = hHF
    for m in range(k):
        big[:2, 2 + m] = vs[m]
        big[2 + m, :2] = vs[m]
        big[2 + m, 2 + m] = ws[m]
    e, u = np.linalg.eigh(big)
    return e, np.array([np.outer(u[:2, n], u[:2, n]) for n in range(len(e))])


# ---------------------------------------------------------------- tests

def cut_test(poles, weights, N=2):
    """min over cuts of |trace(both spins) of the weight below - N|, and gamma (one spin) at the best cut."""
    order = np.argsort(poles)
    p, W = poles[order], weights[order]
    best, gbest = np.inf, None
    cum = np.zeros((2, 2))
    for k in range(len(p) - 1):
        cum = cum + W[k]
        if p[k + 1] - p[k] > 1e-9:
            dev = abs(2 * np.trace(cum) - N)
            if dev < best:
                best, gbest = dev, cum.copy()
    return best, gbest.T   # weight below the cut is gamma^T


def moments(poles, weights):
    return (np.einsum("k,kij->ij", poles, weights), np.einsum("k,kij->ij", poles ** 2, weights))


def report(name, poles, weights, h2, U, sig_res=None):
    dev, gam = cut_test(poles, weights)
    M1, M2 = moments(poles, weights)
    n = np.diag(gam)
    h_rec = M1 - np.diag(U * n)              # Sigma_HF of U n_up n_dn: U n_{i, opposite spin}
    S2 = M2 - M1 @ M1
    d_s2 = np.abs(np.diag(S2) - U ** 2 * n * (1 - n)).max()
    herg = "" if sig_res is None else f"  Herglotz(min eig of residues) {min(np.linalg.eigvalsh(np.outer(v, v)).min() for v in sig_res):+.1e}"
    print(f"   {name:9s} poles {len(poles):2d}  |trC-2|min {dev:.3e}  |h_rec-h| {np.abs(h_rec - h2).max():.3e}"
          f"  |diagS2-U^2n(1-n)| {d_s2:.3e}{herg}")


def main():
    print("1. Symmetric dimer: exact poles/weights versus the Lean closed forms (t = 1, U = 2.5)")
    t, U = 1.0, 2.5
    h2 = np.array([[0, -t], [-t, 0]])
    poles, weights, _ = exact_poles(h2, U)
    c = np.sqrt(U ** 2 + 16 * t ** 2)
    Pb = np.full((2, 2), 0.5)
    Pa = np.array([[0.5, -0.5], [-0.5, 0.5]])
    z = 0.3 + 0.7j
    G = sum(W / (z - p) for p, W in zip(poles, weights))
    gb = (0.5 + 2 * t / c) / (z - (U / 2 + t - c / 2)) + (0.5 - 2 * t / c) / (z - (U / 2 + t + c / 2))
    ga = (0.5 - 2 * t / c) / (z - (U / 2 - t - c / 2)) + (0.5 + 2 * t / c) / (z - (U / 2 - t + c / 2))
    print(f"   |G - (g_b P_b + g_a P_a)| = {np.abs(G - gb * Pb - ga * Pa).max():.1e}")
    Sig = z * np.eye(2) - h2 - np.linalg.inv(G)
    sb = U / 2 + U ** 2 / 4 / (z - (U / 2 + 3 * t))
    sa = U / 2 + U ** 2 / 4 / (z - (U / 2 - 3 * t))
    print(f"   |Sigma - (s_b P_b + s_a P_a)| = {np.abs(Sig - sb * Pb - sa * Pa).max():.1e}")
    print("2. Approximations versus representability tests")
    for (e1, e2, t, U) in [(0, 0, 1, 1), (0, 0, 1, 4), (0, 1, 1, 2), (-0.5, 1.5, 1, 4), (0, 3, 0.5, 2)]:
        h2 = np.array([[e1, -t], [-t, e2]])
        print(f"  e1={e1} e2={e2} t={t} U={U}")
        poles, weights, _ = exact_poles(h2, U)
        report("exact", poles, weights, h2, U)
        eps, phi, nsite, hHF = rhf(h2, U)
        for name, fn in (("HF", None), ("2B", sigma_2b), ("GW", sigma_gw), ("T-matrix", sigma_tmatrix)):
            if fn is None:
                e, W = upfold(hHF, np.zeros(0), np.zeros((0, 2)))
                report(name, e, W, h2, U)
            else:
                ws, vs = fn(eps, phi, U)
                e, W = upfold(hHF, ws, vs)
                report(name, e, W, h2, U, vs)


if __name__ == "__main__":
    main()
