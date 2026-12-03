"""Uniqueness beyond the gap: pole separation and the trace-N criterion on the non-convex 4-site Hubbard
ring (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md (deleted; `git show d152c4d:docs/proposals/green-representability-2026-11.md`), §5e (U.1-U.4), and QM/Green/Uniqueness.lean.
For a pole-separated ensemble, gamma^T is the sum of the residues of G over the hole poles S
(QM.Green.rdm1Ens_eq_sum_res); a competitor with the same G and a pole-separated ensemble has the same h if S is
the only set of poles whose residues have trace N (QM.Green.eq_of_pole_separated_unique). Here: the 4-site
ring (8 modes), U = 2, N = 3 (negative charge gap), with small random perturbations of h that lift the
ground-state degeneracy and keep the gap negative.

Checks: (i) pole separation: the smallest distance between a pole with particle weight and a pole with hole
weight; (ii) the overlap window (poles between the lowest particle pole and the highest hole pole);
(iii) all sets S' obtained from S by changing the poles inside the window arbitrarily and up to k poles outside
it: how many have residue trace N, and how close the others come (min |tr - N|). An exhaustive search over all
subsets (2^#poles) is out of reach.

Findings (2026-11-29, six non-convex samples, gap -0.008 to -0.024):
  * pole separation holds in every sample: no mixed pole, the closest particle and hole poles are 0.008-0.024
    apart, and the overlap window holds just one particle pole below one hole pole;
  * the true hole set has residue trace N to rounding (1e-15), and is the only trace-N set among all sets that
    differ from it inside the window and by up to two poles outside, in 5 of 6 samples; in the sixth one other
    set lies within the 1e-8 tolerance;
  * but the criterion is badly conditioned: 28-33 of the 98 poles carry residues of trace < 1e-3 (down to
    2e-8; the perturbation of the symmetric ring gives the formerly forbidden poles tiny weights), so 17-20
    alternative sets come within 1e-6 of N and the closest within 2e-8-2e-7. U.3(b) is generic, but as a
    practical test it needs more than traces (for example the matrix residues together with the D condition).
  * U.8 (spin-symmetric perturbations, six samples, gap -0.005 to -0.018, doubly degenerate ground level, equal
    weights): every alternative within 1e-6 of trace N (10-17 per sample) passes 0 <= gamma' <= 1, and none passes
    the Sigma_2 condition diag Sigma_2 = U^2 n'(1 - n') (QM.Green.sigma2_onsite_diag), which the true hole set
    satisfies to 1e-15. The matrix-level condition D removes the near-coincidences that the traces cannot. (The
    Lean statement is for single eigenstates; the ensemble version follows from the same moments.)

Usage: python3 numerics/green/green_uniqueness.py   (~5 min)
"""
import importlib.util
import itertools
import pathlib

import numpy as np

_spec = importlib.util.spec_from_file_location(
    "gap", pathlib.Path(__file__).with_name("green_fixed_w_gap.py"))
gap = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gap)


def merged_poles(G, h, tol=1e-9):
    """Distinct poles with total residue trace, and whether each carries particle / hole weight."""
    (pp, Wp), (ph, Wh), deg = G.poles(h)
    rows = [(p, np.trace(W).real, "p") for p, W in zip(pp, Wp)] + \
           [(p, np.trace(W).real, "h") for p, W in zip(ph, Wh)]
    rows = [r for r in rows if r[1] > 1e-12]
    rows.sort()
    out = []
    for p, t, k in rows:
        if out and abs(out[-1][0] - p) < tol:
            out[-1][1] += t
            out[-1][2].add(k)
        else:
            out.append([p, t, {k}])
    return out, deg


def analyse(S, h, N, kmax=2):
    G = gap.Green(S, N)
    poles, deg = merged_poles(G, h)
    pos = np.array([p for p, _, _ in poles])
    tr = np.array([t for _, t, _ in poles])
    kinds = [k for _, _, k in poles]
    mixed = sum(1 for k in kinds if len(k) == 2)
    part = [i for i, k in enumerate(kinds) if "p" in k]
    hole = [i for i, k in enumerate(kinds) if "h" in k]
    sep = min(abs(pos[i] - pos[j]) for i in part for j in hole if i != j)
    lo, hi = pos[part].min(), pos[hole].max()
    window = [i for i in range(len(pos)) if lo - 1e-12 <= pos[i] <= hi + 1e-12]
    outside = [i for i in range(len(pos)) if i not in window]
    Sset = set(hole)
    count, near, closest = 0, 0, np.inf
    for r in range(kmax + 1):
        for flips in itertools.combinations(outside, r):
            for sub in itertools.chain.from_iterable(itertools.combinations(window, q)
                                                     for q in range(len(window) + 1)):
                T = (Sset - set(window)) | set(sub)
                T ^= set(flips)
                d = abs(tr[list(T)].sum() - N)
                if d < 1e-6:
                    near += 1
                if d < 1e-8:
                    count += 1
                elif d < closest:
                    closest = d
    return dict(deg=deg, npoles=len(pos), mixed=mixed, sep=sep, window=len(window),
                trueN=abs(tr[hole].sum() - N), alternatives=count - 1, near=near - 1, closest=closest,
                small=int((tr < 1e-3).sum()), mintr=tr.min())


def merged_matrix_poles(G, h, tol=1e-9):
    """Distinct poles with their matrix residues and kinds."""
    (pp, Wp), (ph, Wh), deg = G.poles(h)
    pts = []
    for p, W, k in [(p, W, "p") for p, W in zip(pp, Wp)] + [(p, W, "h") for p, W in zip(ph, Wh)]:
        if np.trace(W).real < 1e-13:
            continue
        for q in pts:
            if abs(q[0] - p) < tol:
                q[1] = q[1] + W
                q[2].add(k)
                break
        else:
            pts.append([p, W.copy(), {k}])
    pts.sort(key=lambda q: q[0])
    return pts, deg


def sigma2_filter(S, h, N, U, kmax=2):
    """U.8: alternatives to the hole set with trace within 1e-6 of N, filtered by 0 <= gamma' <= 1 and by
    diag Sigma_2 = U^2 n'_{partner}(1 - n'_{partner}) (QM.Green.sigma2_onsite_diag; modes 2*site + spin)."""
    pts, deg = merged_matrix_poles(gap.Green(S, N), h)
    tr = np.array([np.trace(W).real for _, W, _ in pts])
    hole = [i for i, q in enumerate(pts) if "h" in q[2]]
    part = [i for i, q in enumerate(pts) if "p" in q[2]]
    M1 = sum(p * W for p, W, _ in pts)
    S2 = sum(p * p * W for p, W, _ in pts) - M1 @ M1
    partner = lambda i: i ^ 1

    def d_defect(gT):
        n = np.real(np.diag(gT.T))
        return max(abs(S2[i, i].real - U ** 2 * n[partner(i)] * (1 - n[partner(i)])) for i in range(len(n)))

    gam_true = sum(pts[i][1] for i in hole)
    lo, hi = min(pts[i][0] for i in part), max(pts[i][0] for i in hole)
    window = [i for i, q in enumerate(pts) if lo - 1e-12 <= q[0] <= hi + 1e-12]
    outside = [i for i in range(len(pts)) if i not in window]
    alts = psd = dpass = 0
    for r in range(kmax + 1):
        for flips in itertools.combinations(outside, r):
            for q in range(len(window) + 1):
                for sub in itertools.combinations(window, q):
                    T = (set(hole) - set(window)) | set(sub)
                    T ^= set(flips)
                    if T == set(hole) or abs(tr[list(T)].sum() - N) > 1e-6:
                        continue
                    alts += 1
                    g2 = sum(pts[i][1] for i in T)
                    ev = np.linalg.eigvalsh((g2 + g2.conj().T) / 2)
                    if ev.min() < -1e-10 or ev.max() > 1 + 1e-10:
                        continue
                    psd += 1
                    if d_defect(g2) < 1e-10:
                        dpass += 1
    return dict(deg=deg, D_true=d_defect(gam_true), alts=alts, psd=psd, dpass=dpass)


def spin_symmetric(rng, s):
    X = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    return np.kron(s * (X + X.conj().T) / 2, np.eye(2))


def main():
    rng = np.random.default_rng(8)
    S, h0 = gap.hubbard_ring(4, 2.0)
    N = 3
    print(f"4-site ring, U = 2, N = {N}: gap {S.gap(h0, N):.4f}")
    found = 0
    while found < 6:
        h = h0 + 0.004 * gap.rand_h(8, rng)
        if S.gap(h, N) >= 0:
            continue
        r = analyse(S, h, N)
        if r["deg"] != 1:
            continue
        found += 1
        print(f"  gap {S.gap(h, N):+.4f}: poles {r['npoles']}, mixed {r['mixed']}, particle-hole distance "
              f"{r['sep']:.1e}, window {r['window']}, |tr S - N| {r['trueN']:.1e}, other trace-N sets "
              f"{r['alternatives']} (within 1e-6: {r['near']}), closest other |tr - N| {r['closest']:.1e}, "
              f"residue traces < 1e-3: {r['small']} (min {r['mintr']:.0e})")
    print("U.8: spin-symmetric perturbations; alternatives within 1e-6 of trace N filtered by 0 <= g <= 1 and D")
    rng = np.random.default_rng(3)
    found = 0
    while found < 6:
        h = h0 + spin_symmetric(rng, 0.01)
        if S.gap(h, N) >= 0:
            continue
        found += 1
        r = sigma2_filter(S, h, N, 2.0)
        print(f"  gap {S.gap(h, N):+.4f} (ground degeneracy {r['deg']}): D defect of the true set "
              f"{r['D_true']:.0e}; alternatives {r['alts']}, pass 0<=g<=1 {r['psd']}, pass D {r['dpass']}")


if __name__ == "__main__":
    main()
