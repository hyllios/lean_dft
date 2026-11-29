"""Uniqueness beyond the gap: pole separation and the trace-N criterion on the non-convex 4-site Hubbard
ring (exploration, not a CI check).

Context: docs/proposals/green-representability-2026-11.md, §5e (U.1-U.4), and QM/Green/Uniqueness.lean.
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

Usage: python3 scripts/green_uniqueness.py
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


if __name__ == "__main__":
    main()
