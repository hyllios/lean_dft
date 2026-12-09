"""Reproduce the open-chain N4 witnesses with NumPy and SciPy.

Run python3 numerics/trimer_n4.py. Only the search uses floating point. The
subsequent integer and Fraction checks correspond to HubbardTrimerCertificate.lean.
"""

from fractions import Fraction
from itertools import product
from math import isqrt

import numpy as np
from scipy.optimize import root


SITES = range(3)
BASIS = list(product(SITES, repeat=2))
DENSITY = (Fraction(1), Fraction(2, 3), Fraction(1, 3))
SCALE = 10**6


def neighbors(c):
    return [d for d in BASIS if abs(c[0] - d[0]) + abs(c[1] - d[1]) == 1]


def search():
    occupation = np.array([[int(a == i) + int(b == i) for i in SITES] for a, b in BASIS])
    hopping = np.array([[-int(d in neighbors(c)) for d in BASIS] for c in BASIS])
    internal = hopping + np.diag([4 * (a == b) for a, b in BASIS])
    target = np.array(DENSITY, dtype=float)

    def probabilities(v):
        _, eigenvectors = np.linalg.eigh(internal + np.diag(occupation @ np.r_[v, 0]))
        return eigenvectors[:, 0] ** 2

    def residual(v):
        return (probabilities(v) @ occupation - target)[:2]

    fit = root(residual, [-2.0, -1.0], tol=1e-12)
    if np.linalg.norm(residual(fit.x), ord=np.inf) > 1e-10:
        raise ValueError(f"Density inversion failed: {fit.message}")
    return probabilities(fit.x), [Fraction(round(v * SCALE), SCALE) for v in fit.x] + [0]


def certificate():
    probabilities, potential = search()
    denominator = 6 * SCALE
    counts = dict(zip(BASIS, map(int, np.rint(probabilities * denominator)), strict=True))
    for i in SITES:
        for j in range(i):
            counts[i, j] = counts[j, i]
        counts[i, i] = int(denominator * DENSITY[i] / 2) - sum(
            counts[i, j] for j in SITES if j != i
        )
    prob = {c: Fraction(n, denominator) for c, n in counts.items()}
    assert sum(prob.values()) == 1
    for i in SITES:
        assert sum((int(a == i) + int(b == i)) * p for (a, b), p in prob.items()) == DENSITY[i]
    weight = {c: Fraction(isqrt(n * SCALE**2 // denominator), SCALE) for c, n in counts.items()}
    assert all(0 < w and w**2 <= prob[c] for c, w in weight.items())

    upper = 4 * sum(prob[i, i] for i in SITES) - sum(
        weight[c] * weight[d] for c in BASIS for d in neighbors(c)
    )
    row_bounds = [
        4 * (a == b) + potential[a] + potential[b]
        - sum(weight[d] for d in neighbors((a, b))) / weight[a, b]
        for a, b in BASIS
    ]
    lower = min(row_bounds) - sum(v * n for v, n in zip(potential, DENSITY, strict=True))
    left, right = Fraction("-1.677440"), Fraction("-1.677418")
    assert left <= lower <= upper <= right and right - left <= Fraction(1, 10000)
    print("Probability numerators over", denominator, list(counts.values()))
    print("Amplitude numerators over", SCALE, [int(w * SCALE) for w in weight.values()])
    print("Potential in hopping units:", potential)
    print("Exact interval:", left, right, "width", right - left)


if __name__ == "__main__":
    certificate()
