"""Exact N5 certificate for poles (-1, 0, 1) at beta = pi.

Only the middle residue is needed to reject the equal-weight fit. Its inverse
sampling row is purely imaginary on this grid, so rational arithmetic suffices.
Run with python3 numerics/green/noisy_matsubara.py.
"""

from fractions import Fraction as F
from math import prod


def main():
    poles = (-1, 0, 1)
    frequencies = (1, 3, 5)
    # Interpolate Q(z)G(z) at zero, then divide by Q'(0) = -1,
    # where Q(z) = (z+1)z(z-1). The inverse row entries are i*c.
    coefficients = [
        w * (1 + w*w) * prod(F(-v, w-v) for v in frequencies if v != w)
        for w in frequencies
    ]
    # Check the row against every column of the complex sampling matrix.
    for p in poles:
        real = sum(c * F(w, p*p + w*w) for c, w in zip(coefficients, frequencies))
        imag = sum(c * F(-p, p*p + w*w) for c, w in zip(coefficients, frequencies))
        assert (real, imag) == (int(p == 0), 0)

    # Reference residues (1/2, 0, 1/2) give purely imaginary samples.
    reference = [F(-w, 1 + w*w) for w in frequencies]
    tolerance = F(1, 1000)
    noise = [tolerance, -tolerance / 2, tolerance / 4]
    assert max(map(abs, noise)) <= tolerance
    observed = [s + e for s, e in zip(reference, noise)]
    center = -sum(c * y for c, y in zip(coefficients, observed))
    row_norm = sum(map(abs, coefficients))
    radius = tolerance * row_norm
    lower, upper = center - radius, center + radius
    assert lower <= 0 <= upper < F(1, 3)
    print(f"Inverse row 1-norm = {row_norm}")
    print(f"Middle residue real part in [{lower}, {upper}]")
    print("Equal-weight fit rejected (middle residue 1/3).")


if __name__ == "__main__":
    main()
