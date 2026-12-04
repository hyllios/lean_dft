"""C7/R6: finite positivity certificates for the even bosonic quartic model.

Run `python3 numerics/green/quartic_moments.py` for the benchmarks. All bounds
and witnesses use fractions. Only the independent real-contour integrals use
floating point (SciPy).
"""

from fractions import Fraction
from math import exp


def moment_coefficients(a: Fraction, g: Fraction, depth: int):
    """Yield (b, c) with E[x^(2k)] = b + c E[x²], for k = 0, ..., depth."""
    if a <= 0 or g <= 0 or depth < 2:
        raise ValueError("the certificate requires a, g > 0 and depth >= 2")
    previous = (Fraction(1), Fraction(0))
    current = (Fraction(0), Fraction(1))
    yield previous
    yield current
    for k in range(depth - 1):
        following = tuple(
            ((2 * k + 1) * old - a * new) / g
            for old, new in zip(previous, current)
        )
        yield following
        previous, current = current, following


def positivity_interval(a: Fraction, g: Fraction, depth: int):
    """Exact feasible interval for all diagonal Hankel tests through x^(2 depth)."""
    lower = Fraction(0)
    upper = None
    for offset, slope in moment_coefficients(a, g, depth):
        if slope > 0:
            lower = max(lower, -offset / slope)
        elif slope < 0:
            bound = -offset / slope
            upper = bound if upper is None else min(upper, bound)
    assert upper is not None and lower <= upper
    return lower, upper


def first_negative_moment(a: Fraction, g: Fraction, candidate: Fraction, depth: int):
    """Return (power of x, exact negative moment), or None if tests are inconclusive."""
    for k, (offset, slope) in enumerate(moment_coefficients(a, g, depth)):
        moment = offset + slope * candidate
        if moment < 0:
            return 2 * k, moment
    return None


def hankel_pairing(even_moments, p, q):
    """Evaluate E[p q] using even moments and vanishing odd moments."""
    return sum(
        pi * qj * even_moments[(i + j) // 2]
        for i, pi in enumerate(p) for j, qj in enumerate(q)
        if pi and qj and (i + j) % 2 == 0
    )


def square_witness(even_moments):
    """Find a polynomial p of least degree with E[p²] < 0 for an even branch.

    The input lists E[x^(2k)] through k = d. Orthogonalize 1, x, ..., x^d
    with the rational Hankel form, retaining null vectors for singular blocks.
    Return coefficients in ascending order and the exact value of E[p²].
    """
    basis = []
    for k in range(len(even_moments)):
        p = [Fraction(0)] * k + [Fraction(1)]
        for q, norm in basis:
            cross = hankel_pairing(even_moments, p, q)
            if not cross:
                continue
            if norm == 0:
                # Subtract t*q so E[(p-t*q)²] = E[p²] - 2*t*cross = -1.
                factor = (hankel_pairing(even_moments, p, p) + 1) / (2 * cross)
            else:
                factor = cross / norm
            for j, coefficient in enumerate(q):
                p[j] -= factor * coefficient
            if norm == 0:
                return p, hankel_pairing(even_moments, p, p)
        norm = hankel_pairing(even_moments, p, p)
        if norm < 0:
            return p, norm
        basis.append((p, norm))
    return None


def real_contour_second_moment(a: Fraction, g: Fraction) -> float:
    """Independent quadrature of the normalized second moment on the real line."""
    from scipy.integrate import quad

    mass, coupling = float(a), float(g)

    def weight(x):
        return exp(-mass * x**2 / 2 - coupling * x**4 / 4)

    def integrate(f):
        return quad(f, 0, float("inf"), epsabs=1e-13, epsrel=1e-13)[0]

    return integrate(lambda x: x**2 * weight(x)) / integrate(weight)


def main():
    for a, g in [(1, 1), (2, Fraction(1, 2)), (1, 4)]:
        integral = real_contour_second_moment(a, g)
        print(f"a={a}, g={g}, real-contour <x²> = {integral:.12f}")
        previous = None
        for depth in (4, 16, 64, 256):
            low, high = positivity_interval(a, g, depth)
            if previous is not None:
                assert previous[0] <= low <= high <= previous[1]
            # Compare at quadrature precision. The interval itself is exact.
            assert float(low) - 1e-12 <= integral <= float(high) + 1e-12
            print(f"  k <= {depth:3}: width = {float(high - low):.4g}")
            previous = low, high

    for candidate in (Fraction(467, 1000), Fraction(469, 1000)):
        witness = first_negative_moment(1, 1, candidate, 256)
        assert witness is not None
        power, value = witness
        print(f"a=g=1, <x²>={candidate}: first negative moment <x^{power}> = {value}")
        moments = [b + c * candidate for b, c in moment_coefficients(1, 1, 16)]
        certificate = square_witness(moments)
        assert certificate is not None
        polynomial, _ = certificate
        # Both benchmark witnesses can be rounded to small integers.
        polynomial = [round(coefficient) for coefficient in polynomial]
        negative = hankel_pairing(moments, polynomial, polynomial)
        assert negative < 0
        print(f"  Hankel witness (ascending coefficients) {polynomial}: <p²> = {negative}")


if __name__ == "__main__":
    main()
