"""Check the normalized imaginary-frequency Lindhard integral against Stern's formula.

Unit Fermi radius and particle mass. For momentum transfer (q, 0), integrate
the occupied-to-empty transitions directly. Reflection k -> -k-(q,0) pairs
each such transition with its reverse. After dividing by the single-spin
density of states, the positive integrand is Δ/[π(Δ²+ξ²)], Δ=q*kx+q²/2.
Spin degeneracy cancels in the normalization.
"""

from math import acos, cos, fsum, hypot, pi, sqrt


def disk_response(q, xi, n):
    """Composite midpoint quadrature in both momentum coordinates."""
    if min(q, xi) <= 0 or n < 1:
        raise ValueError("q, xi and the number of panels must be positive")

    # ky=sin(theta), kx in [-a,a] with a=cos(theta). A final state
    # outside the disk requires kx > a-q. Split where a-q crosses -a.
    corners = [0.0, acos(q / 2), pi / 2] if q < 2 else [0.0, pi / 2]
    pieces = []
    for left, right in zip(corners, corners[1:]):
        step = (right - left) / n
        rows = []
        for j in range(n):
            a = cos(left + (j + 0.5) * step)
            width = min(q, 2 * a)
            dx = width / n
            row = []
            for i in range(n):
                kx = a - width + (i + 0.5) * dx
                delta = q * (kx + q / 2)
                row.append(delta / (delta * delta + xi * xi))
            rows.append(a * dx * fsum(row))
        pieces.append(step * fsum(rows))
    return (2 / pi) * fsum(pieces)  # symmetry about ky=0


def stern_response(q, xi):
    """Closed form in ellipse coordinates, rationalized for large frequency."""
    z, t = q / 2, xi / q
    h = (hypot(z + 1, t) + hypot(z - 1, t)) / 2
    return 1 / (h * (h + sqrt((h - 1) * (h + 1))))


if __name__ == "__main__":
    print("q       xi      disk (512 panels per axis)    Stern          relative error")
    for q, xi in [(0.01, 0.1), (0.5, 0.25), (2, 0.4), (3, 0.4), (1, 10)]:
        exact = stern_response(q, xi)
        coarse, fine = (disk_response(q, xi, n) for n in (256, 512))
        error = abs(fine / exact - 1)
        assert error < 1e-5 and abs(fine - exact) < abs(coarse - exact)
        print(f"{q:<7g} {xi:<7g} {fine:<28.10f} {exact:<14.10f} {error:.2e}")
