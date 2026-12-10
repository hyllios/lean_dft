"""Cross-check the signed fixed-density self-energy insertion in F1 units."""

from math import pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss


def nodes(order):
    x, w = leggauss(order)
    return (x + 1) / 2, w / 2


def fock(energy, a, x, w):
    """Negative Yukawa ball integral after exact angular integration."""
    r = np.sqrt(energy)[..., None]
    # The quadrature only evaluates positive radii.
    log_ratio = np.log1p(4 * r * x / (a*a + (r-x)**2))
    return -pi * np.sum(w * x * log_ratio, axis=-1) / r[..., 0]


def direct(q, a, order):
    """Differentiate the static bubble denominator on transverse annuli."""
    x, w = nodes(order)
    total = 0.0
    for lo, hi in [(0, 1-q/2), (1-q/2, 1+q/2)]:
        for zi, wi in zip(x, w):
            z = lo + (hi-lo)*zi
            lower = max(0, 1-(z+q/2)**2)
            upper = 1-(z-q/2)**2
            y = lower + (upper-lower)*x
            minus, plus = y + (z-q/2)**2, y + (z+q/2)**2
            delta = 2*q*z
            # 2π includes the azimuth, the squared-radius Jacobian and both axial signs.
            total -= (2*pi*(hi-lo)*wi*(upper-lower) / delta**2
                      * np.dot(w, fock(plus, a, x, w) - fock(minus, a, x, w)))
    return total


def shells(q, a, order):
    """Independently integrate the surface formula for dΣ/dE."""
    x, w = nodes(order)
    total = 0.0
    for t, wt in zip(x, w):
        radius = sqrt(1-t*(1-t)*q*q)
        z = (t-0.5)*q + radius*(2*x-1)
        energy = 1 + 2*q*z[:, None]*(x[None, :] + t-1)
        e = energy[..., None]
        denom = (1+a*a+e)**2 - 4*e*x**2
        slope = 4*pi*np.sum(w*x**2/denom, axis=-1)
        total -= 2*pi*radius*wt * (w @ slope @ w)
    return total


if __name__ == "__main__":
    for q, a in [(0.01, 1.0), (0.5, 1.0), (1.5, 0.4), (1.95, 0.4)]:
        for order in [16, 32, 64]:
            first, second = direct(q, a, order), shells(q, a, order)
            print(f"q={q:g}, a={a:g}, n={order}: ball {first:.9f}, "
                  f"shell {second:.9f}, relative difference {abs(first/second-1):.2e}")
        if not (first < 0 and np.isclose(first, second, rtol=1e-8, atol=1e-10)):
            raise AssertionError((q, a, first, second))
