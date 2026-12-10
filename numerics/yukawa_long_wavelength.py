"""Check the normalized F1 quadratic coefficient against finite-q shell integrals."""

from math import log1p, pi

import numpy as np

from yukawa_self_energy import nodes, shells


def kernel(q, a, order):
    """Use Gauss quadrature on the vertex, insertion, and free occupation mass."""
    t, w = nodes(order)
    radii = np.sqrt(1 - t*(1-t)*q*q)
    lower = np.abs(radii[:, None] - radii)
    upper = radii[:, None] + radii
    displacement = q*np.abs(t[:, None] - t)
    # Integrate the original radial logarithm. Its diagonal has a closed form.
    vertex = np.zeros_like(displacement)
    diagonal = displacement == 0
    vertex[diagonal] = np.log1p((upper[diagonal]**2-lower[diagonal]**2)
                                / (a*a+lower[diagonal]**2))
    h = displacement[~diagonal]
    width = (upper-lower)[~diagonal]
    for v, weight in zip(t, w):
        r = lower[~diagonal] + v*width
        vertex[~diagonal] += weight*width*np.log1p(4*r*h/(a*a+(r-h)**2))/(2*h)
    mass = 2*pi*(w @ radii)
    return -2*pi*(pi*pi*(w @ vertex @ w) + shells(q, a, order))/mass**2


def expansion(q, a):
    x = a*a
    log_ratio = log1p(4/x)
    mu = 2/27*(2-3*x/4*log_ratio-(40-6*x-3*x*x)/(3*(4+x)**2))
    return -pi*(1-x*log_ratio/4) - 9*pi/8*mu*q*q


if __name__ == "__main__":
    for a in (0.4, 1, 2):
        residuals = []
        for q in (0.08, 0.04, 0.02):
            error = kernel(q, a, 48) - expansion(q, a)
            residuals.append(error/q**4)
        print(f"a={a:g}, residual / q^4 at q=0.08, 0.04, 0.02: "
              + ", ".join(f"{r:.8g}" for r in residuals))
        if not np.allclose(residuals, residuals[-1], rtol=0.03, atol=1e-8):
            raise AssertionError((a, residuals))
