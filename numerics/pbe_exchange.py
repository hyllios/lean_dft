"""Radial quadrature benchmark for spin-unpolarized PBE exchange (atomic units).

The density ρ(r) = 105/(32π) max(1-r²,0)² has unit mass and is C¹ at
the vacuum boundary. Integrate every dilation on the same physical grid.
"""

from math import fsum, isclose, pi, sqrt

KAPPA = 0.804
MU = 0.2195149727645171
DIRAC = 0.75 * (3 / pi) ** (1 / 3)


def exchange_density(density, gradient_norm):
    if density == 0:
        return 0.0
    kf = (3 * pi**2 * density) ** (1 / 3)
    s = gradient_norm / (2 * kf * density)
    correction = MU * s**2
    enhancement = 1 + KAPPA * (correction / (KAPPA + correction))
    return -DIRAC * density**(4 / 3) * enhancement


def radial_energy(scale, panels):
    step = 2 / panels  # covers the support for every scale used below
    normalization = 105 / (32 * pi)

    def shell(r):
        radius = scale * r
        cutoff = max(0.0, 1 - radius**2)
        density = scale**3 * normalization * cutoff**2
        gradient = 4 * scale**4 * normalization * radius * cutoff
        return 4 * pi * r**2 * exchange_density(density, gradient)

    return step * fsum(shell((i + 0.5) * step) for i in range(panels))


if __name__ == "__main__":
    scales = (0.5, 1.0, sqrt(2), 3.0)
    reference = radial_energy(1, 8192)
    assert isclose(exchange_density(1.0, 0.0), -DIRAC)
    assert exchange_density(0.0, 0.0) == 0.0
    for scale in scales:
        coarse, fine = (radial_energy(scale, n) for n in (2048, 8192))
        assert isclose(coarse, fine, rel_tol=1e-8)
        assert isclose(fine / scale, reference, rel_tol=1e-10)
        print(f"λ={scale:.6g}  Eₓ={fine:.10f}  Eₓ/λ={fine / scale:.10f}")
