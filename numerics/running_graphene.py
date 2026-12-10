"""Check the large-distance energy for two neutral sheets with running velocity.

Return -4*pi^2*D^3*log(D/D0)*energy/hbar, using u=D*q and
xi=q*v(q)*tan(theta). Evaluate the full screened logarithm.
"""

from math import cos, exp, fsum, log, log1p, pi


def scaled_energy(log_distance, velocity, coupling, panels, cutoff):
    """The velocity callback takes log(1/(q*D0))."""
    du = cutoff / panels
    dtheta = (pi / 2) / panels
    cosines = [cos((j + 0.5) * dtheta) for j in range(panels)]
    rows = []
    for i in range(panels):
        u = (i + 0.5) * du
        v = velocity(log_distance - log(u))
        propagation = exp(-2 * u)
        terms = []
        for c in cosines:
            reflection = coupling * c / (v + coupling * c)
            terms.append(-log1p(-reflection**2 * propagation) / c**2)
        rows.append(u**2 * v * dtheta * fsum(terms))
    return log_distance * du * fsum(rows)


if __name__ == "__main__":
    # Each velocity has slope k in the infrared and a positive lower bound.
    models = [
        ("sharp cutoff", 1.0, 0.5, lambda x: 1.0 + 0.5 * max(x, 0.0)),
        ("smooth cutoff", 0.5, 1.5,
         lambda x: 2.0 + 1.5 * (max(x, 0.0) + log1p(exp(-abs(x))))),
    ]
    distances = (2, 16, 128, 1024)
    print("log(D/D0)", *distances)
    for name, g, k, velocity in models:
        print(f"{name}, g={g:g}, k={k:g}, predicted limit {pi*g**2/(8*k):.8f}")
        for panels, cutoff in [(240, 16), (480, 20)]:
            values = [scaled_energy(d, velocity, g, panels, cutoff) for d in distances]
            print(f"{panels} panels per axis:", *(f"{value:.8f}" for value in values))
