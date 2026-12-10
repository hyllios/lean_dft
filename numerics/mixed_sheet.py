"""Check the mixed metal–graphene logarithmic energy coefficient in Stern units.

Return -4π²D³E/ℏ by integrating the full screened determinant. The variables
are u=Dq and t=log(ξ/q). The frequency interval follows the metallic crossover
ξ≈√q while also resolving the graphene crossover ξ≈vq.
"""

from math import exp, fsum, hypot, log, log1p

from stern_fermi_disk import stern_response


def scaled_energy(distance, g, v, panels, cutoff):
    du = cutoff / panels
    rows = []
    for i in range(panels):
        u = (i + 0.5) * du
        q = u / distance
        lower = min(0.0, log(v)) - cutoff
        upper = max(log(v), -0.5 * log(q)) + cutoff
        dt = (upper - lower) / panels
        propagation = exp(-2 * u)
        terms = []
        for j in range(panels):
            velocity = exp(lower + (j + 0.5) * dt)
            bare = 2 * stern_response(q, q * velocity)
            metal = bare / (q + bare)
            graphene = g / (g + hypot(v, velocity))
            terms.append(-velocity * log1p(-metal * graphene * propagation))
        rows.append(u * u * dt * fsum(terms))
    return du * fsum(rows)


if __name__ == "__main__":
    distances = (1e4, 1e8, 1e12, 1e16)
    for g, v in ((1.0, 1.0), (0.5, 2.0)):
        print(f"g={g:g}, v={v:g}; target log-slope {g / 8:.8f}")
        for panels, cutoff in ((240, 16), (480, 20)):
            values = [scaled_energy(d, g, v, panels, cutoff) for d in distances]
            slopes = [(b - a) / log(y / x) for a, b, x, y in
                      zip(values, values[1:], distances, distances[1:])]
            print(f"{panels} panels per axis, cutoff {cutoff}:",
                  " ".join(f"{s:.8f}" for s in slopes))
