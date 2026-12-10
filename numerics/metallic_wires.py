"""Check the coupled metallic-wire energy in units of hbar*A/(2*pi).

With L=log(D/b) and u=qD, report -2*pi*D^2*L^(3/2)*e/(hbar*A).
The predicted limit is 1/8. Both Bessel factors use the defining integral.
"""

from math import ceil, exp, fsum, log, sqrt


def k0(log_x, step):
    """Integrate exp(-x*cosh(t)) on the positive half-line."""
    # The omitted tail starts where x*exp(t)/2 >= 40.
    upper = max(0.0, log(80.0) - log_x)
    panels = max(1, ceil(upper / step))
    dt = upper / panels

    def integrand(i):
        t = (i + 0.5) * dt
        return exp(-0.5 * (exp(log_x + t) + exp(log_x - t)))

    return dt * fsum(integrand(i) for i in range(panels))


def coefficients(log_distances, lower, upper, panels, step):
    """Midpoint quadrature in log(u), retaining both coupled frequencies."""
    ds = (upper - lower) / panels
    terms = [[] for _ in log_distances]
    moments = []
    for i in range(panels):
        s = lower + (i + 0.5) * ds
        inter = k0(s, step)
        weight = exp(2 * s) * inter**2
        moments.append(weight)
        for row, distance in zip(terms, log_distances):
            intra = k0(s - distance, step)
            ratio = inter / intra
            plus, minus = sqrt(1 + ratio), sqrt(1 - ratio)
            # (2 - plus - minus)/ratio^2, rationalized for small ratio.
            loss = 2 / ((1 + plus * minus) * (2 + plus + minus))
            row.append(weight * (distance / intra)**1.5 * loss)
    return ds * fsum(moments), [ds * fsum(row) for row in terms]


if __name__ == "__main__":
    distances = (4, 16, 64, 256)
    print("log(D/b)                 ", *[f"{d:10}" for d in distances])
    for lower, upper, panels, step in [(-14, log(18), 240, 0.2), (-18, log(26), 480, 0.1)]:
        moment, values = coefficients(distances, lower, upper, panels, step)
        print(f"{panels} panels, moment={moment:.8f}", *[f"{x:10.7f}" for x in values])
