"""Compare the F1 static vertex in cylindrical and shell coordinates.

Use k_F=1, epsilon(k)=|k|^2, Yukawa weight 1/(a^2+|k-p|^2),
and ordinary Lebesgue measure. Spin and Fourier prefactors are omitted.
"""

from math import fsum, log1p, pi, sqrt


def midpoints(lo, hi, n):
    step = (hi - lo) / n
    return (lo + (i + 0.5) * step for i in range(n))


def cylindrical(q, a, n):
    # For z>0 the occupation difference is one on a transverse annulus.
    # Split the axial integration where the inner radius first becomes zero.
    nodes = []
    for lo, hi in [(0, 1-q/2), (1-q/2, 1+q/2)]:
        for z in midpoints(lo, hi, n):
            lower = max(0, 1-(z+q/2)**2)
            upper = 1-(z-q/2)**2
            weight = (hi-lo) * (upper-lower) / (n*n * 4*q*z)
            nodes.extend((z, sqrt(y), weight) for y in midpoints(lower, upper, n))

    def pair(z, r, w, t, s, h):
        # Integrate the relative azimuth exactly; sum both axial signs.
        total = 0.0
        for dz in [z-t, z+t]:
            base = a*a + dz*dz
            total += 1/sqrt((base+(r-s)**2) * (base+(r+s)**2))
        return 2*w*h*total

    return (2*pi)**2 * fsum(pair(*left, *right) for left in nodes for right in nodes)


def shells(q, a, n):
    nodes = [(t, sqrt(1-t*(1-t)*q*q)) for t in midpoints(0, 1, n)]
    rows = []
    for t, radius in nodes:
        for s, other in nodes:
            h = q*abs(t-s)
            lo, hi = abs(radius-other), radius+other
            if h == 0:
                rows.append(pi*pi*log1p((hi*hi-lo*lo)/(a*a+lo*lo)))
            else:
                values = (log1p(4*r*h/(a*a+(r-h)**2)) for r in midpoints(lo, hi, n))
                rows.append(pi*pi*(hi-lo)/(2*h*n)*fsum(values))
    return fsum(rows)/(n*n)


if __name__ == "__main__":
    for q, a in [(0.5, 1), (1.5, 0.4)]:
        for n in [12, 24]:
            direct, reduced = cylindrical(q, a, n), shells(q, a, n)
            print(f"q={q:g}, a={a:g}, n={n}: cylindrical {direct:.7f}, "
                  f"shell {reduced:.7f}, relative difference {abs(direct/reduced-1):.3%}")
