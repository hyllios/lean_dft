"""Enclose the H2+ two-centre trial energy at R = 2 using rational arithmetic."""

from fractions import Fraction as F
from math import factorial


def trial_energy_bounds():
    # The alternating series for exp(-2) has decreasing terms from k = 2.
    partial = sum(F((-2)**k, factorial(k)) for k in range(18))
    lo, hi = partial, partial + F(2**18, factorial(18))
    assert 0 < lo < hi < F(5, 9)

    # The binding gain below -1/2 is t*(5-9*t)/(6+26*t), t = exp(-2).
    # All factors are positive. Bound each factor in its own direction.
    gain_lo = lo * (5 - 9*hi) / (6 + 26*hi)
    gain_hi = hi * (5 - 9*lo) / (6 + 26*lo)
    return -F(1, 2) - gain_hi, -F(1, 2) - gain_lo


if __name__ == "__main__":
    lower, upper = trial_energy_bounds()
    assert F(-553772, 10**6) < lower <= upper < F(-553771, 10**6)
    print("-0.553772 < E_trial < -0.553771 hartree (includes proton repulsion)")
