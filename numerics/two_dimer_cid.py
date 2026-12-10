"""Check the H4 Hubbard Fock block and the full reference-plus-doubles space."""

from itertools import combinations, product
from math import hypot

import numpy as np


# Within each fragment order orbitals as bonding up, bonding down,
# antibonding up, antibonding down. Each determinant is an occupation bit mask.
BASIS = [sum(1 << j for j in c) for c in combinations(range(8), 4)]
INDEX = {mask: i for i, mask in enumerate(BASIS)}
REFERENCE = 0x33
CID = [i for i, mask in enumerate(BASIS) if (mask & ~REFERENCE).bit_count() in (0, 2)]
PAIRED = [INDEX[mask] for mask in (REFERENCE, 0x3C, 0xC3, 0xCC)]


def apply_string(mask, operators):
    """Apply operators in action order, including the fermionic permutation sign."""
    sign = 1
    for orbital, create in operators:
        bit = 1 << orbital
        if bool(mask & bit) == create:
            return None
        sign *= (-1) ** ((mask & (bit - 1)).bit_count())
        mask ^= bit
    return mask, sign


def hamiltonian(t, interaction):
    matrix = np.zeros((len(BASIS), len(BASIS)))
    for column, mask in enumerate(BASIS):
        for start in (0, 4):
            for j, energy in enumerate((-t, -t, t, t)):
                if mask & (1 << (start+j)):
                    matrix[column, column] += energy
            # Summing the two site projectors cancels terms with odd parity
            # and leaves U/2 for each even-parity four-orbital integral.
            for p, q, r, s in product((0, 2), repeat=4):
                if (p+q+r+s) % 4:
                    continue
                result = apply_string(mask, ((start+s, False), (start+r+1, False),
                                             (start+q+1, True), (start+p, True)))
                if result is not None:
                    target, sign = result
                    matrix[INDEX[target], column] += sign * interaction/2
    return matrix


def check(t, interaction):
    matrix = hamiltonian(t, interaction)
    a, b, c = -2*t+interaction/2, 2*t+interaction/2, interaction/2
    block = [[2*a, c, c, 0], [c, a+b, 0, c], [c, 0, a+b, c], [0, c, c, 2*b]]
    np.testing.assert_array_equal(matrix, matrix.T)
    np.testing.assert_allclose(matrix[np.ix_(PAIRED, PAIRED)], block)
    outside = sorted(set(range(len(BASIS))) - set(PAIRED))
    np.testing.assert_array_equal(matrix[np.ix_(outside, PAIRED)], 0)
    full = np.linalg.eigvalsh(matrix)[0]
    cid = np.linalg.eigvalsh(matrix[np.ix_(CID, CID)])[0]
    np.testing.assert_allclose(full, interaction-hypot(interaction, 4*t), atol=1e-12)
    if t == 0:
        np.testing.assert_allclose(cid, full, atol=1e-12)
    elif cid <= full + 1e-12:
        raise AssertionError((t, interaction, cid, full))
    print(f"t={t:g}, U={interaction:g}, full CI={full:.9f}, CID={cid:.9f}")


if __name__ == "__main__":
    for parameters in ((1, 1), (1, 4), (1, 16), (0, 4)):
        check(*parameters)
