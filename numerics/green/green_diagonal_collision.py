"""C7: exact collision search for four diagonal modes at two-particle filling.

H = sum_i h_i n_i + sum_{i<j} V_ij n_i n_j. Both h and the nonnegative
couplings range over all reals. Compare two fields at the same interaction,
using the equal-weight ensemble of the entire ground space for each field.

Each possible pair of ground spaces and each compatible matching of pole
lists gives a system of linear inequalities. SciPy supplies candidate points
or Farkas certificates. Every decision is checked with rational arithmetic.
Run with: python3 numerics/green/green_diagonal_collision.py
"""
from fractions import Fraction
from itertools import combinations, permutations

import numpy as np
from scipy.optimize import linprog


MODES = range(4)
STATES = tuple(combinations(MODES, 2))
PAIR_INDEX = {pair: k for k, pair in enumerate(STATES)}
# Each row represents a linear form in four fields h_i and six couplings V_ij.
VARIABLES = np.eye(10, dtype=int)
COUPLINGS = VARIABLES[4:]
ENERGIES = np.array([VARIABLES[i] + VARIABLES[j] + COUPLINGS[k]
                     for k, (i, j) in enumerate(STATES)])


def pair_index(i, j):
    return PAIR_INDEX[tuple(sorted((i, j)))]


def pole_shift(state, i):
    # Adding i to an empty mode or removing it from an occupied one gives
    # the same pole formula. The determinant's residue at mode i is one.
    return sum((COUPLINGS[pair_index(i, j)] for j in state if j != i),
               start=np.zeros(10, dtype=int))


SHIFTS = np.array([[pole_shift(state, i) for i in MODES] for state in STATES])


def feasible_point(rows):
    """For inequalities a·x >= b, return a rational point or certify infeasibility."""
    matrix = np.array([a for a, _ in rows])
    bounds = np.array([b for _, b in rows])
    n = matrix.shape[1]
    # Minimize a common nonnegative slack. Free coordinates of x include
    # the couplings, whose nonnegativity is supplied explicitly among rows.
    result = linprog([0] * n + [1], A_ub=np.column_stack((-matrix, -np.ones(len(rows)))),
                     b_ub=-bounds, bounds=[(None, None)] * n + [(0, None)], method='highs')
    if not result.success:
        raise RuntimeError(result.message)

    def rational(value):
        return Fraction(float(value)).limit_denominator(1_000_000)

    if result.fun < 1e-8:
        point = tuple(map(rational, result.x[:n]))
        if all(sum(int(c) * x for c, x in zip(a, point) if c) >= int(b) for a, b in rows):
            return point
    else:
        weights = [rational(-y) for y in result.ineqlin.marginals]
        terms = [(w, a, b) for w, (a, b) in zip(weights, rows) if w]
        # A nonnegative combination of these constraints would say 0 >= a positive number.
        if (all(w > 0 for w, _, _ in terms)
                and sum(w * int(b) for w, _, b in terms) > 0
                and all(sum(w * int(a[k]) for w, a, _ in terms) == 0 for k in range(n))):
            return None
    raise ArithmeticError('Could not verify the LP result with exact rational arithmetic')


def ground_constraints(space, energies):
    """Force exactly this set of determinants to minimize the two-particle energy."""
    for k, energy in enumerate(energies):
        if k == space[0]:
            continue
        diff = energy - energies[space[0]]
        if k in space:
            yield diff, 0
            yield -diff, 0
        else:
            # All forms are homogeneous. One common positive rescaling makes
            # every strict gap >= 1 whenever the finitely many gaps are positive.
            yield diff, 1


def shift_orders(i):
    """Cover all weak pole orders at mode i, including ties on chamber boundaries."""
    others = [j for j in MODES if j != i]
    for j, k, l in permutations(others):
        # If the three incident couplings are a <= b <= c, the six shifts are
        # a, b, c, a+b, a+c, b+c. Only the relative order of c and a+b is free.
        a, b, c = (pair_index(i, t) for t in (j, k, l))
        ab, ac, bc = pair_index(j, k), pair_index(j, l), pair_index(k, l)
        yield a, b, c, ab, ac, bc
        yield a, b, ab, c, ac, bc


def pole_matchings(i, left, right, denominator, delta):
    """Enumerate equalities matching the entire normalized pole distribution at i."""
    seen = set()
    for order in shift_orders(i):
        first = sorted(left, key=order.index)
        second = sorted(right, key=order.index)
        equations = set()
        # Replicate each pole by the opposite ensemble size. Equality of the
        # sorted lists then includes all coincident poles and their weights.
        for t in range(denominator):
            a, b = first[t // len(right)], second[t // len(left)]
            row = denominator * (SHIFTS[a, i] - SHIFTS[b, i]) - delta[i]
            if row.any():
                equations.add(tuple(row))
        key = frozenset(equations)
        if key not in seen:
            seen.add(key)
            # Even if the LP solution orders the poles differently, this
            # particular bijection still suffices for equality of the measures.
            yield [(sign * np.array(eq), 0) for eq in sorted(key) for sign in (-1, 1)]


def find_collision(left, right):
    denominator = len(left) * len(right)
    # Equality of the first moments fixes h' - h = delta / denominator.
    delta = (len(right) * SHIFTS[list(left)].sum(axis=0)
             - len(left) * SHIFTS[list(right)].sum(axis=0))
    if not delta.any():
        return None
    second_energies = [denominator * e + delta[i] + delta[j]
                       for e, (i, j) in zip(ENERGIES, STATES)]
    rows = [(v, 0) for v in COUPLINGS]
    rows.extend(ground_constraints(left, ENERGIES))
    rows.extend(ground_constraints(right, second_energies))

    def search(i, constraints):
        point = feasible_point(constraints)
        if point is None:
            return None
        if i == len(MODES):
            second_field = tuple(point[j] + sum(int(c) * x for c, x in zip(delta[j], point))
                                 / denominator for j in MODES)
            return point[4:], point[:4], second_field
        for matching in pole_matchings(i, left, right, denominator, delta):
            witness = search(i + 1, constraints + matching)
            if witness is not None:
                return witness
        return None

    return search(0, rows)


def main():
    spaces = [s for n in range(1, len(STATES) + 1) for s in combinations(range(len(STATES)), n)]
    relabelings = [tuple(pair_index(p[i], p[j]) for i, j in STATES) for p in permutations(MODES)]
    seen = set()
    tested = 0
    # Equal ground spaces have equal mean shifts, hence equal fields. For distinct
    # spaces, exchanging models and simultaneously relabeling modes preserve collisions.
    for left, right in combinations(spaces, 2):
        if (left, right) in seen:
            continue
        for perm in relabelings:
            a = tuple(sorted(perm[k] for k in left))
            b = tuple(sorted(perm[k] for k in right))
            seen.update(((a, b), (b, a)))
        tested += 1
        witness = find_collision(left, right)
        if witness is not None:
            print(f'Collision in ground spaces {left} and {right}: V, h, h\' = {witness}')
            return
    print(f'No collision in {len(seen) // 2} pairs of distinct ground spaces '
          f'({tested} up to symmetry). Every linear feasibility decision was certified.')


if __name__ == '__main__':
    main()
