# Certified Hubbard-dimer functional (N4)

Scripts behind `DFT/Lattice/Bridge/HubbardDimerCertificate.lean` (t = 1, U = 4, density (5/4, 3/4)).

- `exact.py`: Lieb's functional by maximizing E(v) − v·ρ over the potential difference (F ≈ −0.415960).
- `upper.py`: searches integer vectors n with |n|² = N² near the ground state. Two of them, with densities on either side of the target, give the convexity upper bound −142876/343545.
- `lower.py`: exact rational LDLᵀ factorization of H(v) − e at v = (−57/20, 0), e = −7957/2000. The pivots and multipliers are the `nlinarith` hints in `qf_hamN_vLow_ge`.

The Lean file is written by hand from this output; it is not generated.
