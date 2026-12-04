# F3 numerics: pure-state v-representability on small lattices (2026-11-29)

Exploratory numerics for ROADMAP F3 (blueprint chapter `unified`). For spinless fermions on small graphs (M ≤ 6) and random generic `H₀`,
sampled interior densities are inverted by maximizing the Lieb dual `E(v) − v·ρ` (smoothed by a free energy with
increasing β), the ground-space dimension `d` at the maximizer is read off, and the density is fitted by ensembles and
by real and complex pure states in that ground space. Result: ensemble- but not pure-state v-representable densities
occupy open sets (real states fail at `d = 2`, complex `H₀` at `d = 2`, real `H₀` with complex states needs `d ≥ 3`).
See the blueprint chapter `unified` and docs/SURPRISES.md for the conclusions and the literature (Penz–van Leeuwen 2021, 2023).

- `f3lib.py`: Hamiltonians (`build`), sampling of the hypersimplex, dual solver and pure/ensemble fits (`analyse`).
- `survey.py M...` (M = 3–5), `m6.py` (M = 6), `generic.py KIND M N` (random real `R` / complex `C` `H₀`):
  surveys, appending JSON lines to the current directory.
- `summarize.py FILE...`: failure fractions per system.
- `example_k3.py`: exact real-state counterexample (two fermions on the triangle, sympy).
- `example_c4.py`, `robust_c4.py`: exact complex-`H₀` counterexample (M = 4, N = 1) and its robustness under
  perturbations of `H₀`.

Data and logs of the runs reported in the roadmap: `numerics/f3/data/` (`survey_3_4_5.jsonl.gz` is gzipped;
`zcat` it before `summarize.py`). Requires numpy, scipy, sympy.
