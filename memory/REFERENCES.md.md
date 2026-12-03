# memory: REFERENCES.md

## Purpose
Literature and code references for the Matsubara work item (lean_dft#1): Matsubara 1955, Kubo 1957 (KMS),
Martin–Schwinger 1959 (imaginary-time boundary condition), Baym–Mermin 1961 (continuation), textbooks
(Fetter–Walecka, Bruus–Flensberg, Mahan), the Mathlib cotangent series used for M6, and the repository
lemmas the proofs should reuse.

## Invariants & Conventions
- Journal metadata/DOIs verified via Crossref (literature tool) on 2026-12-03; textbooks cited by chapter
  title only (section numbers were not verified, so none are given).

## Decisions & Reasons
- Mathlib lemma names (`tendsto_logDeriv_euler_cot_sub`, `cot_series_rep'`, `Complex.cot_eq_exp_ratio`,
  `integral_exp_mul_complex`) are listed because they are the shortest proof route; checked to exist in the
  pinned Mathlib (lean_packages ed675feac151de40).

## Pitfalls
- Do not add section/equation numbers for the textbooks without checking a copy.
