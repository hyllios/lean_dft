# References — lean_dft (Matsubara formalism, lean_dft#1)

Primary sources for the statements of [`SPEC.md`](SPEC.md). Journal metadata and DOIs were checked
against Crossref on 2026-12-03. The finite-dimensional statements of the spec are exact theorems
about matrices; the literature fixes the conventions and the physical meaning, the proofs are
self-contained.

## Imaginary time and the KMS condition

1. T. Matsubara, "A New Approach to Quantum-Statistical Mechanics", *Prog. Theor. Phys.* **14**,
   351 (1955). doi:[10.1143/PTP.14.351](https://doi.org/10.1143/PTP.14.351).
   Temperature (imaginary-time) formalism; discrete frequencies `(2n+1)π/β` and `2nπ/β`.
2. R. Kubo, "Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
   Applications to Magnetic and Conduction Problems", *J. Phys. Soc. Jpn.* **12**, 570 (1957).
   doi:[10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570). The KMS relation
   `⟨A(t) B⟩ = ⟨B A(t + iβ)⟩` (formalized as `QM.Finite.kms`).
3. P. C. Martin and J. Schwinger, "Theory of Many-Particle Systems. I", *Phys. Rev.* **115**, 1342
   (1959). doi:[10.1103/PhysRev.115.1342](https://doi.org/10.1103/PhysRev.115.1342). The boundary
   condition in imaginary time, i.e. the (anti)periodicity `G(τ - β) = ζ G(τ)` (M2).

## Analytic continuation

4. G. Baym and N. D. Mermin, "Determination of Thermodynamic Green's Functions",
   *J. Math. Phys.* **2**, 232 (1961). doi:[10.1063/1.1703704](https://doi.org/10.1063/1.1703704).
   The values at the Matsubara frequencies determine the continuation to the upper and lower half
   planes. M8 is the finite-dimensional, explicit form of the identity
   `G^M(iω_n) = G^R(μ + iω_n)`, `ω_n > 0`; the uniqueness theorem itself is out of scope.

## Textbooks (conventions)

5. A. L. Fetter and J. D. Walecka, *Quantum Theory of Many-Particle Systems* (McGraw-Hill, 1971;
   Dover reprint 2003), chapter "Finite-Temperature Formalism": temperature Green's functions
   `𝒢(τ) = -Tr[ρ T_τ c(τ) c†]`, Fourier coefficients `∫_0^β e^{iω_nτ} 𝒢(τ) dτ`, Lehmann
   representation and continuation to the retarded function.
6. H. Bruus and K. Flensberg, *Many-Body Quantum Theory in Condensed Matter Physics: An
   Introduction* (Oxford University Press, 2004), chapter "Imaginary time Green's functions":
   free propagator `1/(iω_n - ξ)`, connection Matsubara ↔ retarded, Matsubara sums by contour
   integration (with the convergence factor `e^{iω_n0⁺}`, giving `n_F(ξ)`).
7. G. D. Mahan, *Many-Particle Physics*, 3rd ed. (Kluwer/Plenum, 2000): Matsubara Green's
   functions and frequency sums.

## Mathematics used in the proofs

8. Partial fractions of the cotangent, `π cot πx = lim_N Σ_{n=-N}^{N} 1/(x - n)` for `x ∉ ℤ`:
   Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean`
   (`tendsto_logDeriv_euler_cot_sub`, `cot_series_rep'`, `cot_series_rep`,
   `Complex.cot_eq_exp_ratio`), derived there from Euler's sine product
   (`Complex.tendsto_euler_sin_prod`). This gives M6 (see SPEC §5).
9. `∫_a^b e^{cx} dx = (e^{cb} - e^{ca})/c` for `c ≠ 0`: Mathlib `integral_exp_mul_complex`.

## Repository results the work builds on

- `QM.Finite.kms`, `QM.Finite.heisC`, `QM.Finite.gibbs_eq_exp` (`QM/Finite/KMS.lean`, B4.4); `QM.Finite.gibbs_eq_sum`,
  `QM.Finite.trace_gibbs` (`QM/Finite/Gibbs.lean`, B4.1–B4.2).
- `Matrix.IsHermitian.exp_smul_eq_sum`, `cfc_eq_sum` (`ForMathlib/Analysis/Matrix/HermitianCFC.lean`).
- `QM.Green.greenState`, `greenState_gibbs`, `gibbs_eq_sum_gibbsWeight`
  (`QM/Green/GibbsState.lean`, B4.8); `greenEns_eq_pairs`, `pairWeight_eq_zero_of_num`, `numBasis`,
  `numBasis_eigen`, `gibbsWeight`, `fermi` (`QM/Green/Thermal.lean`); `ann`, `cre`,
  `ann_mul_cre_add` (`QM/ManyBody/Fock.lean`); `numTot` (`QM/ManyBody/Number.lean`);
  `IsNumConserving` (`QM/Green/Representability.lean`).
