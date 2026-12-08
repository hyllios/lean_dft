# References — lean_dft

§A lists the sources for the Hubbard model and Lieb's theorem (lean_dft#5, [`SPEC.md`](SPEC.md)); the
sections after it are the references of the Matsubara work (lean_dft#1). Journal metadata and DOIs were
checked against Crossref (§A on 2026-12-08, the rest on 2026-12-03). Volume and page numbers are given
only where Crossref confirmed them.

## A. Lieb's theorem and the Hubbard model (lean_dft#5)

A1. E. H. Lieb, "Two theorems on the Hubbard model", *Phys. Rev. Lett.* **62**, 1201 (1989).
    doi:[10.1103/PhysRevLett.62.1201](https://doi.org/10.1103/PhysRevLett.62.1201).
    Theorem 1 (attractive, site-dependent `U_x ≤ 0`, any connected graph: `S = 0` ground state, unique
    for `U_x < 0`) by spin-space reflection positivity; theorem 2 (repulsive, constant `U`, bipartite,
    half filling: `S = ½||A| - |B||`, unique up to the `2S + 1` degeneracy) via the partial particle–hole
    transformation. Its remarks note that theorem 2 needs particle–hole symmetry; SPEC D1 shows the
    `n↑n↓` form with site-dependent `U` fails and uses the symmetric form instead. SPEC §4 follows the
    proof of theorem 1; SPEC §7 replaces the `U → ∞` step of theorem 2 by a comparison argument.
A2. E. H. Lieb and D. Mattis, "Ordering Energy Levels of Interacting Spin Systems", *J. Math. Phys.*
    (1962). doi:[10.1063/1.1724276](https://doi.org/10.1063/1.1724276). Ground-state spin
    `|S_A - S_B|` of bipartite Heisenberg antiferro-/ferrimagnets by the Marshall sign and
    Perron–Frobenius; the spin-model analogue of K1 (roadmap K3, `QM/ManyBody/Lattice/MarshallGround.lean`).
A3. H. Tasaki, "The Hubbard model – an introduction and selected rigorous results", *J. Phys.: Condens.
    Matter* (1998). doi:[10.1088/0953-8984/10/20/004](https://doi.org/10.1088/0953-8984/10/20/004).
    Theorem 5.2 restates Lieb's theorem (even `|Λ|`, constant `U`); the section around it reviews the
    reflection-positivity proof and the particle–hole transformation.
A4. H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Graduate Texts in Physics
    (Springer, 2020). doi:[10.1007/978-3-030-41265-4](https://doi.org/10.1007/978-3-030-41265-4).
    Textbook on quantum spin systems; chapter "Basics of Quantum Spin Systems" is background for the
    spin algebra of SPEC §3 (no theorem of the spec depends on it).
A5. G.-S. Tian, "Lieb's Spin-Reflection-Positivity Method and Its Applications to Strongly Correlated
    Electron Systems", *J. Stat. Phys.* (2004).
    doi:[10.1023/B:JOSS.0000037214.70064.78](https://doi.org/10.1023/B:JOSS.0000037214.70064.78).
    Review of the method, its extensions and the role of the Marshall sign.

Repository results the K1 work builds on: Fock space, `cre`, `ann`, `jwSign`, `ann_mul_cre_add`
(`QM/ManyBody/Fock.lean`); `num`, `numTot` (`QM/ManyBody/Number.lean`); `oneBody`
(`QM/ManyBody/OneBody.lean`); `upM`, `dnM`, `spinConf`, `upPart`, `dnPart`, `tens`, `par`, `spinOneBody`,
`spinOneBody_mulVec_tens`, `hubbardOp` (`QM/ManyBody/Spin.lean`); `ph`, `ph_ann_ph`
(`QM/ManyBody/ParticleHole.lean`); `Conf`, `occF` (`QM/ManyBody/Configurations.lean`);
`spinExchange_induction` (`QM/ManyBody/Lattice/SpinExchange.lean`); `Marshall.real_ground_data`
(`QM/ManyBody/Lattice/MarshallGround.lean`); spectral helpers in
`ForMathlib/Analysis/Matrix/HermitianCFC.lean`; Mathlib `Matrix.PosDef`, `SimpleGraph.Connected`.

# Matsubara formalism (lean_dft#1)

Primary sources for the Matsubara statements (specification of lean_dft#1, commit `9353e61`). The
finite-dimensional statements are exact theorems about matrices; the literature fixes the conventions
and the physical meaning, the proofs are self-contained.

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
