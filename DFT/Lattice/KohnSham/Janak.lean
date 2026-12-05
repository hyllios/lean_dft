/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Janak's theorem for fractional occupations on a lattice

The fixed one-body Hamiltonian includes the external potential. The site potential
obtained by differentiating the Hartree–exchange–correlation energy is added to it
at the density where the derivative is evaluated.

## Main results

* `hasDerivAt_fractionalOrbitalEnergy` computes the energy derivative along a path
  of occupations and relaxed orthonormal orbitals.
* `janak_occupation_derivative` identifies the derivative for one varying occupation
  with its self-consistent orbital eigenvalue.
-/

namespace DFT.Lattice.KohnSham

open Matrix Filter
open scoped Topology

variable {V I : Type*} [Fintype I] [Fintype V] [DecidableEq V]

/-- Site density of orbitals with occupations `n`. -/
noncomputable def fractionalOrbitalDensity (n : I → ℝ) (φ : I → EuclideanSpace ℂ V) : V → ℝ :=
  fun x => ∑ i, n i * ‖φ i x‖ ^ 2

/-- Occupation-weighted one-body energy plus the density functional `F`. -/
noncomputable def fractionalOrbitalEnergy (h : Matrix V V ℂ) (F : (V → ℝ) → ℝ)
    (n : I → ℝ) (φ : I → EuclideanSpace ℂ V) : ℝ :=
  (∑ i, n i * (inner ℂ (φ i) (h.toEuclideanLin (φ i))).re) + F (fractionalOrbitalDensity n φ)

/-- The density differential supplied by a real site potential. -/
noncomputable def sitePotentialPairing (w : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ x, w x • ContinuousLinearMap.proj x

omit [DecidableEq V] in
private lemma sitePotentialPairing_apply (w d : V → ℝ) :
    sitePotentialPairing w d = ∑ x, w x * d x := by
  simp [sitePotentialPairing]

private lemma diagonal_expectation (w : V → ℝ) (ψ : EuclideanSpace ℂ V) :
    (inner ℂ ψ ((diagonal (fun x => (w x : ℂ))).toEuclideanLin ψ)).re = ∑ x, w x * ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ x, (diagonal (fun x => (w x : ℂ)) *ᵥ ψ.ofLp) x * star (ψ x)).re = _
  simp only [mulVec_diagonal, Complex.star_def, mul_assoc, Complex.mul_conj', Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← Complex.ofReal_pow]

private lemma energy_split (h : Matrix V V ℂ) (F : (V → ℝ) → ℝ) (w : V → ℝ)
    (n : I → ℝ) (φ : I → EuclideanSpace ℂ V) :
    fractionalOrbitalEnergy h F n φ =
      (∑ i, n i * (inner ℂ (φ i) ((h + diagonal (fun x => (w x : ℂ))).toEuclideanLin (φ i))).re) +
      (F (fractionalOrbitalDensity n φ) -
        sitePotentialPairing w (fractionalOrbitalDensity n φ)) := by
  simp only [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re, mul_add,
    Finset.sum_add_distrib, diagonal_expectation, fractionalOrbitalEnergy]
  have hsum : (∑ i, n i * ∑ x, w x * ‖φ i x‖ ^ 2) =
      sitePotentialPairing w (fractionalOrbitalDensity n φ) := by
    simp only [sitePotentialPairing_apply, fractionalOrbitalDensity, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

private lemma stationary_orbital_expectation {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {ψ : ℝ → EuclideanSpace ℂ V} {t ε : ℝ} (hd : DifferentiableAt ℝ ψ t)
    (hn : ∀ᶠ s in 𝓝 t, ‖ψ s‖ = 1) (he : H.toEuclideanLin (ψ t) = (ε : ℂ) • ψ t) :
    HasDerivAt (fun s => (inner ℂ (ψ s) (H.toEuclideanLin (ψ s))).re) 0 t := by
  let A := H.toEuclideanLin.toContinuousLinearMap.restrictScalars ℝ
  have ds := hd.hasDerivAt
  have dA := A.hasFDerivAt.comp_hasDerivAt t ds
  have d := ds.inner ℂ dA
  have hconst : (fun s => inner ℂ (ψ s) (ψ s)) =ᶠ[𝓝 t] fun _ => 1 :=
    hn.mono fun _ hs => inner_self_eq_one_of_norm_eq_one hs
  have hz := (ds.inner ℂ ds).unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hconst)
  change HasDerivAt (fun s => inner ℂ (ψ s) (H.toEuclideanLin (ψ s)))
    (inner ℂ (ψ t) (H.toEuclideanLin (deriv ψ t)) +
      inner ℂ (deriv ψ t) (H.toEuclideanLin (ψ t))) t at d
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (ψ t) (deriv ψ t),
    he, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_add, hz, mul_zero] at d
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d

section Path

variable (h : Matrix V V ℂ) (F : (V → ℝ) → ℝ) (w : V → ℝ)
    (n : ℝ → I → ℝ) (φ : ℝ → I → EuclideanSpace ℂ V) (ε : I → ℝ) (t : ℝ)

variable (hh : h.IsHermitian) (hφ : ∀ i, DifferentiableAt ℝ (fun s => φ s i) t)
    (ho : ∀ᶠ s in 𝓝 t, Orthonormal ℂ (φ s))
    (hF : HasFDerivAt F (sitePotentialPairing w) (fractionalOrbitalDensity (n t) (φ t)))
    (he : ∀ i, (h + diagonal (fun x => (w x : ℂ))).toEuclideanLin (φ t i) = (ε i : ℂ) • φ t i)

include hh hφ ho hF he in
/-- Janak's differential along a relaxed path. Self-consistency is needed only at `t`.
The occupations may vary independently, so the path need not conserve particle number. -/
theorem hasDerivAt_fractionalOrbitalEnergy (dn : I → ℝ)
    (hn : ∀ i, HasDerivAt (fun s => n s i) (dn i) t) :
    HasDerivAt (fun s => fractionalOrbitalEnergy h F (n s) (φ s)) (∑ i, ε i * dn i) t := by
  let H := h + diagonal (fun x => (w x : ℂ))
  have hH : H.IsHermitian := hh.add (isHermitian_diagonal_iff.mpr (fun x => Complex.conj_ofReal _))
  have orbit (i : I) := stationary_orbital_expectation hH (hφ i)
    (ho.mono fun _ hs => hs.norm_eq_one i) (he i)
  have value (i : I) : (inner ℂ (φ t i) (H.toEuclideanLin (φ t i))).re = ε i := by
    rw [he i, inner_smul_right, inner_self_eq_one_of_norm_eq_one (ho.self_of_nhds.norm_eq_one i)]
    simp
  have dsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hn i).mul (orbit i))
  simp only [value, mul_zero, add_zero, mul_comm (dn _) (ε _)] at dsum
  let ρ := fun s => fractionalOrbitalDensity (n s) (φ s)
  have dρ : DifferentiableAt ℝ ρ t := by
    apply differentiableAt_pi.mpr
    intro x
    apply DifferentiableAt.fun_sum
    intro i _
    apply (hn i).differentiableAt.mul
    exact (((EuclideanSpace.proj (𝕜 := ℂ) x).restrictScalars ℝ).differentiableAt.comp t
      (hφ i)).norm_sq ℂ
  have dF := hF.comp_hasDerivAt t dρ.hasDerivAt
  have dw := (sitePotentialPairing w).hasFDerivAt.comp_hasDerivAt t dρ.hasDerivAt
  have drest := dF.sub dw
  rw [sub_self] at drest
  simpa only [energy_split h F w, add_zero, H, ρ, Function.comp_def, Pi.add_def, Pi.mul_apply,
    Pi.sub_def] using! dsum.add drest

include hh hφ ho hF he in
/-- Varying the occupation of orbital `j` at unit speed has energy derivative `ε j`. -/
theorem janak_occupation_derivative [DecidableEq I] (j : I)
    (hn : ∀ i, HasDerivAt (fun s => n s i) (if i = j then 1 else 0) t) :
    HasDerivAt (fun s => fractionalOrbitalEnergy h F (n s) (φ s)) (ε j) t := by
  simpa using hasDerivAt_fractionalOrbitalEnergy h F w n φ ε t hh hφ ho hF he _ hn

end Path

end DFT.Lattice.KohnSham
