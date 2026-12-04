/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Pilot
import ForMathlib.Analysis.InnerProductSpace.SpectralEvolution

/-!
# The interacting Hamiltonian on the full coefficient Hilbert space

## Main results

The shifted Hamiltonian has a bounded inverse onto the H² domain. The unshifted Hamiltonian
generates a strongly continuous unitary group there, with generator −iH₀ on the range of
the inverse. The statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp InnerProductSpace

variable {N D : ℕ}

local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

/-- A shifted inverse and a unitary group for the full interacting Hamiltonian, with the
physical action of its generator on the full H² domain. -/
structure FullHamiltonianData (Vee : Fn D) (a : ℝ) (R : X →L[ℂ] X) (U : ℝ → X ≃ₗᵢ[ℂ] X) :
    Prop where
  shift : 1 ≤ a
  inverse : ∀ z : X, MemHsN 2 (R z) ∧ normHsSqN 2 (R z) ≤ 4 * ‖z‖ ^ 2 ∧
    hamK Vee a (R z) = z
  unique : ∀ x z : X, MemHsN 2 x → hamK Vee a x = z → R z = x
  zero : ∀ z : X, U 0 z = z
  add : ∀ s t (z : X), U (s + t) z = U s (U t z)
  continuous : Continuous (fun p : ℝ × X => U p.1 p.2)
  commute : ∀ t (z : X), U t (R z) = R (U t z)
  generator : ∀ (z : X) r, HasDerivAt (fun s => U s (R z)) (-I • U r (z - (a : ℂ) • R z)) r

private theorem full_mem_lp {u : Wf N D} : Memℓp u 2 ↔ MemL2N u := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [MemL2N]

private theorem full_norm (x : X) : ‖x‖ ^ 2 = normL2SqN x := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

private theorem full_inner (x y : X) : inner ℂ x y = innerN x y := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

private theorem full_compact_ball (C : ℝ) : IsCompact {x : X | MemHsN 2 x ∧ normHsSqN 2 x ≤ C} := by
  apply IsSeqCompact.isCompact
  intro x hx
  obtain ⟨φ, u, hφ, hu, hC, ht⟩ := rellich_HsN (show 0 < 2 by decide) hx
  let y : X := ⟨u, full_mem_lp.2 hu.memL2N⟩
  refine ⟨y, ⟨hu, hC⟩, φ, hφ, ?_⟩
  have hsq (n : ℕ) : (1 / 2 : ℝ) * normHsSqN 0 ((x (φ n) : Wf N D) - u) =
      ‖x (φ n) - y‖ ^ 2 := by
    rw [full_norm]
    change (1 / 2 : ℝ) * (∑' k, (1 + kSqN k ^ 0) * ‖x (φ n) k - u k‖ ^ 2) =
      ∑' k, ‖x (φ n) k - u k‖ ^ 2
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht
  simp only [mul_zero] at h
  change Tendsto (fun n => x (φ n)) atTop (𝓝 y)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (h.congr hsq).sqrt

private theorem full_resolvent [NeZero N] {Vee : Fn D} (hv : VeeAssumption Vee) :
    ∃ (a : ℝ) (R : X →L[ℂ] X), 1 ≤ a ∧ IsCompactOperator R ∧ R.IsSymmetric ∧
      Function.Injective R ∧ (∀ z : X, 0 ≤ (inner ℂ z (R z)).re) ∧
      (∀ z : X, MemHsN 2 (R z) ∧ normHsSqN 2 (R z) ≤ 4 * ‖z‖ ^ 2 ∧ hamK Vee a (R z) = z) ∧
      ∀ x z : X, MemHsN 2 x → hamK Vee a x = z → R z = x := by
  classical
  obtain ⟨Cv, hCv, hVb⟩ := ne_veeAct_bound (N := N) hv
  obtain ⟨a, hlarge, ha, hi⟩ :=
    QM.ManyBody.Torus.exists_shiftedHamiltonian_inverse_ge (N := N) hv (2 + Cv)
  choose v hH hE hB huniq using fun x : X => hi x (full_mem_lp.1 x.prop)
  let r (x : X) : X := ⟨v x, full_mem_lp.2 (hH x).memL2N⟩
  have hsub (x y : X) : r (x - y) = r x - r y := by
    apply lp.ext
    apply Eq.symm
    apply huniq (x - y) _ (ne_memHsN_sub (hH x) (hH y))
    change hamK Vee a (v x - v y) = (x : Wf N D) - y
    rw [rg_hamK_sub hv a (hH x) (hH y)]
    exact congrArg₂ (· - ·) (hE x) (hE y)
  have hsmul (c : ℂ) (x : X) : r (c • x) = c • r x := by
    apply lp.ext
    apply Eq.symm
    have hm : MemHsN 2 (c • v x) := by
      apply ((hH x).mul_left (‖c‖ ^ 2)).congr
      intro k
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      ring
    apply huniq (c • x) _ hm
    rw [hamAct_smul, smul_comm (a : ℂ) c, ← smul_add, hE x]
    rfl
  let A : X →ₗ[ℂ] X :=
    { toFun := r
      map_add' := fun x y => eq_add_of_sub_eq (by simpa using (hsub (x + y) y).symm)
      map_smul' := hsmul }
  have hn (x : X) : ‖r x‖ ≤ 2 * ‖x‖ := by
    have hb := (ne_normL2SqN_le_H2 (hH x)).trans (hB x)
    change normL2SqN (r x) ≤ 4 * normL2SqN x at hb
    rw [← full_norm, ← full_norm] at hb
    nlinarith [norm_nonneg (r x), norm_nonneg x]
  let R := A.mkContinuous 2 hn
  have heq (x : X) : hamK Vee a (R x) = x := hE x
  refine ⟨a, R, ha, ?_, ?_, ?_, ?_, fun z => ⟨hH z, (hB z).trans_eq ?_, heq z⟩,
    fun x z hx he => lp.ext (huniq z x hx he).symm⟩
  · apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).2
    refine ⟨_, full_compact_ball 4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hH x, (hB x).trans ?_⟩
    rw [← full_norm]
    have hunit : ‖x‖ ≤ 1 := by simpa using hx
    nlinarith [norm_nonneg x]
  · intro x y
    change inner ℂ (R x) y = inner ℂ x (R y)
    rw [full_inner, full_inner]
    change innerN (v x) y = innerN x (v y)
    calc innerN (v x) y = innerN (v x) (hamK Vee a (v y)) := congrArg (innerN (v x)) (hE y).symm
      _ = innerN (hamK Vee a (v x)) (v y) := rg_hamK_sym hv a (hH x) (hH y)
      _ = innerN x (v y) := congrArg (fun w => innerN w (v y)) (hE x)
  · intro x y hxy
    apply lp.ext
    rw [← heq x, ← heq y, hxy]
  · intro x
    rw [full_inner, ne_inner_conj x (R x), Complex.conj_re]
    change 0 ≤ (innerN (v x) x).re
    rw [← hE x]
    obtain ⟨_, _, hham⟩ := ne_ham0_bound (N := N) hv
    rw [ne_inner_add_right (ne_summable_inner (hH x).memL2N (hham _ (hH x)).1)
      (ne_summable_inner (hH x).memL2N (rg_memL2N_csmul _ (hH x).memL2N)),
      ne_inner_smul_right, ne_inner_self, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hl := (ne_klmn hCv hVb (hH x)).1
    have hn₀ := ne_normL2SqN_nonneg (v x)
    nlinarith [mul_le_mul_of_nonneg_right hlarge hn₀]
  · rw [full_norm]

/-- The interacting Hamiltonian on the full L² space admits an eigenbasis
with H² eigenvectors and finite energy sublevels. -/
theorem exists_fullHamiltonianBasis [NeZero N] {Vee : Fn D} (hv : VeeAssumption Vee) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ X) (E : ι → ℝ),
      (∀ L : ℝ, {i | E i ≤ L}.Finite) ∧
        ∀ i, MemHsN 2 (b i) ∧ hamAct Vee 0 (b i) = (E i : ℂ) • (b i : Wf N D) := by
  obtain ⟨a, R, _, hc, hs, hi, hp, hR, _⟩ := full_resolvent (N := N) hv
  obtain ⟨ι, b, e, he, hb, hf⟩ := R.exists_hilbertBasis_reciprocal_eigenvalues hc hs hi hp
  refine ⟨ι, b, fun i => e i - a, fun L => (hf (L + a)).subset ?_, fun i => ?_⟩
  · intro i hi
    change e i - a ≤ L at hi
    change e i ≤ L + a
    linarith
  · have hne : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
    have hvec : (e i : ℂ) • R (b i) = b i := by
      rw [hb, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hw : (e i : ℂ) • (R (b i) : Wf N D) = (b i : Wf N D) :=
      congrArg (fun x : X => (x : Wf N D)) hvec
    obtain ⟨hmem, _, hshift⟩ := hR (b i)
    constructor
    · rw [← hw]
      apply (hmem.mul_left (‖(e i : ℂ)‖ ^ 2)).congr
      intro k
      simp [mul_pow, mul_left_comm]
    · have hact : hamK Vee a (b i : Wf N D) = (e i : ℂ) • ((b i : Wf N D) : Wf N D) := by
        conv_lhs => rw [← hw]
        change hamAct Vee 0 (_ • _) + (a : ℂ) • (_ • _) = _
        rw [hamAct_smul, smul_comm (a : ℂ) (e i : ℂ), ← smul_add]
        exact congrArg ((e i : ℂ) • ·) hshift
      change hamAct Vee 0 (b i : Wf N D) + (a : ℂ) • (b i : Wf N D) = _ at hact
      rw [Complex.ofReal_sub, sub_smul]
      exact eq_sub_of_add_eq hact

/-- The unshifted Hamiltonian on the unrestricted Hilbert space generates the unitary
group with domain H² and has a shifted resolvent with the uniform graph estimate. -/
theorem exists_fullHamiltonianData [NeZero N] {Vee : Fn D} (hv : VeeAssumption Vee) :
    ∃ (a : ℝ) (R : X →L[ℂ] X) (U : ℝ → X ≃ₗᵢ[ℂ] X), FullHamiltonianData Vee a R U := by
  obtain ⟨a, R, ha, hc, hs, hi, hp, hinv, huniq⟩ := full_resolvent (N := N) hv
  obtain ⟨ι, b, e, he, hb, _⟩ := R.exists_hilbertBasis_reciprocal_eigenvalues hc hs hi hp
  let E (i : ι) := e i - a
  let U := b.spectralEvolution E
  have hcoeff (z : X) (i : ι) : b.repr (R z) i = (e i : ℂ)⁻¹ * b.repr z i := by
    have h : inner ℂ (R (b i)) z = inner ℂ (b i) (R z) := hs (b i) z
    rw [b.repr_apply_apply, b.repr_apply_apply, ← h, hb, inner_smul_left]
    simp
  refine ⟨a, R, U, ha, hinv, huniq, b.spectralEvolution_zero E, b.spectralEvolution_add E,
    b.continuous_spectralEvolution E, ?_, ?_⟩
  · intro t z
    apply b.repr.injective
    apply lp.ext
    funext i
    change b.repr (b.spectralEvolution E t (R z)) i = b.repr (R (b.spectralEvolution E t z)) i
    rw [b.spectralEvolution_repr, hcoeff, hcoeff, b.spectralEvolution_repr]
    ring
  · intro z r
    apply b.hasDerivAt_spectralEvolution E
    intro i
    simp only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hcoeff, E, ofReal_sub]
    have hne : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
    field_simp

end DFT.Continuum.Torus.TimeDependent.Density
