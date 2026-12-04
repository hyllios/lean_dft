/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.Energy
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Ops
import QM.ManyBody.Torus.SpectralResolvent
import ForMathlib.Analysis.InnerProductSpace.CompactResolvent

/-!
# Spectral resolution of the interacting torus Hamiltonian

## Main results

* `exists_sector_resolvent` gives a compact positive shifted inverse on each exchange sector.
* `exists_sector_hamiltonian_basis` gives the unshifted energies with their multiplicities.

All declarations are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology
open scoped lp InnerProductSpace

variable {N D : ℕ}

/-- The coefficient Hilbert space for the chosen exchange statistic. -/
noncomputable def exchangeSector (N D : ℕ) (fermionic : Bool) :
    ClosedSubmodule ℂ ℓ²(Fin N → Mom D, ℂ) where
  carrier := {x | IsSymm fermionic x}
  zero_mem' := by intro σ p; simp
  add_mem' := by
    intro x y hx hy σ p
    change x (p ∘ σ) + y (p ∘ σ) = _ * (x p + y p)
    rw [hx σ p, hy σ p, mul_add]
  smul_mem' := by
    intro c x hx σ p
    change c * x (p ∘ σ) = _ * (c * x p)
    rw [hx σ p, mul_left_comm]
  isClosed' := by
    have heval (k : Fin N → Mom D) : Continuous fun x : ℓ²(Fin N → Mom D, ℂ) => x k :=
      (lp.evalCLM ℂ _ 2 k).continuous
    simp only [IsSymm, ofPred_forall]
    exact isClosed_iInter fun σ => isClosed_iInter fun p =>
      isClosed_eq (heval _) (continuous_const.mul (heval _))

private theorem pilot_mem_lp {f : Wf N D} : Memℓp f 2 ↔ MemL2N f := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [MemL2N]

private theorem pilot_norm_sq (x : ℓ²(Fin N → Mom D, ℂ)) : ‖x‖ ^ 2 = normL2SqN x := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

private theorem pilot_inner {stat : Bool} (x y : exchangeSector N D stat) :
    inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

private theorem pilot_compact_ball (stat : Bool) (C : ℝ) :
    IsCompact {x : exchangeSector N D stat | MemHsN 2 x.val ∧ normHsSqN 2 x.val ≤ C} := by
  apply IsSeqCompact.isCompact
  intro x hx
  obtain ⟨φ, u, hφ, hu, hC, ht⟩ := rellich_HsN (show 0 < 2 by decide) hx
  let y : ℓ²(Fin N → Mom D, ℂ) := ⟨u, pilot_mem_lp.2 hu.memL2N⟩
  have htn : Tendsto (fun n => ‖(x (φ n)).val - y‖ ^ 2) atTop (𝓝 0) := by
    have hh : ∀ n, (1 / 2 : ℝ) * normHsSqN 0 (((x (φ n)).val : Wf N D) - (y : Wf N D)) =
        ‖(x (φ n)).val - y‖ ^ 2 := by
      intro n
      rw [pilot_norm_sq]
      simp [normHsSqN, normL2SqN, ← tsum_mul_left]
      exact tsum_congr fun k => by ring
    exact (show (1 / 2 : ℝ) * 0 = 0 by ring) ▸
      (tendsto_const_nhds.mul ht).congr hh
  have htt : Tendsto (fun n => (x (φ n)).val) atTop (𝓝 y) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using htn.sqrt
  have hmem := (exchangeSector N D stat).isClosed.mem_of_tendsto htt
    (Eventually.of_forall fun n => (x (φ n)).property)
  exact ⟨⟨y, hmem⟩, ⟨hu, hC⟩, φ, hφ, tendsto_subtype_rng.2 htt⟩

/-- On the exchange sector the shifted inverse is compact, positive, injective and symmetric.
Its values solve the concrete coefficient equation in the full H² operator domain. -/
theorem exists_sector_resolvent [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    (fermionic : Bool) :
    ∃ (a : ℝ) (R : exchangeSector N D fermionic →L[ℂ] exchangeSector N D fermionic),
      1 ≤ a ∧ IsCompactOperator R ∧ R.IsSymmetric ∧ Function.Injective R ∧
      (∀ x, 0 ≤ (inner ℂ x (R x)).re) ∧ ∀ x, MemHsN 2 (R x).val ∧
        hamK Vee a (R x).val = x.val := by
  classical
  let S := exchangeSector N D fermionic
  obtain ⟨Cv, hCv, hVb⟩ := ne_veeAct_bound (N := N) hV
  obtain ⟨a, haM, ha, hinv⟩ :=
    QM.ManyBody.Torus.exists_shiftedHamiltonian_inverse_ge (N := N) hV (2 + Cv)
  choose U hH hE hB huniq using fun x : S => hinv x.val (pilot_mem_lp.1 x.val.prop)
  have hsymm (x : S) : IsSymm fermionic (U x) :=
    QM.ManyBody.Torus.shiftedHamiltonian_inverse_isSymm hV x.prop (hH x) (hE x) (huniq x)
  let R₀ (x : S) : S := ⟨⟨U x, pilot_mem_lp.2 (hH x).memL2N⟩, hsymm x⟩
  have hsub (x y : S) : R₀ (x - y) = R₀ x - R₀ y := by
    apply Subtype.ext
    apply lp.ext
    apply Eq.symm
    apply huniq (x - y) _ (ne_memHsN_sub (hH x) (hH y))
    change hamK Vee a (U x - U y) = (x.val : Wf N D) - y.val
    rw [rg_hamK_sub hV a (hH x) (hH y)]
    exact congrArg₂ (· - ·) (hE x) (hE y)
  have hsmul (c : ℂ) (x : S) : R₀ (c • x) = c • R₀ x := by
    apply Subtype.ext
    apply lp.ext
    apply Eq.symm
    have hm : MemHsN 2 (c • U x) := by
      apply ((hH x).mul_left (‖c‖ ^ 2)).congr
      intro k
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      ring
    apply huniq (c • x) _ hm
    rw [hamAct_smul, smul_comm (a : ℂ) c, ← smul_add, hE x]
    rfl
  let A : S →ₗ[ℂ] S :=
    { toFun := R₀
      map_add' := fun x y => eq_add_of_sub_eq (by simpa using (hsub (x + y) y).symm)
      map_smul' := hsmul }
  have hn (x : S) : ‖R₀ x‖ ≤ 2 * ‖x‖ := by
    have hb := (ne_normL2SqN_le_H2 (hH x)).trans (hB x)
    change normL2SqN (R₀ x).val ≤ 4 * normL2SqN x.val at hb
    rw [← pilot_norm_sq, ← pilot_norm_sq] at hb
    change ‖(R₀ x).val‖ ≤ 2 * ‖x.val‖
    nlinarith [norm_nonneg (R₀ x).val, norm_nonneg x.val]
  let R := A.mkContinuous 2 hn
  have heq (x : S) : hamK Vee a (R x).val = x.val := hE x
  refine ⟨a, R, ha, ?_, ?_, ?_, ?_, fun x => ⟨hH x, heq x⟩⟩
  · apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).2
    refine ⟨_, pilot_compact_ball fermionic 4, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    refine ⟨hH x, (hB x).trans ?_⟩
    rw [← pilot_norm_sq]
    have hh : ‖x.val‖ ≤ 1 := by simpa using hx
    nlinarith [norm_nonneg x.val]
  · intro x y
    change inner ℂ (R x) y = inner ℂ x (R y)
    rw [pilot_inner, pilot_inner]
    change innerN (U x) y.val = innerN x.val (U y)
    calc innerN (U x) y.val = innerN (U x) (hamK Vee a (U y)) :=
          congrArg (innerN (U x)) (hE y).symm
      _ = innerN (hamK Vee a (U x)) (U y) := rg_hamK_sym hV a (hH x) (hH y)
      _ = innerN x.val (U y) := congrArg (fun z => innerN z (U y)) (hE x)
  · intro x y hxy
    apply Subtype.ext
    apply lp.ext
    rw [← heq x, ← heq y, hxy]
  · intro x
    rw [pilot_inner, ne_inner_conj x.val (R x).val, Complex.conj_re]
    change 0 ≤ (innerN (U x) x.val).re
    rw [← hE x]
    obtain ⟨_, _, hham⟩ := ne_ham0_bound (N := N) hV
    rw [ne_inner_add_right (ne_summable_inner (hH x).memL2N (hham _ (hH x)).1)
      (ne_summable_inner (hH x).memL2N (rg_memL2N_csmul _ (hH x).memL2N)),
      ne_inner_smul_right, ne_inner_self, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hl := (ne_klmn hCv hVb (hH x)).1
    have hn0 := ne_normL2SqN_nonneg (U x)
    nlinarith [mul_le_mul_of_nonneg_right haM hn0]

/-- Each sector has a complete eigenbasis for the original Hamiltonian with finite energy sublevels.
This formulation also covers finite-dimensional and zero-dimensional sectors. -/
theorem exists_sector_hamiltonian_basis [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    (fermionic : Bool) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ),
      (∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val) ∧
      ∀ L : ℝ, {i | E i ≤ L}.Finite := by
  obtain ⟨a, R, -, hc, hs, hi, hp, hR⟩ := exists_sector_resolvent (N := N) hV fermionic
  obtain ⟨ι, b, e, he, hb, hf⟩ := R.exists_hilbertBasis_reciprocal_eigenvalues hc hs hi hp
  refine ⟨ι, b, fun i => e i - a, fun i => ?_, fun L => (hf (L + a)).subset ?_⟩
  · have hne : (e i : ℂ) ≠ 0 := by exact_mod_cast (he i).ne'
    have hvec : (e i : ℂ) • R (b i) = b i := by
      rw [hb, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hw : (e i : ℂ) • ((R (b i)).val : Wf N D) = (b i).val :=
      congrArg (fun x : exchangeSector N D fermionic => (x.val : Wf N D)) hvec
    obtain ⟨hmem, hshift⟩ := hR (b i)
    constructor
    · rw [← hw]
      apply (hmem.mul_left (‖(e i : ℂ)‖ ^ 2)).congr
      intro k
      simp [mul_pow, mul_left_comm]
    · have hact : hamK Vee a (b i).val = (e i : ℂ) • ((b i).val : Wf N D) := by
        conv_lhs => rw [← hw]
        change hamAct Vee 0 (_ • _) + (a : ℂ) • (_ • _) = _
        rw [hamAct_smul, smul_comm (a : ℂ) (e i : ℂ), ← smul_add]
        exact congrArg ((e i : ℂ) • ·) hshift
      change hamAct Vee 0 (b i).val + (a : ℂ) • (b i).val = _ at hact
      rw [Complex.ofReal_sub, sub_smul]
      exact eq_sub_of_add_eq hact
  · intro i hi
    change e i - a ≤ L at hi
    change e i ≤ L + a
    linarith

end DFT.Continuum.Torus.TimeDependent.Density
