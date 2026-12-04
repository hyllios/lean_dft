/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.H2
import ForMathlib.Analysis.ODE.EnergyBounds

/-!
# Uniqueness in the Schrödinger initial value problem

## Main results

A continuous spatial H² potential gives uniqueness among strong solutions for complex as well
as real-valued potentials. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Complex Topology
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {Vee : Fn D}

private theorem direct_multiplier_bound (hD : D ≤ 3) {V : ℝ → Fn D} {T : ℝ}
    (hV : ContHs 2 V T) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ a : Wf N D, MemL2N a →
      ‖innerN a (potAct (V t) a)‖ ≤ K * normL2SqN a := by
  obtain ⟨M, hM⟩ := hV.bdd
  obtain ⟨C, hC, hb⟩ := nx_mulJ_L2 (N := N) hD
  let A := C * max M 0
  have hA : 0 ≤ A := mul_nonneg hC (le_max_right _ _)
  refine ⟨N * √A, fun t ht a ha => ?_⟩
  have hL j := hb j (V t) a (hM t ht).1 ha
  have hpair (j : Fin N) : ‖innerN (neMj j (V t) a) a‖ ≤ √A * normL2SqN a := by
    have h := ne_norm_inner_le (hL j).1 ha
    have hb' : normL2SqN (neMj j (V t) a) ≤ A * normL2SqN a :=
      (hL j).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hM t ht).2.trans (le_max_left M 0)) hC)
        (ne_normL2SqN_nonneg a))
    refine h.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb')
      (Real.sqrt_nonneg _)).trans ?_)
    rw [Real.sqrt_mul hA, mul_assoc, Real.mul_self_sqrt (ne_normL2SqN_nonneg a)]
  rw [ne_inner_conj a, Complex.norm_conj, ne_potAct_eq_sum,
    ne_inner_sum_left _ (fun j _ => ne_summable_inner (hL j).1 ha)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hpair j).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem direct_rate (hD : D ≤ 3) (hv : VeeAssumption Vee) {W : Fn D}
    (hW : MemHs 2 W) {a v : Wf N D} (ha : MemHsN 2 a) (heq : I • v = hamAct Vee W a) :
    (pairS 0 v a + pairS 0 a v).re = 2 * (innerN a (potAct W a)).im := by
  have hH := rg_im_inner_hamK hv 0 ha
  have hpot := ne_potAct_memL2N hD hW.memL2 ha
  obtain ⟨_, _, hb⟩ := ne_ham0_bound (N := N) hv
  have hv' : v = -I • (hamK Vee 0 a + potAct W a) := by
    rw [← show hamAct Vee W a = hamK Vee 0 a + potAct W a by
      simpa using rg_hamAct_eq Vee W 0 a, ← heq, smul_smul]
    simp
  have hadd := ne_inner_add_right (ne_summable_inner ha.memL2N (hb a ha).1)
    (ne_summable_inner ha.memL2N hpot)
  have hh : innerN a (hamK Vee 0 a + potAct W a) =
      innerN a (hamK Vee 0 a) + innerN a (potAct W a) := by simpa [hamK] using hadd
  have hpair (f g : Wf N D) : pairS 0 f g = innerN f g := by simp [pairS, innerN]
  rw [hpair, hpair, ne_inner_conj v a, hv', ne_inner_smul_right, hh]
  simp [hH, Complex.mul_re]
  ring

/-- Uniqueness for the direct equation with a continuous time-dependent H² potential. -/
theorem direct_solution_unique (hD : D ≤ 3) (hv : VeeAssumption Vee) {V : ℝ → Fn D} {T : ℝ}
    (hV : ContHs 2 V T) {Ψ₀ : Wf N D} {Ψ Φ : ℝ → Wf N D}
    (hΨ : IsSolution Vee V Ψ₀ T Ψ) (hΦ : IsSolution Vee V Ψ₀ T Φ) :
    ∀ t ∈ Icc 0 T, Ψ t = Φ t := by
  obtain ⟨K, hk⟩ := direct_multiplier_bound (N := N) hD hV
  obtain ⟨⟨hΨ2, _⟩, hΨ0, Ψ', ⟨hΨ'L2, hΨd⟩, _, hΨeq⟩ := hΨ
  obtain ⟨⟨hΦ2, _⟩, hΦ0, Φ', ⟨hΦ'L2, hΦd⟩, _, hΦeq⟩ := hΦ
  let δ (t : ℝ) := Ψ t - Φ t
  let e (t : ℝ) := normL2SqN (δ t)
  let rate (t : ℝ) := 2 * (innerN (δ t) (potAct (V t) (δ t))).im
  have hδ2 t (ht : t ∈ Icc 0 T) : MemHsN 2 (δ t) := ne_memHsN_sub (hΨ2 t ht) (hΦ2 t ht)
  have hd t (ht : t ∈ Icc 0 T) : HasDerivWithinAt e (rate t) (Icc 0 T) t := by
    have hlim : Tendsto (fun u => normL2SqN ((u - t)⁻¹ • (δ u - δ t) - (Ψ' t - Φ' t)))
        (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
      have hmem : ∀ᶠ u in 𝓝[Icc 0 T \ {t}] t, u ∈ Icc 0 T :=
        Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hu.1
      have := fb_tendsto_sub (hmem.mono fun u hu =>
          (((hΨ2 u hu).memL2N.sub (hΨ2 t ht).memL2N).smul _).sub (hΨ'L2 t ht))
        (hmem.mono fun u hu =>
          (((hΦ2 u hu).memL2N.sub (hΦ2 t ht).memL2N).smul _).sub (hΦ'L2 t ht))
        (hΨd t ht) (hΦd t ht)
      refine this.congr fun u => ?_
      congr 1
      simp only [δ, smul_sub]
      abel
    have hp := hasDerivWithinAt_pairS 0 (fun u hu => (hδ2 u hu).memL2N) ht
      ((hΨ'L2 t ht).sub (hΦ'L2 t ht)) hlim
    have heq : I • (Ψ' t - Φ' t) = hamAct Vee (V t) (δ t) := by
      rw [smul_sub, hΨeq t ht, hΦeq t ht, hamAct_sub hv.summable_sq (hV.1 t ht).summable_sq
        (hΨ2 t ht).memL2N (hΦ2 t ht).memL2N]
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hp
    have hp0 (s : ℝ) : (pairS 0 (δ s) (δ s)).re = e s := by
      rw [show pairS 0 (δ s) (δ s) = innerN (δ s) (δ s) by simp [pairS, innerN], ne_inner_self]
      rfl
    change HasDerivWithinAt (fun s => (pairS 0 (δ s) (δ s)).re) _ _ _ at hr
    simpa only [hp0, Complex.reCLM_apply, direct_rate hD hv (hV.1 t ht) (hδ2 t ht) heq]
      using hr
  have hzero := ForMathlib.eq_zero_of_deriv_le_mul (C := 2*K)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => by
      have h := hk t (Ico_subset_Icc_self ht) _ (hδ2 t (Ico_subset_Icc_self ht)).memL2N
      dsimp [e, rate]
      linarith [(Complex.abs_im_le_norm (innerN (δ t) (potAct (V t) (δ t)))),
        le_abs_self (innerN (δ t) (potAct (V t) (δ t))).im])
    (fun t _ => ne_normL2SqN_nonneg (δ t)) (by simp [e, δ, hΨ0, hΦ0, normL2SqN])
  intro t ht
  apply sub_eq_zero.mp (fb_eq_zero_of_pairS (a := δ t) (hδ2 t ht).memL2N ?_)
  rw [show pairS 0 (δ t) (δ t) = innerN (δ t) (δ t) by simp [pairS, innerN], ne_inner_self]
  exact_mod_cast hzero t ht

end DFT.Continuum.Torus.TimeDependent.Density
