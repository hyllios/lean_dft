/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Main

/-!
# Strong continuity from the total spin energy

The interaction terms are continuous in L² along H¹-bounded curves. Subtracting
these terms from the total energy gives continuity of the total squared H¹₂
norm. Radon–Riesz on the direct sum then gives strong continuity of every
component, including at the endpoints.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology

variable {D N : ℕ} [NeZero N] {v : Fn D}

private noncomputable def formCorrection (v : Fn D) (K : ℝ) (u : Wf N D) :=
  -(innerN u (veeAct v u)).re + (1-K) * normL2SqN u

private theorem correct_cont (hv : VeeAssumption v) (K : ℝ) {T B : ℝ}
    {z : ℝ → Wf N D} (hc : ContL2N z T)
    (hb : ∀ t ∈ Icc 0 T, MemHsN 1 (z t) ∧ normHsSqN 1 (z t) ≤ B) :
    ContinuousOn (fun t => formCorrection v K (z t)) (Icc 0 T) := by
  obtain ⟨Cv,hC,hv'⟩ := ne_veeAct_bound (N := N) hv
  intro t ht
  have hin : ∀ᶠ u in 𝓝[Icc 0 T] t, u ∈ Icc 0 T := self_mem_nhdsWithin
  have hsq : Tendsto (fun u => √(normL2SqN (z u - z t))) (𝓝[Icc 0 T] t) (𝓝 0) :=
    by simpa using (hc.2 t ht).sqrt
  have hV t (ht : t ∈ Icc 0 T) :
      √(normL2SqN (veeAct v (z t))) ≤ √(Cv * B) :=
    Real.sqrt_le_sqrt ((hv' _ (hb t ht).1).2.trans (mul_le_mul_of_nonneg_left (hb t ht).2 hC))
  have hInt : Tendsto (fun u => (innerN (z u) (veeAct v (z u))).re) (𝓝[Icc 0 T] t)
      (𝓝 (innerN (z t) (veeAct v (z t))).re) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using hsq.mul_const (2 * √(Cv * B)))
    filter_upwards [hin] with u hu
    rw [Real.norm_eq_abs]
    exact (rg_vee_diff hv (hb u hu).1 (hb t ht).1).trans
      (mul_le_mul_of_nonneg_left (by linarith [hV u hu,hV t ht]) (Real.sqrt_nonneg _))
  have hL2 t (ht : t ∈ Icc 0 T) : normL2SqN (z t) ≤ B := by
    have h := (ne_parts_H1 (hb t ht).1).2.1
    simpa only [totNormSq,ne_totWeight_zero,one_mul,normL2SqN] using h.trans (hb t ht).2
  have hnorm : Tendsto (fun u => normL2SqN (z u)) (𝓝[Icc 0 T] t) (𝓝 (normL2SqN (z t))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [zero_mul] using hsq.mul_const (√(4*B)))
    filter_upwards [hin] with u hu
    have h := rg_sq_diff (fun _ : Fin N → Mom D => zero_le_one) (X := z u) (Y := z t)
      ((hc.1 u hu).congr fun _ => (one_mul _).symm) ((hc.1 t ht).congr fun _ => (one_mul _).symm)
    simp only [one_mul] at h
    rw [Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    change 2 * normL2SqN (z u) + 2 * normL2SqN (z t) ≤ 4*B
    linarith [hL2 u hu,hL2 t ht]
  exact hInt.neg.add (hnorm.const_mul (1-K))

omit [NeZero N] in
private theorem momentum_l2 {T : ℝ} {z : ℝ → Wf N D} (hc : ContHsN 2 z T) :
    ContL2N (fun t => rgMul rgP2 (z t)) T := by
  refine ⟨fun t ht => (rg_P2_L2 (hc.1 t ht)).1, fun t ht => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) ?_
    (by simpa using (hc.2 t ht).const_mul ((N : ℝ) ^ 2))
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← rgMul_sub]
  exact (rg_P2_L2 (ne_memHsN_sub (hc.1 u hu) (hc.1 t ht))).2

omit [NeZero N] in
private theorem base_l2 {T : ℝ} {z : ℝ → Wf N D} (hc : ContHsN 2 z T) : ContL2N z T := by
  refine ⟨fun t ht => (hc.1 t ht).memL2N, fun t ht => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) ?_ (hc.2 t ht)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact ne_normL2SqN_le_H2 (ne_memHsN_sub (hc.1 u hu) (hc.1 t ht))

private theorem cutoff_limit (hv : VeeAssumption v) {K : ℝ} (hK : 0 ≤ K)
    {a : Wf N D} (h2 : MemHsN 2 a) (h12 : MemH12 a) :
    Tendsto (fun n : ℕ => rgEM v K n a) atTop (𝓝 (energyTwo v K a)) := by
  have h := rg_Qf_tendsto hv hK (Eventually.of_forall fun n : ℕ =>
    (ne_memHsN_one (rg_memHsN_rgMul_b 2 n h2)).1) (rg_normH12Sq_eq h12).2.1 (rg_bM_tendsto h12)
  simp_rw [rg_EM_eq hv K _ h2]
  exact h.const_add (rgQf v K a)

omit [NeZero N] in
private theorem component_mode {T : ℝ} {z : ℝ → Wf N D} (hc : ContL2N z T)
    (p : Fin N → Mom D) : ContinuousOn (fun t => z t p) (Icc 0 T) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using (hc.2 t ht).sqrt)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Real.le_sqrt_of_sq_le (((hc.1 u hu).sub (hc.1 t ht)).le_tsum p (fun _ _ => sq_nonneg _))

variable {σ : Type*} [Fintype σ]

/-- A uniform Lipschitz bound on the sum of cutoff energies descends to the
true shifted energy. It gives strong H¹₂ continuity in every spin component. -/
theorem spin_contH12_of_total_energy (hv : VeeAssumption v) {K B L T : ℝ} (hK : 0 ≤ K)
    {x : ℝ → (Fin N → σ) → Wf N D} (hc : ∀ i, ContHsN 2 (fun t => x t i) T)
    (hb : ∀ t ∈ Icc 0 T, ∀ i, MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B)
    (hl : ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |(∑ i, rgEM v K M (x t i)) - (∑ i, rgEM v K M (x s i))| ≤ L * |t-s|) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |(∑ i, energyTwo v K (x t i)) - (∑ i, energyTwo v K (x s i))| ≤ L * |t-s|) ∧
      ∀ i, ContH12 (fun t => x t i) T := by
  classical
  let E t := ∑ i, energyTwo v K (x t i)
  let H t := ∑ i, normH12Sq (x t i)
  have hlim t (ht : t ∈ Icc 0 T) : Tendsto (fun n : ℕ => ∑ i, rgEM v K n (x t i)) atTop (𝓝 (E t)) :=
    tendsto_finsetSum Finset.univ fun i _ => cutoff_limit hv hK ((hc i).1 t ht) (hb t ht i).1
  have lip s hs t ht : |E t - E s| ≤ L * |t-s| :=
    le_of_tendsto (((hlim t ht).sub (hlim s hs)).abs) (Eventually.of_forall fun n => hl n (Nat.cast_nonneg _) s hs t ht)
  have hE : ContinuousOn E (Icc 0 T) := by
    intro t ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by
      have h := (((continuous_sub_right t).continuousWithinAt : ContinuousWithinAt (fun u : ℝ => u-t)
        (Icc 0 T) t).tendsto.abs.const_mul L)
      simpa using h)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (Real.norm_eq_abs _).le.trans (lip t ht u hu)
  have hparts t (ht : t ∈ Icc 0 T) i := rg_normH12Sq_eq (hb t ht i).1
  have corr (i : Fin N → σ) : ContinuousOn (fun t => formCorrection v K (x t i) +
      formCorrection v K (rgMul rgP2 (x t i))) (Icc 0 T) := by
    apply ContinuousOn.add
    · apply correct_cont hv K (B := B) (base_l2 (hc i))
      intro t ht
      refine ⟨(hparts t ht i).1, ?_⟩
      linarith [(hparts t ht i).2.2, (hb t ht i).2, ne_normHsSqN_nonneg 1 (rgMul rgP2 (x t i))]
    · apply correct_cont hv K (B := B) (momentum_l2 (hc i))
      intro t ht
      refine ⟨(hparts t ht i).2.1, ?_⟩
      linarith [(hparts t ht i).2.2, (hb t ht i).2, ne_normHsSqN_nonneg 1 (x t i)]
  have hH : ContinuousOn H (Icc 0 T) := by
    apply (hE.add (continuousOn_finsetSum Finset.univ (fun i _ => corr i))).congr
    intro t ht
    dsimp only [E,H,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hparts t ht i).2.2, rg_n1_eq_Qf (Vee := v) K (hparts t ht i).1,
      rg_n1_eq_Qf (Vee := v) K (hparts t ht i).2.1]
    change _ = (rgQf v K (x t i) + rgQf v K (rgMul rgP2 (x t i))) + _
    dsimp only [formCorrection]
    ring
  refine ⟨lip, fun i => ⟨fun t ht => (hb t ht i).1, fun t ht => ?_⟩⟩
  let w (p : (Fin N → σ) × (Fin N → Mom D)) :=
    (1 + kSq (totalMom p.2) ^ 2) * (1 + kSqN p.2)
  let X t (p : (Fin N → σ) × (Fin N → Mom D)) := x t p.1 p.2
  have hw p : 0 ≤ w p := by dsimp [w]; positivity [kSqN_nonneg p.2]
  have sum_form (a : (Fin N → σ) → Wf N D) (ha : ∀ i, MemH12 (a i)) :
      Summable (fun p => w p * ‖a p.1 p.2‖ ^ 2) ∧
        (∑' p, w p * ‖a p.1 p.2‖ ^ 2) = ∑ i, normH12Sq (a i) := by
    have hm : Summable (fun p => w p * ‖a p.1 p.2‖ ^ 2) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (hw p) (sq_nonneg _))).2 ⟨ha, (hasSum_fintype _).summable⟩
    exact ⟨hm, hm.tsum_prod.trans (tsum_fintype _)⟩
  have hm u (hu : u ∈ Icc 0 T) := sum_form (x u) (fun j => (hb u hu j).1)
  have hin : ∀ᶠ u in 𝓝[Icc 0 T] t, u ∈ Icc 0 T := self_mem_nhdsWithin
  have hnorm : Tendsto (fun u => ∑' p, w p * ‖X u p‖ ^ 2) (𝓝[Icc 0 T] t)
      (𝓝 (∑' p, w p * ‖X t p‖ ^ 2)) := by
    rw [(hm t ht).2]
    exact (hH t ht).congr' (hin.mono fun u hu => (hm u hu).2.symm)
  have hR := rg_radon_riesz hw (x := X) (x₀ := X t) (hin.mono fun u hu => (hm u hu).1)
    (hm t ht).1 (fun p => component_mode (base_l2 (hc p.1)) p.2 t ht) hnorm
  refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg (fun p =>
    mul_nonneg (hw (i,p)) (sq_nonneg _))) ?_ hR
  filter_upwards [hin] with u hu
  have hd j := ((hb u hu j).1).sub (hb t ht j).1
  change _ ≤ ∑' p, w p * ‖(x u p.1 - x t p.1) p.2‖ ^ 2
  rw [(sum_form (fun j => x u j - x t j) hd).2]
  exact Finset.single_le_sum (f := fun j => normH12Sq (x u j - x t j))
    (fun j _ => normH12Sq_nonneg' (hd j)) (Finset.mem_univ i)

end DFT.Continuum.Torus.TimeDependent.Density
