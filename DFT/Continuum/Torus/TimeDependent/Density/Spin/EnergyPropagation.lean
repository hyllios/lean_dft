/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Main

/-!
# Propagation of the finite sum of regularized energies

The derivative of the spin trace has a uniform bound from the mixed
commutator. Grönwall and coercivity upgrade each component of the spinor.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ] {v : Fn D}

private theorem trace_gronwall {T A C E0 : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hA : 0 ≤ A)
    {E d : ℝ → ℝ → ℝ} (hE : ∀ M ≥ 0, ∀ t ∈ Icc 0 T, 0 ≤ E M t)
    (h0 : ∀ M ≥ 0, E M 0 ≤ E0)
    (hd : ∀ M ≥ 0, ∀ t ∈ Icc 0 T, HasDerivWithinAt (E M) (d M t) (Icc 0 T) t)
    (hbound : ∀ M ≥ 0, ∀ t ∈ Icc 0 T, |d M t| ≤ A + C * E M t) :
    ∃ B L : ℝ, (∀ M ≥ 0, ∀ t ∈ Icc 0 T, E M t ≤ B) ∧
      ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |E M t - E M s| ≤ L * |t-s| := by
  let B := (E0+1) * Real.exp ((A+C)*T)
  have bp : 0 ≤ E0+1 := by linarith [(hE 0 le_rfl 0 ⟨le_rfl,hT⟩).trans (h0 0 le_rfl)]
  have hb (M : ℝ) (hM : 0 ≤ M) t (ht : t ∈ Icc 0 T) : E M t ≤ B := by
    have hc : ContinuousOn (E M) (Icc 0 T) := fun u hu => (hd M hM u hu).continuousWithinAt
    have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun u => E M u + 1)
      (f' := d M) (δ := E0 + 1) (K := A+C) (ε := 0) (a := 0) (b := T)
      (hc.add continuousOn_const) (fun u hu r hr =>
        (((hd M hM u (Ico_subset_Icc_self hu)).add_const 1).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc hu.1 le_rfl))).liminf_right_slope_le hr)
      (by linarith [h0 M hM]) (fun u hu => by
        have hu' := Ico_subset_Icc_self hu
        have h := (le_abs_self _).trans (hbound M hM u hu')
        simp only [add_zero]
        nlinarith [mul_nonneg hA (hE M hM u hu')]) t ht
    rw [gronwallBound_ε0, sub_zero] at hg
    have expb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (add_nonneg hA hC))
    dsimp only [B]
    linarith [hg.trans (mul_le_mul_of_nonneg_left expb bp)]
  refine ⟨B, A+C*B, hb, fun M hM s hs t ht => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := A+C*B) (hd M hM)
    (fun u hu => by simpa only [Real.norm_eq_abs] using
      (hbound M hM u hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hb M hM u hu) hC) A))
    (convex_Icc 0 T) hs ht
  simpa only [Real.norm_eq_abs] using h

/-- A uniform traced commutator bound yields the H¹₂ bound of each component
and a uniform-in-cutoff Lipschitz estimate for their total shifted energy. -/
theorem spin_energy_propagation {T : ℝ} {f : (Fin N → σ) → Wf N D}
    {x : ℝ → (Fin N → σ) → Wf N D} {W : ℝ → Fn D}
    (hD : D ≤ 3) (hv : VeeAssumption v) (hT : 0 ≤ T)
    (hx : ∀ i, IsSolution v W (f i) T (fun t => x t i))
    (hW : ∀ t ∈ Icc 0 T, MemHs 2 (W t)) (hf : ∀ i, MemH12 (f i))
    (hrate : ∀ K ≥ 0, ∃ A ≥ 0, ∃ C ≥ 0, ∀ M ≥ 0, ∀ t ∈ Icc 0 T,
      |∑ i, rgD v K M (W t) (x t i)| ≤ A + C * ∑ i, rgEbar M (x t i)) :
    ∃ K ≥ 0, ∃ B L : ℝ, (∀ t ∈ Icc 0 T, ∀ i, MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B) ∧
      ∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∑ i, rgEM v K M (x t i)) - (∑ i, rgEM v K M (x s i))| ≤ L * |t-s| := by
  classical
  obtain ⟨K,hK,hQ⟩ := rg_Qf_bounds (N := N) hv
  obtain ⟨A,hA,C,hC,hd⟩ := hrate K hK
  let E M t := ∑ i, rgEM v K M (x t i)
  have h2 t ht i := (hx i).1.1 t ht
  have hcomp (M t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N → σ) :
      rgEbar M (x t i) / 2 ≤ rgEM v K M (x t i) ∧
      rgEM v K M (x t i) ≤ (2 + K + K) * rgEbar M (x t i) := by
    have h1 := hQ K le_rfl (x t i) (ne_memHsN_one (h2 t ht i)).1
    have h2' := hQ K le_rfl _ (ne_memHsN_one (rg_memHsN_rgMul_b 2 M (h2 t ht i))).1
    rw [rg_EM_eq hv K M (h2 t ht i), rgEbar]
    constructor <;> linarith
  have nn (M t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N → σ) : 0 ≤ rgEM v K M (x t i) :=
    (div_nonneg (rg_rgEbar_nonneg M _) zero_le_two).trans (hcomp M t ht i).1
  obtain ⟨B,L,hbound,hlip⟩ := trace_gronwall (E := E) (d := fun M t => ∑ i, rgD v K M (W t) (x t i))
    hT (show 0 ≤ 2*C by positivity) hA
    (fun M _ t ht => Finset.sum_nonneg fun i _ => nn M t ht i)
    (E0 := (2+K+K) * ∑ i, normH12Sq (f i)) (fun M _ => by
      dsimp only [E]; rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have ht : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
      have hxi : x 0 i = f i := (hx i).2.1
      have hinit : MemH12 (x 0 i) := hxi.symm ▸ hf i
      have hb := rg_rgEbar_le_H12 (Ψ := x 0 i) M (ne_memHsN_one (h2 0 ht i)).1 hinit
      rw [hxi] at hb
      exact (hcomp M 0 ht i).2.trans (mul_le_mul_of_nonneg_left (by simpa [hxi] using hb)
        (by positivity))) (fun M _ t ht => HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun i _ => (rg_EM_deriv hv hD K M (hx i) hW).2 t ht)) (fun M hM t ht => by
        have h : (∑ i, rgEbar M (x t i)) ≤ 2 * E M t := by
          dsimp only [E]; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => by linarith [(hcomp M t ht i).1]
        exact (hd M hM t ht).trans (by nlinarith [mul_le_mul_of_nonneg_left h hC]))
  refine ⟨K,hK,2*B,L,fun t ht i => ?_,hlip⟩
  apply rg_H12_of_rgEbar (ne_memHsN_one (h2 t ht i)).1
  intro M hM
  have h := (Finset.single_le_sum (f := fun i => rgEM v K M (x t i))
    (fun i _ => nn M t ht i) (Finset.mem_univ i)).trans (hbound M hM t ht)
  linarith [(hcomp M t ht i).1]

end DFT.Continuum.Torus.TimeDependent.Density
