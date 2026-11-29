/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.DirectPerturbation
import ForMathlib.Analysis.ODE.InteractionEvolution

/-!
# Direct Schrödinger evolution for a prescribed potential

## Main results

The solution of the linear direct problem satisfies Duhamel's formula and belongs to the
strong solution class on the entire interval. The statement is (statement pending approval).
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter Topology MeasureTheory
open scoped lp NNReal

variable {N D : ℕ} [NeZero N] {Vee : Fn D}

local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

omit [NeZero N] in
private theorem direct_derivative {T : ℝ} (ψ g : ℝ → X)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (g t) (Icc 0 T) t)
    (hc : ContinuousOn g (Icc 0 T)) :
    HasDerivL2N (fun t => ψ t) (fun t => g t) T ∧ ContL2N (fun t => g t) T := by
  have hm (z : X) : MemL2N z := by
    simpa [MemL2N] using (memℓp_gen_iff (by norm_num) |>.mp z.prop)
  have hn (z : X) : normL2SqN z = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z).symm
  refine ⟨⟨fun t _ => hm (g t), fun t ht => ?_⟩, ⟨fun t _ => hm (g t), fun t ht => ?_⟩⟩
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht))).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (slope ψ t r - g t)).symm
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (g r - g t)).symm

/-- Duhamel existence on the full coefficient space, for every H² initial state. -/
theorem direct_duhamel_exists (hD : D ≤ 3) (hv : VeeAssumption Vee) {a : ℝ}
    {R : X →L[ℂ] X} {U : ℝ → X ≃ₗᵢ[ℂ] X} (d : FullHamiltonianData Vee a R U)
    {T : ℝ} (hT : 0 ≤ T) {V : ℝ → Fn D} (hV : ContHs 2 V T)
    (x₀ : X) (hx : MemHsN 2 x₀) :
    ∃ ψ F : ℝ → X, IsSolution Vee V x₀ T (fun t => (ψ t : Wf N D)) ∧
      ContinuousOn F (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ⇑(F t) = potAct (V t) (ψ t)) ∧
      ∀ t ∈ Icc 0 T, ψ t = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t - s) (F s) := by
  obtain ⟨_, _, hkb⟩ := rg_hamK_bound (N := N) hv a
  have h0m : Memℓp (hamK Vee a x₀) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using (hkb _ hx).1
  let z₀ : X := ⟨hamK Vee a x₀, h0m⟩
  have hR₀ : R z₀ = x₀ := d.unique x₀ z₀ hx rfl
  obtain ⟨B, K, hcB, hLip, hB₀, hact⟩ := direct_graph_perturbation hD hv d hV
  obtain ⟨z, _, hcz, hzm⟩ := ForMathlib.exists_interaction_evolution U d.zero d.add d.continuous
    hT B hcB hLip hB₀ z₀
  let ψ (s : ℝ) := R (z s)
  let G (s : ℝ) := B s (z s)
  let F (s : ℝ) := R (G s)
  let H (s : ℝ) := z s - (a : ℂ) • ψ s
  have hG : ContinuousOn G (Icc 0 T) :=
    hcB.comp (continuousOn_id.prodMk hcz) fun _ hs => ⟨hs, trivial⟩
  have hF : ContinuousOn F (Icc 0 T) := R.continuous.comp_continuousOn hG
  have hψc : ContinuousOn ψ (Icc 0 T) := R.continuous.comp_continuousOn hcz
  have hH : ContinuousOn H (Icc 0 T) := hcz.sub (hψc.const_smul (a : ℂ))
  have hΦ : ContHsN 2 (fun s => ψ s) T := by
    refine ⟨fun t _ => (d.inverse (z t)).1, fun t ht => ?_⟩
    have h := ((tendsto_iff_norm_sub_tendsto_zero.mp (hcz t ht)).pow 2).const_mul 4
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    apply squeeze_zero (fun _ => ne_normHsSqN_nonneg _ _) _ h
    intro s
    have hb := (d.inverse (z s - z t)).2.1
    rw [map_sub] at hb
    exact hb
  have hmild (t : ℝ) (ht : t ∈ Icc 0 T) :
      ψ t = U t x₀ - I • ∫ s in (0 : ℝ)..t, U (t - s) (F s) := by
    have hker : ContinuousOn (fun s => U (t - s) (G s)) (Icc 0 t) := by
      have hpair : ContinuousOn (fun s => (t - s, G s)) (Icc 0 t) :=
        (continuous_const.sub continuous_id).continuousOn.prodMk
          (hG.mono (Icc_subset_Icc le_rfl ht.2))
      exact d.continuous.comp_continuousOn hpair
    have hi := R.intervalIntegral_comp_comm (hker.intervalIntegrable_of_Icc (μ := volume) ht.1)
    have hz' : z t = U t z₀ - I • ∫ s in (0 : ℝ)..t, U (t - s) (G s) := hzm t ht
    change R (z t) = _
    rw [hz', map_sub, map_smul, ← hi, ← d.commute, hR₀]
    congr 2
    exact intervalIntegral.integral_congr fun s _ => (d.commute (t - s) (G s)).symm
  have hFv (t : ℝ) (ht : t ∈ Icc 0 T) : ⇑(F t) = potAct (V t) (ψ t) := hact t ht (z t)
  obtain ⟨h0, hd⟩ := (ForMathlib.unitary_duhamel_iff U d.zero d.add d.continuous hT x₀ ψ H F hF
    (fun t _ r => d.generator (z t) r)).2 hmild
  let g (t : ℝ) := -I • (H t + F t)
  obtain ⟨hder, hcont⟩ := direct_derivative ψ g hd ((hH.add hF).const_smul (-I))
  refine ⟨ψ, F, ⟨hΦ, congrArg (fun z : X => (z : Wf N D)) h0, (fun t => g t), hder, hcont,
    fun t ht => ?_⟩, hF, hFv, hmild⟩
  change I • (-I • (((z t : Wf N D) - (a : ℂ) • (ψ t : Wf N D)) + (F t : Wf N D))) =
    hamAct Vee (V t) (ψ t)
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, hFv t ht, rg_hamAct_eq Vee (V t) a]
  rw [show hamK Vee a (ψ t) = z t from (d.inverse (z t)).2.2]

end DFT.Continuum.Torus.TDDFT
