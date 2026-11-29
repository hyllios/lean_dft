/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.IntegratedEnergy

/-!
# A local dissipative bound from control on a fixed energy sublevel

## Main results

* `ForMathlib.local_energy_barrier` gives a single interval of bounded energy
  and integrated dissipation for all curves with the same local rate bounds.
-/

namespace ForMathlib

open Set MeasureTheory Filter

/-- The derivative estimate is required only while the energy belongs to
the sublevel `Z ≤ z+1`. Constants precede the time curves. -/
theorem local_energy_barrier {T z C : ℝ} (hT : 0 < T) (hz : 0 ≤ z) (hC : 0 ≤ C) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∀ Z d J : ℝ → ℝ, Z 0 ≤ z →
    (∀ t ∈ Icc 0 T, 0 ≤ Z t ∧ 0 ≤ J t ∧ HasDerivWithinAt Z (d t) (Icc 0 T) t) →
    (∀ t ∈ Icc 0 T, Z t ≤ z+1 → d t + J t / 2 ≤ C) →
    (∀ t ∈ Icc 0 τ, Z t ≤ z+1) ∧
    (IntervalIntegrable J volume 0 τ → (∫ t in (0 : ℝ)..τ, J t) ≤ B) := by
  let τ := min T (1/(C+1))
  have ha : 0 < C+1 := by linarith
  have ht : 0 < τ := lt_min hT (one_div_pos.mpr ha)
  have hτ : τ ≤ T := min_le_left _ _
  have hτ' : τ ≤ 1/(C+1) := min_le_right _ _
  have hle : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ
  refine ⟨τ,⟨ht,hτ⟩,2*(z+C*T),by positivity, ?_⟩
  intro Z d J h0 hZ hd
  have hcont : ContinuousOn Z (Icc 0 τ) := fun t h =>
    ((hZ t (hle h)).2.2.mono hle).continuousWithinAt
  have hright t (ht' : t ∈ Ico 0 τ) : HasDerivWithinAt Z (d t) (Ici t) t :=
    ((hZ t (hle (Ico_subset_Icc_self ht'))).2.2.mono hle).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht'.2) (Icc_subset_Icc_left ht'.1))
  have hfence t (hs : t ∈ Icc 0 τ) : z+(C+1)*t ≤ z+1 := by
    have h : t*(C+1) ≤ 1 := (le_div_iff₀ ha).mp (hs.2.trans hτ')
    linarith
  have hbar := image_le_of_deriv_right_lt_deriv_boundary hcont hright
    (B := fun t => z+(C+1)*t) (B' := fun _ => C+1) (by simpa using h0)
    (fun t => by simpa using (((hasDerivAt_id t).const_mul (C+1)).const_add z))
    (fun s hs he => by
      have hsτ := Ico_subset_Icc_self hs
      have h := hd s (hle hsτ) (he.le.trans (hfence s hsτ))
      linarith [(hZ s (hle (Ico_subset_Icc_self hs))).2.1])
  have hb t (hs : t ∈ Icc 0 τ) := (hbar hs).trans (hfence t hs)
  refine ⟨hb,fun hi => ?_⟩
  have hi' := (intervalIntegrable_const (a := 0) (b := τ) (c := C) (μ := volume)).sub
    (hi.const_mul (1/2))
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.le hcont
    (fun t hs => (hright t ⟨hs.1.le,hs.2⟩).mono Ioi_subset_Ici_self)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mp hi') (fun t hs => by
      have h := hd t (hle (Ioo_subset_Icc_self hs)) (hb t (Ioo_subset_Icc_self hs))
      change d t ≤ C - (1/2)*J t
      linarith)
  change Z τ - Z 0 ≤ ∫ t in (0 : ℝ)..τ, C-(1/2)*J t at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul] at h
  simp only [sub_zero,smul_eq_mul] at h
  linarith [(hZ τ ⟨ht.le,hτ⟩).1,mul_le_mul_of_nonneg_right hτ hC]

end ForMathlib
