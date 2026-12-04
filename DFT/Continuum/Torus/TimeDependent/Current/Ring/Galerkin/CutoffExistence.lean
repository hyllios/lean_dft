/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.UniformControl

/-!
# Continuation of the coupled ring cutoff equations

The energy bounds control the circulation, conservation controls the Hilbert norm
of the state, and integrating the circulation controls the coordinate shift. These
three estimates give a common continuation interval for the coupled ODE once its
finite-dimensional vector field satisfies the Picard hypotheses.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Metric ForMathlib

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)

local notation3 "X" => ↥(b.energyProjection E hf L).range
local notation3 "P" => X × ℝ × ℝ

/-- The projected evolution in moving coordinates as a single real ODE. -/
noncomputable def cutoffField (u : Inputs) (w : Fn 1) (p : P) : P :=
  let z := u.translate p.2.2
  (spectralLin b E hf L w (z.scalar w p.2.1 p.1.val.val) p.1,
    z.rate w p.2.1 p.1.val.val, -2*p.2.1)

theorem cutoffFlow_of_deriv {S : ℝ} {u : ℝ → Inputs} {z : ℝ → P}
    (hz : ∀ t ∈ Icc 0 S, HasDerivWithinAt z (cutoffField b E hf L (u t) w (z t)) (Icc 0 S) t) :
    IsCutoffFlow b E hf L w u (fun t => (z t).1) (fun t => (z t).2.1) (fun t => (z t).2.2) S :=
  ⟨fun t ht => (hz t ht).fst, fun t ht => (hz t ht).snd.fst, fun t ht => (hz t ht).snd.snd⟩

variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

set_option maxHeartbeats 800000 in -- Elaborate the real product of nested spectral range subtypes.
include he in
/-- Continuation through a time chosen before the projection. The local vector-field
conditions concern the explicit Galerkin right hand side on the finite cutoff space. -/
theorem cutoff_exists_of_picard (hw : VeeAssumption w) {c B T : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hT : 0 < T) (u : ℝ → Inputs) (hu : ∀ t ∈ Icc 0 T, (u t).Regular c B)
    (x₀ : exchangeSector N 1 fermionic) (h₀ : MemH12 x₀.val) (a₀ : ℝ) :
    ∃ τ ∈ Ioc 0 T, ∀ L : ℝ, 1/2 < ‖b.energyProjection E hf L x₀‖ →
      let Z := ↥(b.energyProjection E hf L).range
      let F := fun t => cutoffField b E hf L (u t) w
      ∀ y : Z, ⇑y.val.val = (‖b.energyProjection E hf L x₀‖⁻¹ : ℝ) •
        (⇑(b.energyProjection E hf L x₀).val : Wf N 1) →
      (∀ R : ℝ, ∃ K : NNReal, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) (closedBall 0 R)) →
      (∀ x, ContinuousOn (fun t => F t x) (Icc 0 T)) →
      ∃ z : ℝ → Z × ℝ × ℝ, z 0 = (y, a₀, 0) ∧
        ∀ t ∈ Icc 0 τ, HasDerivWithinAt z (F t (z t)) (Icc 0 τ) t := by
  obtain ⟨τ, hτ, C, hC, est⟩ := cutoff_common_bound b E hf he hw hc hB x₀ h₀ a₀
  let S := min T τ
  have hs : 0 < S := lt_min hT hτ
  have hST : S ≤ T := min_le_left _ _
  have hSτ : S ≤ τ := min_le_right _ _
  refine ⟨S, ⟨hs, hST⟩, ?_⟩
  intro L hp Z F y hy lip cont
  let R := max ‖y‖ (max (Real.sqrt C) (2*Real.sqrt C*S))
  have hR : 0 ≤ R := (norm_nonneg y).trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := lip (R+1)
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont 0)
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  let z₀ : Z × ℝ × ℝ := (y, a₀, 0)
  have lin t (ht : t ∈ Icc 0 S) (x : Z × ℝ × ℝ) (hx : x ∈ closedBall 0 (R+1)) :
      ‖F t x‖ ≤ K * (R+1) + M := by
    have h0 : (0 : Z × ℝ × ℝ) ∈ closedBall 0 (R+1) := mem_closedBall_self (by linarith)
    have h := (hK t (sub ht)).dist_le_mul x hx 0 h0
    simp only [dist_eq_norm, sub_zero] at h
    have hnorm := norm_add_le (F t x - F t 0) (F t 0)
    rw [sub_add_cancel] at hnorm
    exact hnorm.trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hx) K.coe_nonneg)) (hm t (sub ht)))
  let : FiniteDimensional ℂ Z := ((spectralCutoff_projection b E hf).1 L).2
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have ex := exists_unique_of_apriori_bound (F := F) (R := R) hs.le
    (fun t ht => hK t (sub ht)) lin (fun x _ => (cont x).mono sub) z₀
  suffices h : ∀ {r : ℝ}, 0 ≤ r → r ≤ S → ∀ {z : ℝ → Z × ℝ × ℝ}, z 0 = z₀ →
      (∀ t ∈ Icc 0 r, HasDerivWithinAt z (F t (z t)) (Icc 0 r) t) →
      ∀ t ∈ Icc 0 r, ‖z t‖ ≤ R by
    obtain ⟨z, hz, hd, _⟩ := ex h
    exact ⟨z, hz, hd⟩
  intro r hr hrs z hz hd t ht
  have reg s (hs : s ∈ Icc 0 r) := hu s (Icc_subset_Icc_right (hrs.trans hST) hs)
  have flow := cutoffFlow_of_deriv b E hf L hd
  have hnorm := flow.norm_eq b E hf L he hw hc hB reg t ht
  have hC' := est L hp u _ _ _ r reg flow (by rw [hz]; exact hy) (by rw [hz])
  rw [min_eq_left (hrs.trans hSτ)] at hC'
  obtain ⟨_, _, domain⟩ := spectral_current_control b E hf L he (by decide) hw
  have ac s (hs : s ∈ Icc 0 r) : |(z s).2.1| ≤ Real.sqrt C := by
    apply Real.abs_le_sqrt
    have e := hC' s hs
    change 1 + normH12Sq (z s).1.val.val + (z s).2.1^2 ≤ C at e
    linarith [normH12Sq_nonneg' (domain (z s).1).2.1]
  have dc := norm_image_sub_le_of_norm_deriv_le_segment' flow.shift (C := 2*Real.sqrt C)
    (fun s hs => by simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (ac s (Ico_subset_Icc_self hs)) zero_le_two) t ht
  change ‖(z t).2.2 - (z 0).2.2‖ ≤ _ at dc
  change ‖(z t).1‖ = ‖(z 0).1‖ at hnorm
  rw [hz] at dc hnorm
  simp only [z₀, sub_zero] at dc hnorm
  exact max_le (hnorm.trans_le (le_max_left _ _)) (max_le
    ((ac t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((dc.trans (mul_le_mul_of_nonneg_left (ht.2.trans hrs) (by positivity))).trans
      ((le_max_right _ _).trans (le_max_right _ _))))

end DFT.Continuum.Torus.TimeDependent.Current.Ring
