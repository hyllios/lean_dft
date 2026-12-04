/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.CutoffField

/-!
# Normalized ring approximations on a common interval

The density and current histories are given in position space. The input to each
projected evolution is the Fourier representation of those histories and of the
laboratory time derivative of the current. The initial state in the translating
frame can be chosen independently of the cutoff.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter ForMathlib UnitAddTorus

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

theorem Inputs.translate_zero (u : Inputs) : u.translate 0 = u := by
  have h (f : Fn 1) : translateField 0 f = f := by
    funext k
    simp [translateField, translationPhase]
  cases u
  simp [Inputs.translate, h]

/-- Restriction preserves the derivative conditions at both endpoints of the shorter interval. -/
theorem IsCutoffFlow.restrict {L S T : ℝ} {u : ℝ → Inputs}
    {φ : ℝ → ↥(b.energyProjection E hf L).range} {a d : ℝ → ℝ}
    (h : IsCutoffFlow b E hf L w u φ a d T) (hst : S ≤ T) :
    IsCutoffFlow b E hf L w u φ a d S := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hst
  exact ⟨fun t ht => (h.state t (sub ht)).mono sub,
    fun t ht => (h.circulation t (sub ht)).mono sub, fun t ht => (h.shift t (sub ht)).mono sub⟩

variable {ψ₀ : State N} {J n n' n'' : ℝ → Field} {T c : ℝ}

set_option maxHeartbeats 900000 in -- Transport the normalized projection through the range subtype.
include he in
/-- Every sufficiently large cutoff has a normalized solution from the projected
initial state. Its mixed energy and circulation obey a bound independent of the cutoff.
Both the interval and this bound are chosen before the cutoff. -/
theorem Data.cutoff_solutions (hd : Data fermionic ψ₀ J n n' n'' T c) (hw : VeeAssumption w)
    (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val) (hunit : ‖x₀‖ = 1) (a₀ : ℝ) :
    ∃ Jt : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (Jt t)) T ∧
      HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T ∧
      let u := fun t => Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t)) (mFourierCoeff (Jt t))
      ∃ B ≥ 0, (∀ t ∈ Icc 0 T, (u t).Regular c B) ∧
      ∃ τ ∈ Ioc 0 T, ∃ C ≥ 0, ∀ᶠ L : ℝ in atTop,
        let Z := ↥(b.energyProjection E hf L).range
        let p : Z := ⟨b.energyProjection E hf L x₀, x₀, rfl⟩
        ∃ z : ℝ → Z × ℝ × ℝ, z 0 = ((‖p‖⁻¹ : ℝ) • p, a₀, 0) ∧
          IsCutoffFlow b E hf L w u (fun t => (z t).1) (fun t => (z t).2.1)
            (fun t => (z t).2.2) τ ∧ ∀ t ∈ Icc 0 τ, ‖(z t).1‖ = 1 ∧
              1 + normH12Sq (z t).1.val.val + (z t).2.1^2 ≤ C := by
  obtain ⟨Jt, jt, deriv, B, hB, reg⟩ := hd.uniform_inputs
  refine ⟨Jt, jt, deriv, ?_⟩
  intro u
  have hu t (ht : t ∈ Icc 0 T) : (u t).Regular c B := by
    simpa only [Inputs.translate_zero] using reg t ht 0
  refine ⟨B, hB, hu, ?_⟩
  obtain ⟨S, hS, existsFlow⟩ := cutoff_exists b E hf he hw hd.c_pos hB hd.T_pos hu
    hd.density_reg.1 hd.current_cont jt x₀ hx a₀
  obtain ⟨Z₀, hZ₀, C, hC, bound⟩ := cutoff_common_bound b E hf he hw hd.c_pos hB x₀ hx a₀
  refine ⟨min S Z₀, ⟨lt_min hS.1 hZ₀, (min_le_left _ _).trans hS.2⟩, C, hC, ?_⟩
  have hp := ((spectralCutoff_projection b E hf).2 x₀).norm
  rw [hunit] at hp
  filter_upwards [hp.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with L hL
  intro Z p
  let y := (‖p‖⁻¹ : ℝ) • p
  obtain ⟨z, hi, f⟩ := existsFlow L hL y rfl
  have regS t (ht : t ∈ Icc 0 S) := hu t (Icc_subset_Icc_right hS.2 ht)
  have bd := bound L hL u _ _ _ S regS f (by rw [hi]; rfl) (by rw [hi])
  refine ⟨z, hi, f.restrict b E hf (min_le_left _ _), fun t ht => ⟨?_, bd t ht⟩⟩
  have eqn := f.norm_eq b E hf L he hw hd.c_pos hB regS t
    (Icc_subset_Icc_right (min_le_left _ _) ht)
  change ‖(z t).1‖ = ‖(z 0).1‖ at eqn
  rw [eqn, hi]
  change ‖(‖p‖⁻¹ : ℝ) • p‖ = 1
  have hpos : 0 < ‖p‖ := (by norm_num : (0:ℝ) < 1/2).trans hL
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

end DFT.Continuum.Torus.TimeDependent.Current.Ring
