/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.ForceBalance
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Mismatch
import DFT.Continuum.Torus.TimeDependent.Density.Spin.FieldBounds

/-!
# Density reproduction by the finite-spin nonlinear equation

## Main results

* `spin_density_reproduction` is the spin-summed analogue of Lemma 3.10. It
  uses joint exchange, the true spin current, and a shared mean-zero field.
  Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped ComplexConjugate
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The nonlinear spin correction in the common scalar potential. -/
noncomputable def spinNlsPot (V ρ' : ℝ → Fn D) (x : ℝ → (Fin N → σ) → Wf N D) :
    ℝ → Fn D := fun t => V t + ((∑ ξ, -divCurrent (x t ξ)) - ρ' t)

/-- For a strong nonlinear spin solution with mixed H¹₂ control, the compatible density
and the entire spin-summed current divergence are reproduced at every time. The correction
vanishes and every component solves the direct equation in the same elliptic field. -/
theorem spin_density_reproduction (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' V : ℝ → Fn D} {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hd : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    (x : ℝ → (Fin N → σ) → Wf N D) {f : (Fin N → σ) → Wf N D}
    {fermi : Bool} (hs : SpinExchange fermi f)
    (hx : ∀ ξ, ∃ B, ∀ t ∈ Icc 0 T, MemH12 (x t ξ) ∧ normH12Sq (x t ξ) ≤ B)
    (hV : ∀ t ∈ Icc 0 T, IsReal (V t) ∧ IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t))
    (hsol : SpinSolution v (spinNlsPot V ρ' x) f T x)
    (h0 : spinSummedDensity f = ρ 0) (hj0 : (∑ ξ, -divCurrent (f ξ)) = ρ' 0) :
    (∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t ∧ (∑ ξ, -divCurrent (x t ξ)) = ρ' t) ∧
      (∀ t ∈ Icc 0 T, spinNlsPot V ρ' x t = V t) ∧ SpinSolution v V f T x := by
  classical
  let R t := spinSummedDensity (x t)
  let J t := ∑ ξ, -divCurrent (x t ξ)
  let g t := J t - ρ' t
  let h t := R t - ρ t
  obtain ⟨hR, hJ⟩ := spin_density_current_bounds hD x hx
  have hh : BddHs 3 h T := hR.sub (hd.1.bdd.lower (by decide))
  obtain ⟨Bh,hBh⟩ := hh.lower (by decide : 2 ≤ 3)
  obtain ⟨Bg,hBg⟩ : BddHs 1 g T := hJ.sub (hd.2.2.1.bdd.lower (by decide))
  obtain ⟨Br,hBr⟩ := hR.lower (by decide : 2 ≤ 3)
  obtain ⟨A,hA,hl⟩ := du_l1_le_H2 (D := D) hD
  have hL t (ht : t ∈ Icc 0 T) : Summable (fun q => ‖R t q‖) ∧
      ∑' q, ‖R t q‖ ≤ 1 + A * Br := by
    obtain ⟨hm, hb⟩ := hl _ (hBr t ht).1
    refine ⟨hm, ?_⟩
    have hx := mul_le_mul_of_nonneg_left (hBr t ht).2 hA
    nlinarith [sq_nonneg ((∑' q, ‖R t q‖) - 1)]
  have hJr t : IsReal (J t) := by
    intro m
    simp only [J, Finset.sum_apply, Pi.neg_apply, map_sum, map_neg, isReal_divCurrent _ m]
  have hw t (ht : t ∈ Icc 0 T) : IsReal (spinNlsPot V ρ' x t) ∧ MemHs 0 (spinNlsPot V ρ' x t) := by
    have hgr := (hJr t).sub ((hd.isReal_deriv hT hr t ht).1)
    refine ⟨?_, (memHs_mono (by decide) (hV t ht).2.1).add (memHs_mono (by decide) (hBg t ht).1)⟩
    change IsReal (g t) at hgr
    intro m
    change V t (-m) + g t (-m) = conj (V t m + g t m)
    rw [(hV t ht).1 m, hgr m, map_add]
  have hx0 : x 0 = f := funext fun ξ => (hsol ξ).2.1
  obtain ⟨h4, hd₁, h2, hd₂, h0c⟩ := hd
  have hρm := hasDerivWithinAt_coeff hd₁ (fun u hu => memHs_mono (by decide) (h4.1 u hu))
  have hρ'm := hasDerivWithinAt_coeff hd₂ (fun u hu => memHs_mono (by decide) (h2.1 u hu))
  have huv := spin_density_mismatch_zero hD hT.le x (fun t ht ξ => ((hx ξ).choose_spec t ht).1)
    h g V (spin_field_bounded hD hv hc ⟨h4, hd₁, h2, hd₂, h0c⟩ hp x hx
      fun t ht => (hV t ht).2) hh
    (fun t ht => ⟨hBh t ht, hBg t ht, hL t ht⟩)
    (by simp [h, R, hx0, h0]) (by dsimp only [g,J]; rw [hx0,hj0,sub_self])
  have hz := huv (fun m t ht => by
      convert (hsol.continuity hD hv hw m ht).sub (hρm m t ht) using 1
      simp only [g,J,Pi.sub_apply,Finset.sum_apply,Pi.neg_apply])
    (fun m t ht => by
      have fb := (hsol.force_balance_L2 hD hv hw hs m ht).sub (hρ'm m t ht)
      have hmR := memHs_mono (by decide : 1 ≤ 2) (hBr t ht).1
      have hmρ := memHs_mono (by decide : 1 ≤ 4) (h4.1 t ht)
      have hmV := memHs_mono (by decide : 0 ≤ 2) (hV t ht).2.1
      have hmG := memHs_mono (by decide : 0 ≤ 1) (hBg t ht).1
      have hk := congrFun (kAct_sub_left hmR hmρ hmV).symm m
      have hk' := congrFun (kAct_add_right hmR hmV hmG) m
      have he := (hV t ht).2.2.2 m
      change kAct (R t) (V t + g t) m = _ at hk'
      change kAct (R t - ρ t) (V t) m = _ at hk
      simp only [Pi.add_apply, Pi.sub_apply, spinSummedQ, Finset.sum_apply] at hk hk' he
      convert fb using 1
      · funext s; simp only [g,J,Pi.sub_apply,Finset.sum_apply,Pi.neg_apply]
      · change -bilap (R t - ρ t) m - 2*kAct (R t - ρ t) (V t) m - 2*kAct (R t) (g t) m =
          -bilap (R t) m - 2*kAct (R t) (V t + g t) m + _ - ρ'' t m
        rw [hk,hk']
        simp only [bilap, Pi.sub_apply] at he ⊢
        linear_combination he)
  have he t (ht : t ∈ Icc 0 T) : spinNlsPot V ρ' x t = V t := by
    change V t + g t = _
    rw [(hz t ht).2, add_zero]
  exact ⟨fun t ht => ⟨sub_eq_zero.mp (hz t ht).1, sub_eq_zero.mp (hz t ht).2⟩,
    he, fun ξ => (hsol ξ).congr he⟩

end DFT.Continuum.Torus.TimeDependent.Density
