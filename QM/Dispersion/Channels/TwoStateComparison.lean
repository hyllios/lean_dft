/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.MinMaxShift

/-!
# Lower comparison with a pair of approximate eigenvectors
-/

namespace QM.Dispersion
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : Submodule ℂ H} (A : V →ₗ[ℂ] H)
private noncomputable abbrev trialForm (x : V) : ℝ := (inner ℂ (x:H) (A x)).re
local notation "q" => trialForm A

private lemma form_split (hs : ∀ u v : V, inner ℂ (A u) (v:H) = inner ℂ (u:H) (A v))
    (p y : V) : q (p+y) = q p + q y + 2*(inner ℂ (A p) (y:H)).re := by
  unfold trialForm
  simp only [Submodule.coe_add,map_add,inner_add_left,inner_add_right,Complex.add_re]
  rw [← hs p y,← inner_conj_symm (A p) (y:H),Complex.conj_re]
  ring

private lemma form_smul' (c : ℂ) (v : V) : q (c • v) = ‖c‖^2 * q v := by
  unfold trialForm
  simp only [Submodule.coe_smul,map_smul,inner_smul_left,inner_smul_right]
  rw [← mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]

/-- A gap on the exact complement absorbs the coupling to two orthonormal
trial vectors. Both diagonal trial energies are at least the level e. -/
theorem two_state_form_lower
    (hs : ∀ u v : V, inner ℂ (A u) (v:H) = inner ℂ (u:H) (A v))
    (u v : V) (hu : ‖(u:H)‖=1) (hv : ‖(v:H)‖=1)
    (huv : inner ℂ (u:H) (v:H)=0) (hAv : inner ℂ (A u) (v:H)=0)
    {e γ ρ : ℝ} (he : e ≤ 0) (hγ : 0 < γ)
    (eu : e ≤ q u) (ev : e ≤ q v) (ru : ‖A u‖ ≤ ρ) (rv : ‖A v‖ ≤ ρ)
    (gap : ∀ y : V, inner ℂ (u:H) (y:H)=0 → inner ℂ (v:H) (y:H)=0 →
      γ*‖(y:H)‖^2 ≤ q y) (x : V) :
    (e-2*ρ^2/γ)*‖(x:H)‖^2 ≤ q x := by
  let a := inner ℂ (u:H) (x:H)
  let b := inner ℂ (v:H) (x:H)
  let p := a • u + b • v
  let y := x-p
  have uu : inner ℂ (u:H) (u:H) = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have vv : inner ℂ (v:H) (v:H) = 1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have vu := inner_eq_zero_symm.mp huv
  have uy : inner ℂ (u:H) (y:H) = 0 := by
    change inner ℂ (u:H) ((x:H)-(a • (u:H)+b • (v:H))) = 0
    simp only [inner_sub_right,inner_add_right,inner_smul_right,uu,huv,mul_one,mul_zero,add_zero,a,sub_self]
  have vy : inner ℂ (v:H) (y:H) = 0 := by
    change inner ℂ (v:H) ((x:H)-(a • (u:H)+b • (v:H))) = 0
    simp only [inner_sub_right,inner_add_right,inner_smul_right,vv,vu,mul_one,mul_zero,zero_add,b,sub_self]
  have py : inner ℂ (p:H) (y:H) = 0 := by
    change inner ℂ (a • (u:H)+b • (v:H)) (y:H)=0
    simp [inner_add_left,inner_smul_left,uy,vy]
  have ab : inner ℂ (a • (u:H)) (b • (v:H)) = 0 := by simp [inner_smul_left,inner_smul_right,huv]
  have pn : ‖(p:H)‖^2 = ‖a‖^2+‖b‖^2 := by
    change ‖a • (u:H)+b • (v:H)‖^2 = _
    simpa only [sq,norm_smul,hu,hv,mul_one] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ab
  have dec : p+y=x := by dsimp [y]; abel
  have xn : ‖(x:H)‖^2 = ‖(p:H)‖^2+‖(y:H)‖^2 := by
    rw [← dec,Submodule.coe_add]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ py
  have pa : q p = ‖a‖^2*q u + ‖b‖^2*q v := by
    rw [show p = a • u+b • v from rfl,form_split A hs,form_smul',form_smul',map_smul,Submodule.coe_smul,
      inner_smul_left,inner_smul_right,hAv]
    simp
  have cp : ‖A p‖ ≤ (‖a‖+‖b‖)*ρ := by
    rw [show p = a • u+b • v from rfl,map_add,map_smul,map_smul,add_mul]
    exact (norm_add_le ..).trans (by rw [norm_smul,norm_smul]; gcongr)
  have cp' := (Complex.abs_re_le_norm (inner ℂ (A p) (y:H))).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right cp (norm_nonneg _)))
  have cross := (abs_le.mp cp').1
  have en := form_split A hs p y
  rw [dec,pa] at en
  have young : 2*((‖a‖+‖b‖)*ρ)*‖(y:H)‖ ≤ γ*‖(y:H)‖^2 +
      (2*ρ^2/γ)*(‖a‖^2+‖b‖^2) := by
    apply (mul_le_mul_iff_of_pos_left hγ).mp
    field_simp [hγ.ne']
    nlinarith only [sq_nonneg (γ*‖(y:H)‖-(‖a‖+‖b‖)*ρ),mul_nonneg (sq_nonneg ρ) (sq_nonneg (‖a‖-‖b‖))]
  rw [xn,pn]
  have n : e-2*ρ^2/γ ≤ 0 := sub_nonpos.mpr (he.trans (by positivity))
  linarith only [en,gap y uy vy,cross,young,mul_le_mul_of_nonneg_left eu (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_left ev (sq_nonneg ‖b‖),mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg ‖(y:H)‖)]

end QM.Dispersion
