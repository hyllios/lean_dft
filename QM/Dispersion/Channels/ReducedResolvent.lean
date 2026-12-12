/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.IndependentGround

/-!
# The continuum dipole resolvent matrix element

On the orthogonal complement of the 1s product the shifted independent
Hamiltonian has a unique inverse on every perpendicular source. The physical
dipole source defines a positive coefficient and an attained variational
principle over the operator domain.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics SpaceDHilbertSpace
open scoped InnerProductSpace ComplexConjugate
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => independentOperator

private lemma op_sub (x y : (T).domain) : (T) (x-y) = (T) x - (T) y := (T).toFun.map_sub x y

/-- Solve the reduced equation for an arbitrary vector perpendicular to the
ground state, using the resolvent of a rank-one lift. -/
theorem exists_unique_independent_response {b : H} (hb : inner ℂ continuumGround b = 0) :
    ∃! x : (T).domain, inner ℂ continuumGround (x : H) = 0 ∧ (T) x + (x : H) = b := by
  obtain ⟨δ,hd,res⟩ := independent_lifted_resolvent
  let B := (T).shiftOne continuumGround δ
  obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp (LinearPMap.mem_resolventSet_iff.mp res).2.1 b
  let y : (T).domain := ⟨(x : H),x.property.1⟩
  have eq : B y + (y : H) = b := by
    change B y - (-1:ℂ) • (y : H) = b at hx
    simpa only [neg_one_smul,sub_neg_eq_add] using hx
  obtain ⟨w,hw,he⟩ := continuumGround_graph
  have sa := LinearPMap.IsSelfAdjoint.isSymmetric independentOperator_selfAdjoint
  have cancel (t : (T).domain) : inner ℂ continuumGround ((T) t) = -inner ℂ continuumGround (t : H) := by
    rw [← hw,← sa w t,he,inner_neg_left,hw]
  have gg : inner ℂ continuumGround continuumGround = 1 := by rw [inner_self_eq_norm_sq_to_K,continuumGround_norm]; norm_num
  have p := congrArg (inner ℂ continuumGround) eq
  change inner ℂ continuumGround ((T) y + (δ:ℂ) • inner ℂ continuumGround (y:H) • continuumGround + (y:H)) = _ at p
  rw [hb,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,gg,mul_one,cancel] at p
  have c : (δ:ℂ) * inner ℂ continuumGround (y:H) = 0 := by linear_combination p
  have hy := (mul_eq_zero.mp c).resolve_left (by exact_mod_cast hd.ne')
  have solve : (T) y + (y : H) = b := by
    change (T) y + (δ:ℂ) • inner ℂ continuumGround (y:H) • continuumGround + (y:H) = b at eq
    simpa only [hy,zero_smul,smul_zero,add_zero] using eq
  refine ⟨y,⟨hy,solve⟩,?_⟩
  rintro t ⟨hto,hte⟩
  let u := t-y
  obtain ⟨d,hpos,gap⟩ := independentOperator_gap
  have hu : inner ℂ continuumGround (u:H) = 0 := by
    change inner ℂ continuumGround ((t:H)-(y:H)) = _
    rw [inner_sub_right,hto,hy,sub_self]
  have htu : (T) u = -(u:H) := by
    change (T) (t-y) = -((t:H)-(y:H))
    rw [op_sub]
    rw [← solve] at hte
    calc _ = ((T) t+(t:H))-((T) y+(y:H))-((t:H)-(y:H)) := by abel
         _ = _ := by rw [hte,sub_self,zero_sub]
  have h := gap u
  rw [hu,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,htu,inner_neg_right,inner_self_eq_norm_sq_to_K] at h
  push_cast at h
  have hv : ‖(u:H)‖ = 0 := by
    have hh : (-1+d)*‖(u:H)‖^2 ≤ -‖(u:H)‖^2 := by simpa [← Complex.ofReal_pow] using h
    by_contra hn
    nlinarith only [hh,mul_pos hpos (sq_pos_of_ne_zero hn)]
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hv) : t-y = 0)

/-- The unique reduced response vector to the dipole interaction. -/
noncomputable def continuumResponse {n : E} (hn : ‖n‖ = 1) : (T).domain :=
  (exists_unique_independent_response (continuumSource_orthogonal hn)).choose

theorem continuumResponse_spec {n : E} (hn : ‖n‖ = 1) :
    inner ℂ continuumGround (continuumResponse hn : H) = 0 ∧
      (T) (continuumResponse hn) + (continuumResponse hn : H) = continuumSource hn :=
  (exists_unique_independent_response (continuumSource_orthogonal hn)).choose_spec.1

/-- The London coefficient as the continuum reduced-resolvent matrix element. -/
noncomputable def continuumLondonCoefficient {n : E} (hn : ‖n‖ = 1) : ℝ :=
  (inner ℂ (continuumSource hn) (continuumResponse hn : H)).re

/-- The nonnegative independent-atom energy measured from dissociation. -/
noncomputable def independentExcitation (x : (T).domain) : ℝ :=
  (inner ℂ (x:H) ((T) x + (x:H))).re

private lemma excitation_eq (x : (T).domain) :
    independentExcitation x = (inner ℂ (x:H) ((T) x)).re + ‖(x:H)‖^2 := by
  simp [independentExcitation,inner_add_right,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

theorem independentExcitation_nonneg (x : (T).domain) : 0 ≤ independentExcitation x := by
  obtain ⟨d,hd,gap⟩ := independentOperator_gap
  have b := norm_inner_le_norm (𝕜 := ℂ) continuumGround (x:H)
  rw [continuumGround_norm,one_mul] at b
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) hd.le
  rw [excitation_eq]
  linarith only [gap x,q]

private lemma excitation_symm (x y : (T).domain) :
    inner ℂ ((T) x + (x:H)) (y:H) = inner ℂ (x:H) ((T) y + (y:H)) := by
  rw [inner_add_left,inner_add_right,LinearPMap.IsSelfAdjoint.isSymmetric independentOperator_selfAdjoint x y]

theorem continuumLondonCoefficient_pos {n : E} (hn : ‖n‖ = 1) : 0 < continuumLondonCoefficient hn := by
  let r := continuumResponse hn
  obtain ⟨orth,solve⟩ := continuumResponse_spec hn
  have hr : (r:H) ≠ 0 := by
    intro hz
    have rz : r = 0 := Subtype.ext hz
    change (T) r + (r:H) = continuumSource hn at solve
    rw [rz,show (T) 0 = 0 from (T).toFun.map_zero,Submodule.coe_zero,add_zero] at solve
    have mass := continuumSource_norm_sq hn
    rw [← solve,norm_zero] at mass
    norm_num at mass
  have val : continuumLondonCoefficient hn = independentExcitation r := by
    unfold continuumLondonCoefficient independentExcitation
    rw [← solve,excitation_symm]
  obtain ⟨d,hd,gap⟩ := independentOperator_gap
  have h := gap r
  change inner ℂ continuumGround (r:H) = 0 at orth
  rw [orth,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  rw [val,excitation_eq]
  nlinarith only [h,mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hr))]

/-- Completing the square gives an attained variational characterization
of the matrix element on the full six-dimensional operator domain. -/
theorem continuumLondon_variational {n : E} (hn : ‖n‖ = 1) (x : (T).domain) :
    continuumLondonCoefficient hn - (2*(inner ℂ (continuumSource hn) (x:H)).re - independentExcitation x) =
      independentExcitation (x-continuumResponse hn) := by
  let r := continuumResponse hn
  have eq := (continuumResponse_spec hn).2
  change (T) r + (r:H) = continuumSource hn at eq
  have cross := excitation_symm r x
  have ex : (T) (x-r) + ((x-r : (T).domain):H) = ((T) x+(x:H)) - ((T) r+(r:H)) := by
    rw [op_sub,Submodule.coe_sub]; abel
  change (inner ℂ (continuumSource hn) (r:H)).re - (2*(inner ℂ (continuumSource hn) (x:H)).re -
    independentExcitation x) = independentExcitation (x-r)
  rw [← eq,independentExcitation,independentExcitation,ex,Submodule.coe_sub,inner_sub_left,inner_sub_right,
    inner_sub_right,← cross,Complex.sub_re,Complex.sub_re,Complex.sub_re]
  have sym (u v : H) : (inner ℂ u v).re = (inner ℂ v u).re := by
    rw [← inner_conj_symm v u,Complex.conj_re]
  linarith only [sym ((T) r+(r:H)) (r:H),sym ((T) r+(r:H)) (x:H)]

end QM.Dispersion
