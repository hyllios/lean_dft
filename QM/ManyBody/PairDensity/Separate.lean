/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.PairDensity.Six

/-!
# Separating the three two-index conditions

## Main results

* `pq_minimum` shows that omitting G changes the two-triple optimum to zero.
* `without_particle` and `without_hole` establish independence of P and Q
  using complementary diagonal data with the same particle number.
-/

namespace QM.ManyBody.PairDensity
noncomputable section
open Matrix Finset
open scoped ComplexOrder

lemma price_nonneg {D : Second 6} (hp : D.PosSemidef) : 0 ≤ price D := by
  have hn (i j : Fin 6) : 0 ≤ prob D i j := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have h (i j k : Fin 6) : 0 ≤ three D i j k :=
    add_nonneg (add_nonneg (hn i j) (hn i k)) (hn j k)
  exact add_nonneg (h _ _ _) (h _ _ _)

theorem pq_minimum :
    IsLeast {e | ∃ (γ : First 6) (D : Second 6), LinearData γ D ∧ D.PosSemidef ∧
      (qMat γ D).PosSemidef ∧ price D = e} 0 := by
  have hp := groups_positive 0 (1/3) (by norm_num) (by norm_num)
  refine ⟨⟨_,_,groups_data 0 (1/3) (by norm_num), hp.1, hp.2, ?_⟩, ?_⟩
  · rw [groups_price, mul_zero]
  · rintro _ ⟨γ,D,_,h,_,rfl⟩
    exact price_nonneg h

theorem without_move :
    ∃ (γ : First 6) (D : Second 6), LinearData γ D ∧ D.PosSemidef ∧
      (qMat γ D).PosSemidef ∧ ¬ (gMat γ D).PosSemidef := by
  obtain ⟨γ,D,h,hp,hq,he⟩ := pq_minimum.1
  refine ⟨γ,D,h,hp,hq,fun hg => ?_⟩
  linarith [move_bound h hg]

/-- First two occupations a, remaining four b. The covariance is block diagonal. -/
def tilted (a b : ℝ) : Table 6 := fun i j =>
  let n : Fin 6 → ℝ := fun k => if k.val < 2 then a else b
  n i * n j +
    if i.val < 2 then
      if j.val < 2 then (if i = j then 3/16 else -3/16) else 0
    else if j.val < 2 then 0 else if i = j then 15/64 else -5/64

lemma tilted_symm (a b : ℝ) (i j : Fin 6) : tilted a b i j = tilted a b j i := by
  unfold tilted
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp [hi,hj,eq_comm,mul_comm]

set_option maxHeartbeats 800000 in -- heartbeats: 36 entries of the two covariance blocks
lemma tilted_moments (a b : ℝ) : (moments (tilted a b)).PosSemidef := by
  let u : Fin 6 → ℝ := fun i => if i.val < 2 then a else b
  let v := ![(1:ℝ),-1,0,0,0,0]
  let x := ![(0:ℝ),0,1,1,-1,-1]
  let y := ![(0:ℝ),0,1,-1,1,-1]
  let z := ![(0:ℝ),0,1,-1,-1,1]
  have he : moments (tilted a b) = term 1 u + term (3/16) v +
      term (5/64) x + term (5/64) y + term (5/64) z := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [term, moments, tilted, u,v,x,y,z] <;> ring
  rw [he]
  repeat' first | apply PosSemidef.add | exact term_psd (by norm_num) _

def light := tilted (1/4) (5/8)
def heavy := tilted (3/4) (3/8)

lemma exchange_holes (i j : Fin 6) : holes light i j = heavy i j ∧ holes heavy i j = light i j := by
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
    simp [holes, light, heavy, tilted, hi, hj] <;> constructor <;> ring

lemma heavy_particle (i j : Fin 6) : 0 ≤ heavy i j := by
  simp only [heavy, tilted]
  split_ifs <;> norm_num

lemma light_failure : ¬ (pairs light).PosSemidef := by
  intro hp
  have h : 0 ≤ prob (pairs light) 0 1 := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  norm_num [prob,pairs,light,tilted] at h

theorem without_particle :
    LinearData (one light) (pairs light) ∧ (qMat (one light) (pairs light)).PosSemidef ∧
      (gMat (one light) (pairs light)).PosSemidef ∧ ¬ (pairs light).PosSemidef := by
  refine ⟨data (tilted_symm _ _) ?_ ?_, hole_psd (tilted_symm _ _) ?_,
    move_psd (tilted_moments _ _) ?_, light_failure⟩
  · norm_num [sum6, light, tilted]
  · intro i
    fin_cases i <;> norm_num [sum6, light, tilted]
  · intro i j
    rw [(exchange_holes i j).1]
    exact heavy_particle i j
  · intro i j
    simp only [light, tilted, eq_self, ite_true]
    split_ifs <;> norm_num

theorem without_hole :
    LinearData (one heavy) (pairs heavy) ∧ (pairs heavy).PosSemidef ∧
      (gMat (one heavy) (pairs heavy)).PosSemidef ∧
      ¬ (qMat (one heavy) (pairs heavy)).PosSemidef := by
  refine ⟨data (tilted_symm _ _) ?_ ?_, pair_psd (tilted_symm _ _) heavy_particle,
    move_psd (tilted_moments _ _) ?_, ?_⟩
  · norm_num [sum6, heavy, tilted]
  · intro i
    fin_cases i <;> norm_num [sum6, heavy, tilted]
  · intro i j
    simp only [heavy, tilted, eq_self, ite_true]
    split_ifs <;> norm_num
  · have hh : holes heavy = light := funext fun i => funext fun j => (exchange_holes i j).2
    rw [hole_eq (show ∀ i j, heavy i j = heavy j i from tilted_symm _ _), hh]
    exact light_failure

end
end QM.ManyBody.PairDensity
