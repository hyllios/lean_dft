/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.PairDensity.Bounds

/-!
# A nonrepresentable pair matrix on six modes

## Main results

* `witness_pqg` checks the full ordered-pair matrices, not only their diagonals.
* `pqg_minimum` proves that the relaxation attains 3/4.
* `not_representable` excludes every ensemble giving the proposed pair matrix.
-/

namespace QM.ManyBody.PairDensity
noncomputable section
open Matrix Finset
open scoped ComplexOrder

lemma data {W : Table 6} (hs : ∀ i j, W i j = W j i)
    (ht : ∑ i, W i i = 3) (hr : ∀ i, ∑ j, W i j = 3 * W i i) :
    LinearData (one W) (pairs W) := by
  refine ⟨?_, ?_, ?_, ?_, contract W hr⟩
  · simp [one, trace, ← Complex.ofReal_sum, ht]
  · apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j <;> simp [one, h, eq_comm]
  · apply Matrix.IsHermitian.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [skew_entry, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal, kd]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      by_cases hil : i = l <;> by_cases hjk : j = k <;>
      subst_vars <;> simp_all [eq_comm]
  · intro i j k l
    simp only [skew_entry, hs j i]
    constructor <;> ring

def term (a : ℝ) (v : Fin 6 → ℝ) : First 6 :=
  moments (fun i j => a * (v i * v j))

lemma term_psd {a : ℝ} (ha : 0 ≤ a) (v : Fin 6 → ℝ) : (term a v).PosSemidef := by
  let z : Fin 6 → ℂ := fun i => v i
  have he : term a v = (a : ℂ) • vecMulVec z (star z) := by
    ext i j
    simp [term, moments, vecMulVec_apply, z]
  rw [he]
  exact (posSemidef_vecMulVec_self_star z).smul (nonneg_cast ha)

/-- Two triples with constant occupation 1/2 and uniform within and across weights. -/
def groups (a b : ℝ) : Table 6 := fun i j =>
  if i = j then 1/2 else if (i.val < 3 ↔ j.val < 3) then a else b

def witness := groups (1/8) (1/4)

lemma groups_symm (a b : ℝ) (i j : Fin 6) : groups a b i j = groups a b j i := by
  simp only [groups, eq_comm (a := j), iff_comm (a := j.val < 3)]

lemma groups_data (a b : ℝ) (h : 2*a + 3*b = 1) :
    LinearData (one (groups a b)) (pairs (groups a b)) := by
  apply data (groups_symm a b)
  · norm_num [groups, sum6]
  · intro i
    fin_cases i <;> norm_num [sum6, groups] <;> linarith

lemma groups_positive (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (pairs (groups a b)).PosSemidef ∧
    (qMat (one (groups a b)) (pairs (groups a b))).PosSemidef := by
  constructor
  · apply pair_psd (groups_symm a b)
    intro i j
    unfold groups
    split_ifs <;> positivity
  · apply hole_psd (groups_symm a b)
    intro i j
    simp only [holes, groups, eq_self, ite_true]
    split_ifs <;> linarith

lemma groups_price (a b : ℝ) : price (pairs (groups a b)) = 6 * a := by
  norm_num [price, three, prob, pairs, groups]
  ring

set_option maxHeartbeats 800000 in -- heartbeats: check 36 entries of the seven real rank-one terms
lemma witness_moments : (moments witness).PosSemidef := by
  let u : Fin 6 → ℝ := fun _ => 1
  let a := ![(1:ℝ),-1,0,0,0,0]
  let b := ![(1:ℝ),0,-1,0,0,0]
  let c := ![(0:ℝ),1,-1,0,0,0]
  let d := ![(0:ℝ),0,0,1,-1,0]
  let e := ![(0:ℝ),0,0,1,0,-1]
  let f := ![(0:ℝ),0,0,0,1,-1]
  have he : moments witness = term (1/4) u + term (1/8) a + term (1/8) b +
      term (1/8) c + term (1/8) d + term (1/8) e + term (1/8) f := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [term, moments, witness, groups, a,b,c,d,e,f,u]
  rw [he]
  repeat' first | apply PosSemidef.add | exact term_psd (by norm_num) _

theorem witness_pqg : PQG (one witness) (pairs witness) := by
  have hp := groups_positive (1/8) (1/4) (by norm_num) (by norm_num)
  refine ⟨groups_data _ _ (by norm_num), hp.1, hp.2, move_psd witness_moments ?_⟩
  intro i j
  simp only [witness, groups, eq_self, ite_true]
  split_ifs <;> norm_num

theorem witness_price : price (pairs witness) = 3/4 := by
  rw [witness, groups_price]
  norm_num

theorem pqg_minimum :
    IsLeast {e | ∃ (γ : First 6) (D : Second 6), PQG γ D ∧ price D = e} (3/4) := by
  refine ⟨⟨_,_,witness_pqg,witness_price⟩, ?_⟩
  rintro _ ⟨γ,D,h,rfl⟩
  exact move_bound h.toLinearData h.move

theorem not_representable {ι : Type*} [Fintype ι] {w : ι → ℝ} {Ψ : ι → Fock 6}
    (h : IsNEnsemble 3 w Ψ) : rdm2Ens w Ψ ≠ pairs witness := by
  intro he
  have hh := ensemble_bound h
  rw [he, witness_price] at hh
  norm_num at hh

theorem physical_pqg {Ψ : Fock 6} (h : IsNState 3 Ψ) : PQG (rdm1 Ψ) (rdm2 Ψ) := by
  refine ⟨⟨by simpa using trace_rdm1 h, rdm1_isHermitian _, rdm2_isHermitian _, ?_, ?_⟩,
    rdm2_posSemidef _, qMat_posSemidef h.1, gMat_posSemidef _⟩
  · exact fun i j k l => ⟨rdm2_swap_left Ψ i j _, rdm2_swap_right Ψ _ k l⟩
  · intro i j
    rw [sum_rdm2_contract h.2]
    norm_num

theorem strengthened_minimum :
    IsLeast {e | ∃ (γ : First 6) (D : Second 6), PQG γ D ∧
      0 ≤ slack γ D 0 1 2 ∧ 0 ≤ slack γ D 3 4 5 ∧ price D = e} 1 := by
  refine ⟨⟨_,_,physical_pqg trial_number, triple trial_number.1 (by decide) (by decide) (by decide),
    triple trial_number.1 (by decide) (by decide) (by decide), trial_price⟩, ?_⟩
  rintro _ ⟨γ,D,h,ha,hb,rfl⟩
  exact triple_bound h.trace ha hb

/-- Every diagonal T2 test on distinct modes misses this violation of T1. -/
theorem witness_T2 {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1/8 ≤ moveSlack (one witness) (pairs witness) i j k := by
  have hp (a b : Fin 6) (h : a ≠ b) :
      1/8 ≤ prob (pairs witness) a b ∧ prob (pairs witness) a b ≤ 1/4 := by
    simp [prob, pairs, witness, groups, h, Ne.symm h]
    split_ifs <;> norm_num
  have hn : (one witness k k).re = 1/2 := by norm_num [one, witness, groups]
  unfold moveSlack
  rw [hn]
  linarith [(hp i j hij).1, (hp i k hik).2, (hp j k hjk).2]

end
end QM.ManyBody.PairDensity
