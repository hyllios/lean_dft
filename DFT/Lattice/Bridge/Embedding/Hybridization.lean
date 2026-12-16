/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.EndSite

/-!
# Minimum dynamical bath for an end site

A single fragment orbital needs only one partner for the occupied projector.
The frequency-dependent inverse of the end-site Green function instead
requires every energy of the three-site environment.

## Main results

* `bath_levels` identifies three necessary energies, even with arbitrary real weights.
* `bath_size` and `bath_three` give a sharp bound on the number of bath levels.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Real Filter Topology

variable {ι : Type*} [Fintype ι] {a b c v : ℝ} {ε w : ι → ℝ}

/-- The diagonal bath representation on the open upper half-plane. -/
def BathFit (a b c v : ℝ) (ε w : ι → ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    localG a b c z * (z - v - ∑ i, (w i : ℂ) / (z - ε i)) = 1

private lemma required (fit : BathFit a b c v ε w) (r : ℝ)
    (hz : r * (r^2-b^2-c^2) = 0) (hp : poly a b c r ≠ 0) :
    ∃ i, ε i = r := by
  by_contra! h
  have hn (i : ι) : (r : ℂ) - ε i ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (h i).symm)
  let F (z : ℂ) := z * (z^2-b^2-c^2) * (z - v - ∑ i, (w i : ℂ) / (z - ε i))
  have hf : ContinuousAt F (r : ℂ) := by
    unfold F
    fun_prop (disch := exact hn _)
  have hg : ContinuousAt (poly a b c) (r : ℂ) := by unfold poly; fun_prop
  let line (η : ℝ) := (r : ℂ) + η * Complex.I
  have hl : Tendsto line (𝓝[>] 0) (𝓝 (r : ℂ)) := by
    have hc : Continuous line := by unfold line; fun_prop
    simpa [line] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have he : F (r : ℂ) = poly a b c r := by
    apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hl) (hg.tendsto.comp hl)
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hi : 0 < (line η).im := by simp [line,hη]
    change F (line η) = poly a b c (line η)
    unfold F
    rw [← end_identity a b c hi,mul_comm (localG ..),mul_assoc,fit _ hi,mul_one]
  have h0 : (r : ℂ) * ((r : ℂ)^2-b^2-c^2) = 0 := by exact_mod_cast hz
  exact hp (he.symm.trans (by unfold F; rw [h0,zero_mul]))

theorem bath_levels (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (fit : BathFit a b c v ε w) :
    (∃ i, ε i = 0) ∧ (∃ i, ε i = √(b^2+c^2)) ∧ (∃ i, ε i = -√(b^2+c^2)) := by
  have hr : (√(b^2+c^2))^2 = b^2+c^2 := Real.sq_sqrt (by positivity)
  have h (r : ℝ) (he : r^2 = b^2+c^2) : ∃ i, ε i = r := by
    apply required fit r (by rw [he]; ring)
    have eq : poly a b c r = -((a : ℂ)^2*b^2) := by
      have hh : (r : ℂ)^2 = (b : ℂ)^2+c^2 := by exact_mod_cast he
      unfold poly
      rw [show (r : ℂ)^4 = ((r : ℂ)^2)^2 by ring,hh]
      ring
    rw [eq]
    simp [ha.ne', hb.ne']
  exact ⟨required fit 0 (by simp) (by simp [poly,ha.ne',hc.ne']),
    h _ hr,h _ (by rw [neg_sq,hr])⟩

theorem bath_size (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (fit : BathFit a b c v ε w) : 3 ≤ Fintype.card ι := by
  classical
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := bath_levels ha hb hc fit
  have hr : 0 < √(b^2+c^2) := by positivity
  have hij : i ≠ j := by rintro rfl; linarith
  have hik : i ≠ k := by rintro rfl; linarith
  have hjk : j ≠ k := by rintro rfl; linarith
  simpa [hij,hik,hjk] using Finset.card_le_univ ({i,j,k} : Finset ι)


private lemma cancel_poles {z r x y : ℂ} (hz : z ≠ 0) (hm : z-r ≠ 0) (hp : z+r ≠ 0) :
    (z - (x/z + y/(z-r) + y/(z+r))) * (z*(z^2-r^2)) =
      z^4 - (r^2+x+2*y)*z^2 + x*r^2 := by
  rw [sq_sub_sq]
  field_simp
  ring

theorem bath_three (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let R := √(b^2+c^2)
    let w : Fin 3 → ℝ := ![a^2*c^2/R^2, a^2*b^2/(2*R^2), a^2*b^2/(2*R^2)]
    (∀ i, 0 < w i) ∧ BathFit a b c 0 ![0,R,-R] w := by
  intro R w
  have hr : R^2 = b^2+c^2 := Real.sq_sqrt (by positivity)
  have hrp : 0 < R := by unfold R; positivity
  constructor
  · intro i
    fin_cases i <;> simp [w] <;> positivity
  intro z hz
  have hn (r : ℝ) : z - (r : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im (sub_eq_zero.mp he)
    simp only [Complex.ofReal_im] at this
    exact hz.ne' this
  have h0 : z ≠ 0 := by simpa using hn 0
  have hp : z + (R : ℂ) ≠ 0 := by simpa using hn (-R)
  have hR : (R : ℂ)^2 = (b : ℂ)^2+c^2 := by exact_mod_cast hr
  have hs : (w 0 : ℂ) + 2 * w 1 = (a : ℂ)^2 := by
    suffices w 0 + 2*w 1 = a^2 by exact_mod_cast this
    simp only [w,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp
    rw [hr]
    ring
  have hx : (w 0 : ℂ) * (R : ℂ)^2 = (a : ℂ)^2*c^2 := by
    suffices w 0 * R^2 = a^2*c^2 by exact_mod_cast this
    exact div_mul_cancel₀ _ (pow_ne_zero _ hrp.ne')
  have hf : z * (z^2 - (R : ℂ)^2) ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h0 (mul_ne_zero hp (hn R))
  apply mul_right_cancel₀ hf
  rw [Fin.sum_univ_three,Complex.ofReal_zero,sub_zero,mul_assoc,one_mul]
  change localG a b c z * ((z - (↑(w 0)/(z-↑(0:ℝ)) + ↑(w 1)/(z-↑R) +
    ↑(w 1)/(z-↑(-R)))) * _) = _
  rw [Complex.ofReal_zero,sub_zero,Complex.ofReal_neg,sub_neg_eq_add,
    cancel_poles h0 (hn R) hp,add_assoc ((R : ℂ)^2),hs,hx,hR]
  convert end_identity a b c hz using 1
  · unfold poly
    ring
  · ring

end

end DFT.Lattice.Bridge.Embedding
