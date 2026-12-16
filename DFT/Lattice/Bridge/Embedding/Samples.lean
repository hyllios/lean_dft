/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.EndSite

/-!
# Three end-site samples determine a connected four-site chain

After clearing the resolvent denominators, equality between two
chains is a quadratic polynomial identity in squared frequency.
Three positive frequencies suffice. Positivity fixes the hopping
gauge and excludes a disconnected chain.

## Main results

* `three_samples` reconstructs all three positive hopping magnitudes.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

def axis (ω : ℝ) := Complex.I * ω
def denominator (a b c x : ℝ) := x*(x+b^2+c^2)+a^2*(x+c^2)

lemma on_axis (a b c : ℝ) {ω : ℝ} (hw : 0 < ω) :
    localG a b c (axis ω) * (denominator a b c (ω^2) : ℂ) =
      -axis ω * ((ω^2+b^2+c^2 : ℝ) : ℂ) := by
  have he := end_identity a b c (show 0 < (axis ω).im by simpa [axis] using hw)
  have hh : axis ω ^ 2 = -(ω : ℂ)^2 := by rw [axis,mul_pow,Complex.I_sq,neg_one_mul]
  have hd : (denominator a b c (ω^2) : ℂ) = poly a b c (axis ω) := by
    rw [poly,show axis ω ^ 4 = (axis ω ^ 2)^2 by ring,hh]
    unfold denominator
    push_cast
    ring
  rw [hd,he,hh]
  push_cast
  ring

variable {a b c d e f : ℝ}

def relation (a b c d e f x : ℝ) : Prop :=
  a^2*(x+c^2)*(x+e^2+f^2) = d^2*(x+f^2)*(x+b^2+c^2)

lemma sample {ω : ℝ} (hw : 0 < ω)
    (h : localG a b c (axis ω) = localG d e f (axis ω)) :
    relation a b c d e f (ω^2) := by
  have hn : -axis ω ≠ 0 := by simp [axis,hw.ne']
  have he : (ω^2+e^2+f^2)*denominator a b c (ω^2) =
      (ω^2+b^2+c^2)*denominator d e f (ω^2) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,← mul_assoc,← on_axis _ _ _ hw,← on_axis _ _ _ hw,h]
    ring
  unfold relation
  unfold denominator at he
  linear_combination he

theorem three_samples (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h1 : localG a b c (axis 1) = localG d e f (axis 1))
    (h2 : localG a b c (axis 2) = localG d e f (axis 2))
    (h3 : localG a b c (axis 3) = localG d e f (axis 3)) :
    a = d ∧ b = e ∧ c = f := by
  have p := sample (by norm_num) h1
  have q := sample (by norm_num) h2
  have r := sample (by norm_num) h3
  unfold relation at p q r
  have hA : a^2 = d^2 := by linear_combination p/24 - q/15 + r/40
  have hD := (sq_eq_sq₀ ha.le hd.le).mp hA
  subst d
  have hB : b^2 = e^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos ha).ne'
    linear_combination (p-q)/3
  have hE := (sq_eq_sq₀ hb.le he.le).mp hB
  subst e
  have hC : c^2 = f^2 := by
    apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)).ne'
    linear_combination p
  exact ⟨rfl,rfl,(sq_eq_sq₀ hc.le hf.le).mp hC⟩

end

end DFT.Lattice.Bridge.Embedding
