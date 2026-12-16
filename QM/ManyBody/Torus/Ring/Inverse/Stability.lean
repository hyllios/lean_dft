/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Uniform

/-!
# Exact criterion for convergence of the mesh potentials

Once the orbital converges uniformly to a strictly positive
limit, the only remaining error is its second difference.
The shift is fixed by choosing zero ground energy.

## Main results

* `stability` gives both directions of the convergence criterion.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

variable {f : ℝ → ℝ} {a b w : ArrayOnRing}

lemma Vanishes.add (ha : Vanishes a) (hb : Vanishes b) : Vanishes (a+b) := by
  unfold Vanishes at *
  have ht := ha.add hb
  rw [add_zero] at ht
  exact ht

lemma Vanishes.sub (ha : Vanishes a) (hb : Vanishes b) : Vanishes (a-b) := by
  unfold Vanishes at *
  have ht := ha.sub hb
  rw [sub_zero] at ht
  exact ht

lemma Vanishes.times (ha : Vanishes a) (hb : Vanishes b) : Vanishes (a*b) := by
  unfold Vanishes at *
  have ht := ha.mul hb
  rw [zero_mul] at ht
  exact ht

lemma Vanishes.sample (ha : Vanishes a) (hc : Continuous f) : Vanishes (a*samples f) :=
  Tendsto.zero_mul_isBoundedUnder_le (show Tendsto (read a) refineRing (𝓝 0) from ha)
    (g := read (samples f)) (bounded_samples hc)

lemma Vanishes.divide (ha : Vanishes a) (hc : Continuous f) (hf : ∀ x, 0 < f x)
    (hw : Vanishes (w - samples f)) : Vanishes (a/w) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuousOn
  have hp := half_pos (hf x)
  rw [uniform_iff] at ha hw ⊢
  intro ε hε
  filter_upwards [ha (ε*(f x/2)) (mul_pos hε hp),hw (f x/2) hp] with n hn hm i
  have h : f x/2 < w n i := by
    have hu : |w n i - f (site i)| < f x/2 := hm i
    linarith [(abs_lt.mp hu).1,show f x ≤ f (site i) from hx (site_mem i)]
  change |a n i / w n i| < ε
  rw [abs_div,abs_of_pos (hp.trans h),div_lt_iff₀ (hp.trans h)]
  exact (hn i).trans (mul_lt_mul_of_pos_left h hε)

lemma lap_sub (u v : Fin m → ℝ) (i : Fin m) : lap (u-v) i = lap u i - lap v i := by
  simp only [lap,Pi.sub_apply]
  ring

lemma diff_identity (hw : ∀ n i, 0 < w n i) (hf : ∀ x, 0 < f x) (g : ℝ → ℝ) :
    second (w - samples f) = (invMesh w-samples g)*w -
      (invMesh (samples f)-samples g)*samples f + (w - samples f)*samples g := by
  funext n i
  simp only [second,invMesh,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_sub,potential,
    samples]
  have := hw n i
  have := hf (site i)
  field_simp
  ring

theorem stability (hc : ContDiff ℝ 2 f) (hp : Periodic f 1) (hf : ∀ x, 0 < f x)
    (hw : ∀ n i, 0 < w n i) (ha : Vanishes (w - samples f)) :
    Vanishes (invMesh w-samples (continuousInverse f)) ↔ Vanishes (second (w - samples f)) := by
  let g := continuousInverse f
  have hd : ContDiff ℝ 1 (deriv f) := hc.deriv'
  have he' : ContDiff ℝ 0 (deriv (deriv f)) := hd.deriv'
  have hg : Continuous g := he'.continuous.div hc.continuous fun x => (hf x).ne'
  have hu := ((consistency hc hp hf).sample hc.continuous).sub (ha.sample hg)
  have he := diff_identity hw hf g
  constructor
  · intro hn
    rw [he]
    have eq (a b c : ArrayOnRing) : a - b + c = a - (b - c) := by abel
    rw [eq]
    refine Vanishes.sub ?_ hu
    have ht := (hn.times ha).add (hn.sample hc.continuous)
    rwa [mul_sub,sub_add_cancel] at ht
  · intro hn
    have ht := (hn.add hu).divide hc.continuous hf ha
    rw [he] at ht
    convert ht using 1
    funext n i
    simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
    have := hw n i
    unfold g
    field_simp
    ring

end

end QM.ManyBody.Torus.Ring.Inverse
