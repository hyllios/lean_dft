/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Rotation

/-!
# Supporting an interior electronic constraint by one finite bias

Trial states on opposite sides impose lower and upper bounds on
the bias. A rotation within their real span proves that each lower
bound is at most every upper bound.

## Main results

* `support` obtains a multiplier from the two families of inequalities.
* `electronic_fit` realizes any prescribed interior electronic imbalance.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

variable {t g e z : ℝ} {u v : State}

lemma ordered (h : ∀ s, cone z s = 0 → 0 ≤ excess t g e s)
    (hu : 0 < cone z u) (hv : cone z v < 0) :
    -excess t g e u / cone z u ≤ -excess t g e v / cone z v := by
  let c := √(-cone z v / cone z u)
  have hc : c^2 = -cone z v / cone z u := Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hv.le) hu.le)
  have ha : cone z (rescale c u) = -cone z v := by
    obtain ⟨hm,hb,_⟩ := homogeneous t g 0 c u
    rw [cone,hm,hb,← mul_assoc,mul_comm z (c^2),mul_assoc,← mul_sub]
    change c^2 * cone z u = _
    rw [hc,div_mul_cancel₀ _ hu.ne']
  have hr := turn_zero h (v := v) (ha.symm ▸ neg_pos.mpr hv) (by rw [ha,neg_add_cancel])
  have hd : excess t g e (rescale c u) = c^2 * excess t g e u := by
    obtain ⟨hm,_,he⟩ := homogeneous t g 0 c u
    rw [excess,he,hm,excess]
    ring
  rw [hd,hc] at hr
  rw [le_div_iff_of_neg hv]
  field_simp at hr ⊢
  linarith

theorem support (hz : z ∈ Set.Ioo (-1 : ℝ) 1)
    (h : ∀ s, cone z s = 0 → 0 ≤ excess t g e s) :
    ∃ w : ℝ, ∀ s, 0 ≤ excess t g e s + w * cone z s := by
  let L : Set ℝ := {l | ∃ s, 0 < cone z s ∧ l = -excess t g e s / cone z s}
  have hn : L.Nonempty := by
    refine ⟨_,trial 1 0 0,?_,rfl⟩
    obtain ⟨hm,hb,_⟩ := trial_data 1 0 0
    rw [cone,hm,hb]
    linarith [hz.2]
  have hu (v : State) (hv : cone z v < 0) :
      ∀ a ∈ L, a ≤ -excess t g e v / cone z v := by
    rintro a ⟨s,hs,rfl⟩
    exact ordered h hs hv
  have hb : BddAbove L := by
    refine ⟨_,hu (trial 0 1 0) ?_⟩
    obtain ⟨hm,hi,_⟩ := trial_data 0 1 0
    rw [cone,hm,hi]
    linarith [hz.1]
  refine ⟨sSup L,fun s => ?_⟩
  rcases lt_trichotomy (cone z s) 0 with hs|hs|hs
  · have hh := (le_div_iff_of_neg hs).mp (csSup_le hn (hu s hs))
    linarith
  · rw [hs,mul_zero,add_zero]
    exact h s hs
  have hh := (div_le_iff₀ hs).mp (le_csSup hb ⟨s,hs,rfl⟩)
  linarith

lemma constrained {x : State}
    (h : ∀ u, mass u = 1 → imbalance u = z → energy t g 0 0 x ≤ energy t g 0 0 u)
    (s : State) (hs : cone z s = 0) : 0 ≤ excess t g (energy t g 0 0 x) s := by
  rcases (show 0 ≤ mass s from add_nonneg (sq_nonneg _) (sq_nonneg _)).eq_or_lt with hm|hm
  · have ha : s.1.amp = 0 := norm_eq_zero.mp (by
      unfold mass at hm
      nlinarith [sq_nonneg ‖s.2.amp‖])
    simp only [excess,← hm,mul_zero,sub_zero,energy,internal,ha,inner_zero_left,zero_mul,add_zero]
    positivity
  obtain ⟨u,hu,hd,he⟩ := normalized hm t g 0
  have hz : imbalance u = z := by
    rw [hd,densities,div_eq_iff hm.ne']
    exact sub_eq_zero.mp hs
  have hh := h u hu hz
  rw [he,rayleigh,le_div_iff₀ hm] at hh
  exact sub_nonneg.mpr hh

theorem electronic_fit (ht : 0 < t) (g : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ w s, Minimizes t g w 0 s ∧ (densities s).1 = z := by
  have hi : ∃ u, mass u = 1 ∧ imbalance u ∈ ({z} : Set ℝ) := by
    obtain ⟨ha,hb,_⟩ := roots (Set.Ioo_subset_Icc_self hz)
    obtain ⟨hm,hd,_⟩ := trial_data (√((1+z)/2)) (√((1-z)/2)) 0
    rw [ha,hb] at hm hd
    exact ⟨_,hm.trans (by ring),Set.mem_singleton_iff.mpr (hd.trans (by ring))⟩
  obtain ⟨x,hx,hz',hh⟩ := attain ht g 0 (isClosed_singleton (x := z)) hi
  change imbalance x = z at hz'
  obtain ⟨w,hw⟩ := support hz (constrained hh)
  have hp : 0 < mass x := by rw [hx]; norm_num
  refine ⟨w,x,⟨hp,le_antisymm (le_groundEnergy ?_) (groundEnergy_le _ _ _ _ hp)⟩,?_⟩
  · intro s hs
    have hu := hw s
    simp only [excess,cone,energy,zero_mul,add_zero] at hu
    rw [rayleigh,hx,div_one,rayleigh,le_div_iff₀ hs,energy,energy,hz']
    linarith
  simp [densities,hx,hz']

end
end DFT.Scope.Photon
