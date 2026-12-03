/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Bounds from one-sided derivatives on an interval

Two facts about functions with derivatives within `[0, T]`, used in the momentum-space proof of
Theorem 2.6 of arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`), from where they were moved; the
names keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main results

* `nx_le_of_deriv_le`: `F' ≤ c` on `[0, T']` gives `F b ≤ F a + c (b - a)` (from Mathlib's
  `image_le_of_deriv_right_le_deriv_boundary`).
* `nx_deriv_const_zero`: a function constant on `[0, T]` has derivative `0` there.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

/-- A derivative bound `F' ≤ c` on `[0,T']` gives `F(b) ≤ F(a) + c (b - a)`. -/
theorem nx_le_of_deriv_le {F F' : ℝ → ℝ} {T T' c a b : ℝ} (hT' : T' ≤ T)
    (hF : ∀ u ∈ Icc 0 T, HasDerivWithinAt F (F' u) (Icc 0 T) u)
    (hb : ∀ u ∈ Icc 0 T', F' u ≤ c) (ha : a ∈ Icc 0 T') (hb' : b ∈ Icc 0 T') (hab : a ≤ b) :
    F b ≤ F a + c * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 (hb'.2.trans hT')
  have hcont : ContinuousOn F (Icc a b) := fun u hu => (hF u (hsub hu)).continuousWithinAt.mono hsub
  have hB : ∀ x, HasDerivWithinAt (fun x => F a + c * (x - a)) c (Ici x) x := fun x => by
    have := (((hasDerivWithinAt_id x (Ici x)).sub_const a).const_mul c).const_add (F a)
    simpa using this
  refine image_le_of_deriv_right_le_deriv_boundary hcont (fun x hx => ?_) (by simp)
    (by fun_prop) (fun x _ => hB x) (fun x hx => hb x ⟨ha.1.trans hx.1, hx.2.le.trans hb'.2⟩)
    ⟨hab, le_rfl⟩
  have hxT : x < T := lt_of_lt_of_le hx.2 (hb'.2.trans hT')
  exact (hF x (hsub (Ico_subset_Icc_self hx))).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hxT) (Icc_subset_Icc_left (ha.1.trans hx.1)))

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- A coefficient that is constant on `[0,T]` has zero derivative there. -/
theorem nx_deriv_const_zero {f f' : ℝ → ℂ} {T : ℝ} (hT : 0 < T) {a : ℂ}
    (hf : ∀ t ∈ Icc 0 T, f t = a)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, f' t = 0 := by
  intro t ht
  have h0 : HasDerivWithinAt f 0 (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) a).congr (fun u hu => hf u hu) (hf t ht)
  exact ((uniqueDiffOn_Icc hT) t ht).eq_deriv _ (hd t ht) h0

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Time clamped to `[0,T]`. -/
noncomputable def nxClamp (T t : ℝ) : ℝ := max 0 (min t T)

theorem nx_clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : nxClamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem nx_clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : nxClamp T t = t := by
  simp [nxClamp, min_eq_left ht.2, max_eq_right ht.1]

theorem nx_continuous_clamp (T : ℝ) : Continuous (nxClamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

end

end DFT.Continuum.Torus.TDDFT
