/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Torus.Ring.Inverse.Phase
import QM.ManyBody.Torus.Ring.GridConsistency

/-!
# Uniform convergence along all sites of a shrinking mesh

The filter ranges over the disjoint union of the grids.
Only the number of sites must tend to infinity.

## Main results

* `uniform_iff` gives the epsilon interpretation.
* `consistency` compares the sampled and continuous inverse potentials.
-/

namespace QM.ManyBody.Torus.Ring.Inverse

noncomputable section
open Real Filter Topology Function

variable {m : ℕ} {u : Fin m → ℝ} {V : ℝ → ℝ} {E : ℝ}

abbrev Mesh := Σ m : ℕ, Fin m
abbrev ArrayOnRing := (m : ℕ) → Fin m → ℝ

def refineRing : Filter Mesh := comap Sigma.fst atTop
def read (w : ArrayOnRing) (p : Mesh) := w p.1 p.2
def samples (f : ℝ → ℝ) : ArrayOnRing := fun _ j => f (site j)
def invMesh (w : ArrayOnRing) : ArrayOnRing := fun m => potential (w m)
def second (w : ArrayOnRing) : ArrayOnRing := fun m => lap (w m)
def continuousInverse (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x / f x

def Vanishes (w : ArrayOnRing) := Tendsto (read w) refineRing (𝓝 0)

lemma throughout {P : Mesh → Prop} :
    (∀ᶠ p in refineRing, P p) ↔ ∀ᶠ n in atTop, ∀ j, P ⟨n,j⟩ := by
  constructor
  · rintro ⟨s,hs,hh⟩
    exact (show ∀ᶠ n in atTop, n ∈ s from hs).mono fun n hn j => hh (a := ⟨n,j⟩) hn
  · intro h
    exact ⟨{n | ∀ j, P ⟨n,j⟩},h,fun p hp => hp p.2⟩

theorem uniform_iff (w : ArrayOnRing) :
    Vanishes w ↔ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ j, |w n j| < ε := by
  rw [Vanishes,Metric.tendsto_nhds]
  simp only [dist_zero_right,Real.norm_eq_abs,throughout,read]

lemma bounded_samples {f : ℝ → ℝ} (hc : Continuous f) :
    IsBoundedUnder (· ≤ ·) refineRing (fun p => ‖read (samples f) p‖) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.norm.continuousOn
  exact ⟨‖f x‖,eventually_map.mpr (Eventually.of_forall fun p => hx (site_mem p.2))⟩

variable {f : ℝ → ℝ}

theorem consistency (hc : ContDiff ℝ 2 f) (hp : Periodic f 1) (hf : ∀ x, 0 < f x) :
    Vanishes (invMesh (samples f) - samples (continuousInverse f)) := by
  have he (x : ℝ) : -deriv (deriv f) x + continuousInverse f x*f x = 0*f x := by
    rw [continuousInverse,div_mul_cancel₀ _ (hf x).ne',neg_add_cancel,zero_mul]
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hc.continuous.continuousOn
  rw [uniform_iff]
  intro ε hε
  filter_upwards [local_consistency hc hp he (hf x) (fun _ h => hx h) (half_pos hε)]
    with n hn j
  have hr : potential (f ∘ site) j - continuousInverse f (site j) =
      -(localEnergy (continuousInverse f) (f ∘ site) j - 0) := by
    rw [potential,lap,localEnergy]
    ring
  change |potential (f ∘ site) j - continuousInverse f (site j)| < ε
  rw [hr,abs_neg]
  exact (hn j).trans_lt (half_lt_self hε)

end

end QM.ManyBody.Torus.Ring.Inverse
