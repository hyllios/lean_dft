/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Compact
import DFT.Scope.Photon.Variation

/-!
# Lower semicontinuity of the coupled photon energy

Add the electronic hopping constant to make all three quadratic
terms nonnegative. Their finite partial sums pass to the limit.

## Main results

* `energy_lower` gives the variational lower bound at a limit state.
* `number_bound` controls the lowered orbitals from an upper energy bound.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def positive (t g : ℝ) (s : State) (N : ℕ) :=
  t * partialMass (s.1.amp - s.2.amp) N +
    partialMass (s.1.lower + g • s.1.amp) N + partialMass (s.2.lower + (-g) • s.2.amp) N

lemma positive_form (t g w : ℝ) (s : State) :
    energy t g w 0 s + t*mass s - w*imbalance s =
      t*‖s.1.amp-s.2.amp‖^2 +
      ‖s.1.lower + g • s.1.amp‖^2 + ‖s.2.lower + (-g) • s.2.amp‖^2 := by
  rw [norm_sub_sq_real,energy,internal,mass]
  ring

lemma positive_limit (t g w : ℝ) (s : State) :
    Tendsto (positive t g s) atTop (𝓝 (energy t g w 0 s + t*mass s - w*imbalance s)) := by
  rw [positive_form]
  exact ((((mass_series _).tendsto_sum_nat.const_mul _).add
    (mass_series _).tendsto_sum_nat).add (mass_series _).tendsto_sum_nat)

variable {s : ℕ → State} {x : State} {t g w E : ℝ}

lemma Converges.shift {u : ℕ → Orbital} {a : Orbital} (h : Converges u a) (b : ℝ) :
    Pointwise (fun k => (u k).lower + b • (u k).amp) (a.lower + b • a.amp) := by
  intro i
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply]
  exact (h.lower i).add ((h.amp i).const_smul _)

theorem energy_lower (ht : 0 < t)
    (ha : Converges (fun k => (s k).1) x.1) (hb : Converges (fun k => (s k).2) x.2)
    (he : Tendsto (fun k => energy t g w 0 (s k)) atTop (𝓝 E)) :
    energy t g w 0 x ≤ E := by
  have hd : Pointwise (fun k => (s k).1.amp - (s k).2.amp) (x.1.amp - x.2.amp) :=
    fun i => (ha.amp i).sub (hb.amp i)
  suffices hh : energy t g w 0 x + t*mass x - w*imbalance x ≤
      E + t*mass x - w*imbalance x by linarith
  apply le_of_tendsto (positive_limit t g w x)
  filter_upwards with N
  have hl := (((partial_limit hd N).const_mul t).add
    (partial_limit (ha.shift g) N)).add (partial_limit (hb.shift (-g)) N)
  have hr := (he.add ((ha.prob.add hb.prob).const_mul t)).sub
    ((ha.prob.sub hb.prob).const_mul w)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with k
  change positive t g (s k) N ≤ energy t g w 0 (s k) + t*mass (s k) - w*imbalance (s k)
  rw [positive_form]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (partial_le _ _) ht.le)
    (partial_le _ _)) (partial_le _ _)

lemma amp_bounds {u : State} (h : mass u = 1) :
    ‖u.1.amp‖ ≤ 1 ∧ ‖u.2.amp‖ ≤ 1 ∧ |imbalance u| ≤ 1 := by
  unfold mass at h
  simp only [imbalance,abs_le]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg ‖u.1.amp‖,sq_nonneg ‖u.2.amp‖]

lemma cost_bound (b : ℝ) {a u : Ladder} {C : ℝ} (ha : ‖a‖ ≤ 1) (hh : ‖u + b • a‖ ^ 2 ≤ C) :
    ‖u‖ ≤ √C + |b| := by
  have hl : ‖u+b • a‖ ≤ √C := by
    simpa using Real.sqrt_le_sqrt hh
  have hr : ‖b • a‖ ≤ |b| := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg b)
  have hn := norm_sub_le (u+b • a) (b • a)
  rw [add_sub_cancel_right] at hn
  exact hn.trans (add_le_add hl hr)

theorem number_bound (ht : 0 < t) {u : State} (hm : mass u = 1) (he : energy t g w 0 u ≤ E) :
    ‖u.1.lower‖ ≤ √(E+t+|w|) + |g| ∧ ‖u.2.lower‖ ≤ √(E+t+|w|) + |g| := by
  obtain ⟨ha,hb,hz⟩ := amp_bounds hm
  have hl : -(w*imbalance u) ≤ |w| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left hz (abs_nonneg w)
  have hr := positive_form t g w u
  rw [hm] at hr
  have hp := mul_nonneg ht.le (sq_nonneg ‖u.1.amp-u.2.amp‖)
  constructor
  · apply cost_bound g ha
    linarith [sq_nonneg ‖u.2.lower + (-g) • u.2.amp‖]
  rw [← abs_neg g]
  apply cost_bound (-g) hb
  linarith [sq_nonneg ‖u.1.lower + g • u.1.amp‖]

end
end DFT.Scope.Photon
