/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Winding
import Mathlib.Topology.Covering.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# What the continuity equation misses on a ring

Bond k runs from k to k+1. The transport polarization is the spatial
mean transfer in cell units modulo one. Its identification with a Berry
phase is a separate dynamical question.

## Main results

* `same_rates_iff` characterizes the undetectable current.
* `history` recovers all transfers from the density changes and a continuous
  polarization record starting with zero transfer.
* `endpoints` exhibits the integer ambiguity of an endpoint measurement.
-/

namespace QM.Finite.Pump

noncomputable section
open Set MeasureTheory

variable {L : ℕ} [NeZero L]

def rates (J : ZMod L → ℝ) (k : ZMod L) := J (k-1) - J k
def mean (J : ZMod L → ℝ) := (∑ k, J k) / L

theorem same_rates_iff (J K : ZMod L → ℝ) :
    rates J = rates K ↔ ∃ c : ℝ, ∀ k, J k = K k + c := by
  constructor
  · intro h
    have hh (n : ℕ) : J (n : ZMod L) = K (n : ZMod L) + (J 0 - K 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        have he := congrFun h ((n : ZMod L) + 1)
        rw [rates, rates, add_sub_cancel_right] at he
        linarith
    refine ⟨J 0 - K 0, fun k => ?_⟩
    simpa using hh k.val
  · rintro ⟨c,hc⟩
    ext k
    rw [rates, rates, hc, hc]
    ring

theorem one_bond {J K : ZMod L → ℝ} (h : rates J = rates K) (i : ZMod L) :
    J = K ↔ J i = K i := by
  refine ⟨fun he => congrFun he i, fun hi => ?_⟩
  obtain ⟨c,hc⟩ := (same_rates_iff J K).mp h
  ext k
  linarith [hc k, hc i]

theorem mean_shift (J : ZMod L → ℝ) (c : ℝ) :
    mean (fun k => J k + c) = mean J + c := by
  simp only [mean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, add_div]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne L : (L : ℝ) ≠ 0)]

theorem with_mean {J K : ZMod L → ℝ} (h : rates J = rates K) :
    J = K ↔ mean J = mean K := by
  refine ⟨congrArg mean, fun hi => ?_⟩
  obtain ⟨c,hc⟩ := (same_rates_iff J K).mp h
  rw [funext hc, mean_shift] at hi
  ext k
  linarith [hc k]

omit [NeZero L] in
theorem integrated_rates (J : ℝ → ZMod L → ℝ) (s t : ℝ)
    (hj : ∀ k, IntervalIntegrable (fun u => J u k) volume s t) (k : ZMod L) :
    rates (fun i => ∫ u in s..t, J u i) k = ∫ u in s..t, rates (J u) k := by
  simp only [rates]
  exact (intervalIntegral.integral_sub (hj _) (hj _)).symm

def polarization (J : ZMod L → ℝ) : AddCircle (1 : ℝ) := mean J

theorem history {s : Set ℝ} (hs : IsPreconnected s) (h0 : 0 ∈ s)
    (J K : ℝ → ZMod L → ℝ) (hj : ContinuousOn J s) (hk : ContinuousOn K s)
    (hj0 : J 0 = 0) (hk0 : K 0 = 0)
    (hr : ∀ t ∈ s, rates (J t) = rates (K t))
    (hp : ∀ t ∈ s, polarization (J t) = polarization (K t)) :
    EqOn J K s := by
  have hc : Continuous (mean (L := L)) := by unfold mean; fun_prop
  have he : EqOn (mean ∘ J) (mean ∘ K) s := by
    refine (AddCircle.isCoveringMap_coe (1 : ℝ)).eqOn_of_comp_eqOn hs
      (hc.comp_continuousOn hj) (hc.comp_continuousOn hk) (fun t ht => hp t ht) h0 ?_
    simp [hj0, hk0]
  exact fun t ht => (with_mean (hr t ht)).mpr (he ht)

theorem endpoints (J : ZMod L → ℝ) (n : ℤ) :
    rates (fun k => J k + n) = rates J ∧
    polarization (fun k => J k + n) = polarization J ∧
    mean (fun k => J k + n) - mean J = n := by
  refine ⟨(same_rates_iff _ _).mpr ⟨n, fun _ => rfl⟩, ?_, by rw [mean_shift]; ring⟩
  have h : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [show (n : ℝ) = n • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [polarization, mean_shift, AddCircle.coe_add, h, add_zero, polarization]

end

end QM.Finite.Pump
