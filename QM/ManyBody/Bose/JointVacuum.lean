/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.InfiniteProduct

/-!
# Simultaneous squeezed vacua on the occupation basis

## Main results

* `exists_vacuum_iff` characterizes normalizability.
* `Vacuum.unique` proves uniqueness up to a single phase.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

/-- Simultaneous oscillator equations along every occupation fibre. -/
def Joint (t : ι → ℝ) (ψ : Config ι → ℂ) : Prop :=
  ∀ i m, m i = 0 → ∃ x z : Ladder,
    (∀ n, x n = ψ (Finsupp.single i n + m)) ∧ Actions x ((t i : ℂ) • z) z

def UnitState (ψ : Config ι → ℂ) : Prop := HasSum (fun m ↦ ‖ψ m‖ ^ 2) 1

def Vacuum (t : ι → ℝ) (ψ : Config ι → ℂ) : Prop := Joint t ψ ∧ UnitState ψ

variable {ψ φ : Config ι → ℂ}

lemma joint_scaled (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, t i < 1) (u : ℂ) :
    Joint t (fun m ↦ u * raw t m) := by
  intro i m hm
  obtain ⟨x,z,hx,h⟩ := coeff_actions (ht i) (hl i)
  refine ⟨(u * raw t m) • x, (u * raw t m) • z, fun n ↦ ?_, ?_⟩
  · dsimp only
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hx, raw_factor t i hm]
    ring
  · rw [smul_comm]
    exact h.smul _

lemma Joint.eq_raw (h : Joint t ψ) (m : Config ι) : ψ m = ψ 0 * raw t m := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i n m hi _ ih =>
    have hm := Finsupp.notMem_support_iff.mp hi
    obtain ⟨x,z,hx,ha⟩ := h i m hm
    rw [← hx, determine ha, hx, Finsupp.single_zero, zero_add, ih, raw_factor t i hm]
    ring

lemma Vacuum.ne_zero (h : Vacuum t ψ) : ψ 0 ≠ 0 := by
  intro he
  have hh : HasSum (fun m ↦ ‖ψ m‖ ^ 2) 0 := by
    refine hasSum_zero.congr_fun fun m ↦ ?_
    simp [h.1.eq_raw m, he]
  exact zero_ne_one (hh.unique h.2)

theorem Vacuum.unique (h : Vacuum t ψ) (k : Vacuum t φ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ m, φ m = u * ψ m := by
  let u := φ 0 / ψ 0
  have hu (m) : φ m = u * ψ m := by
    rw [h.1.eq_raw m, ← mul_assoc, div_mul_cancel₀ _ h.ne_zero, k.1.eq_raw m]
  refine ⟨u, ?_, hu⟩
  have hh : HasSum (fun m ↦ ‖φ m‖ ^ 2) (‖u‖ ^ 2 * 1) :=
    (HasSum.mul_left (‖u‖ ^ 2) h.2).congr_fun fun m ↦ by rw [hu, norm_mul, mul_pow]
  nlinarith [hh.unique k.2, norm_nonneg u]

def weight (t : ι → ℝ) := ∑' m, ‖raw t m‖ ^ 2

/-- Phase convention with a positive empty-configuration coefficient. -/
def state (t : ι → ℝ) (m : Config ι) := ((√(weight t) : ℝ) : ℂ)⁻¹ * raw t m

theorem state_vacuum (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) (hs : Summable fun i ↦ t i ^ 2) : Vacuum t (state t) := by
  refine ⟨joint_scaled ht (fun i ↦ (hu i).trans_lt hk) _, ?_⟩
  have h := product_summable ht hu hk hs
  have hp : 0 < weight t := h.tsum_pos (fun _ ↦ sq_nonneg _) 0 (by simp)
  have he : (weight t)⁻¹ * weight t = 1 := inv_mul_cancel₀ hp.ne'
  unfold UnitState
  rw [← he]
  refine (h.hasSum.mul_left _).congr_fun fun m ↦ ?_
  rw [state, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow, inv_pow, sq_sqrt hp.le]


lemma Vacuum.summable (h : Vacuum t ψ) : Summable fun i ↦ t i ^ 2 := by
  let e := fun i : ι ↦ Finsupp.single i (2 : ℕ)
  have he : Function.Injective e := by
    intro i j hij
    by_contra hn
    have := congrArg (fun m : Config ι ↦ m i) hij
    simp [e, hn] at this
  have hp := norm_pos_iff.mpr h.ne_zero
  have hs := (HasSum.summable h.2).comp_injective he
  refine (hs.mul_left (2 / ‖ψ 0‖ ^ 2)).congr fun i ↦ ?_
  have hi : raw t (e i) = coeff (t i) 2 := by
    simpa [e] using raw_factor t i (m := 0) rfl 2
  simp only [Function.comp_apply, h.1.eq_raw (e i), hi, norm_mul, mul_pow]
  have hc : ‖coeff (t i) 2‖ ^ 2 = t i ^ 2 / 2 := by
    norm_num [coeff, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt]
  rw [hc]
  field_simp

theorem exists_vacuum_iff (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) : (∃ ψ, Vacuum t ψ) ↔ Summable (fun i ↦ t i ^ 2) :=
  ⟨fun ⟨_,h⟩ ↦ h.summable, fun hs ↦ ⟨_, state_vacuum ht hu hk hs⟩⟩

end QM.ManyBody.BoseMode.Squeezing
