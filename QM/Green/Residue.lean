/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Residues of finite Lehmann sums

A finite Lehmann sum `Σ_k W_k / (z - ω_k)` (real poles `ω_k`, matrix weights `W_k`) is determined
on the upper half plane by its residues: the residue at a real `x` is the limit of
`iη · G(x + iη)` as `η → 0⁺`. Consequently every weighted total weight `Σ_k g(ω_k) W_k` is
determined by `G`, and with positive semidefinite weights so is the total weight below a gap.

## Main definitions

* `res ω W x`: the residue `Σ_{ω_k = x} W_k` at `x`.

## Main results

* `residue_eq_of_lehmann`: two Lehmann sums that agree on the upper half plane have the same
  residue at every real point.
* `residue_eq_of_two_pole`: the same for two-pole sums, written out.
* `sum_smul_eq_of_lehmann`: they have the same `g`-weighted total weight, for every `g`.
* `eq_of_sum_lt_of_trace`: the gap argument; positive semidefinite weights below `μ` and `μ'` with
  equal traces are equal.
-/

universe u

namespace QM.Green

open Matrix Complex Filter Topology
open scoped ComplexOrder

variable {M : ℕ}

/-- The residue at `x` of `Σ_k W_k / (z - ω_k)`. -/
noncomputable def res {ι : Type*} [Fintype ι] (ω : ι → ℝ) (W : ι → Matrix (Fin M) (Fin M) ℂ)
    (x : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ k, (if ω k = x then (1 : ℂ) else 0) • W k

lemma posSemidef_res {ι : Type*} [Fintype ι] {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k, (W k).PosSemidef) (x : ℝ) : (res ω W x).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  split_ifs
  · rw [one_smul]; exact hW k
  · rw [zero_smul]; exact PosSemidef.zero

/-- The residue of a two-pole sum. -/
lemma res_two (p q : ℝ) (A B : Matrix (Fin M) (Fin M) ℂ) (x : ℝ) :
    res ![p, q] ![A, B] x = (if p = x then A else 0) + (if q = x then B else 0) := by
  rw [res, Fin.sum_univ_two]
  by_cases hp : p = x <;> by_cases hq : q = x <;> simp [hp, hq]

lemma res_two_left {p q : ℝ} (hpq : p ≠ q) (A B : Matrix (Fin M) (Fin M) ℂ) :
    res ![p, q] ![A, B] p = A := by
  simp [res_two, hpq.symm]

lemma res_two_right {p q : ℝ} (hpq : p ≠ q) (A B : Matrix (Fin M) (Fin M) ℂ) :
    res ![p, q] ![A, B] q = B := by
  simp [res_two, hpq]

lemma mem_of_res_two_ne {p q x : ℝ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (h : res ![p, q] ![A, B] x ≠ 0) : x = p ∨ x = q := by
  by_contra hc
  push Not at hc
  exact h (by simp [res_two, Ne.symm hc.1, Ne.symm hc.2])

/-- A two-pole sum as a Lehmann sum over `Fin 2`. -/
lemma lehmann_two (p q : ℝ) (A B : Matrix (Fin M) (Fin M) ℂ) (z : ℂ) :
    ∑ k, (z - ((![p, q] k : ℝ) : ℂ))⁻¹ • ![A, B] k = (z - p)⁻¹ • A + (z - q)⁻¹ • B := by
  rw [Fin.sum_univ_two]; rfl

lemma tendsto_residue (a x : ℝ) :
    Tendsto (fun η : ℝ => (I * η) * ((x : ℂ) + I * η - a)⁻¹) (𝓝[>] 0)
      (𝓝 (if a = x then 1 else 0)) := by
  by_cases hax : a = x
  · subst hax
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
    rw [show (a : ℂ) + I * η - a = I * η by ring, mul_inv_cancel₀ hη0]
  · rw [ite_eq_right hax]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hne : ((x : ℂ) + I * ((0 : ℝ) : ℂ) - a) ≠ 0 := by
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hax)
    have hc : ContinuousAt (fun η : ℝ => (I * η) * ((x : ℂ) + I * η - a)⁻¹) 0 := by
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) hne)
    simpa using hc.tendsto

lemma tendsto_residue_sum {ν : Type*} [Fintype ν] (ω : ν → ℝ)
    (W : ν → Matrix (Fin M) (Fin M) ℂ) (x : ℝ) :
    Tendsto (fun η : ℝ => ∑ k, ((I * η) * ((x : ℂ) + I * η - ω k)⁻¹) • W k) (𝓝[>] 0)
      (𝓝 (res ω W x)) :=
  tendsto_finsetSum _ fun k _ => (tendsto_residue (ω k) x).smul_const (W k)

/-- The upper-half-plane values of a finite Lehmann Green's function determine its residue. -/
theorem tendsto_residue_of_lehmann {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    {W : ι → Matrix (Fin M) (Fin M) ℂ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k) (x : ℝ) :
    Tendsto (fun η : ℝ => (I * η) • G (x + I * η)) (𝓝[>] 0) (𝓝 (res ω W x)) := by
  refine (tendsto_residue_sum ω W x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [hG _ (by simpa using hη), Finset.smul_sum]
  simp only [smul_smul]

/-- **Uniqueness of the residues of a Lehmann sum**: if two finite sums `Σ_k W_k/(z - ω_k)` agree
on the upper half plane, then at every real `x` the weights of the poles at `x` add up to the same
matrix. -/
theorem residue_eq_of_lehmann {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l) (x : ℝ) :
    res ω W x = res ω' W' x := by
  refine tendsto_nhds_unique (tendsto_residue_sum ω W x)
    ((tendsto_residue_sum ω' W' x).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  have h := congrArg (fun A => (I * η : ℂ) • A) (hG ((x : ℂ) + I * η) (by simpa using hη))
  simp only [Finset.smul_sum, smul_smul] at h
  exact h.symm

/-- Two-pole Green's functions that agree on the upper half plane have the same residues. -/
theorem residue_eq_of_two_pole {a b a' b' : ℝ} {P Q P' Q' : Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im →
      (z - a)⁻¹ • P + (z - b)⁻¹ • Q = (z - a')⁻¹ • P' + (z - b')⁻¹ • Q') (x : ℝ) :
    res ![a, b] ![P, Q] x = res ![a', b'] ![P', Q'] x :=
  residue_eq_of_lehmann (fun z hz => by rw [lehmann_two, lehmann_two]; exact hG z hz) x

/-- A `g`-weighted total weight, written through the residues at the points of any finite set
containing all poles. -/
lemma sum_smul_eq_sum_res {ν : Type*} [Fintype ν] (g : ℝ → ℂ) (ω : ν → ℝ)
    (W : ν → Matrix (Fin M) (Fin M) ℂ) {T : Finset ℝ} (hT : ∀ k, ω k ∈ T) :
    ∑ k, g (ω k) • W k = ∑ y ∈ T, g y • res ω W y := by
  simp_rw [res, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (ω k)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (hT k) h

/-- Two Lehmann sums that agree on the upper half plane have the same `g`-weighted total weight,
for every function `g` of the pole position. -/
theorem sum_smul_eq_of_lehmann {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l) (g : ℝ → ℂ) :
    ∑ k, g (ω k) • W k = ∑ l, g (ω' l) • W' l := by
  classical
  set T := Finset.univ.image ω ∪ Finset.univ.image ω'
  rw [sum_smul_eq_sum_res g ω W (T := T) (fun k => by simp [T]),
    sum_smul_eq_sum_res g ω' W' (T := T) (fun k => by simp [T])]
  exact Finset.sum_congr rfl fun y _ => by rw [residue_eq_of_lehmann hG y]

/-- **The gap argument**: if two Lehmann sums with positive semidefinite weights agree, their
weights below `μ` add up to `A` and below `μ'` to `A'`, and `tr A = tr A'`, then `A = A'`. (For
`μ ≤ μ'`, `A' - A` is the positive semidefinite weight in `[μ, μ')`, of trace `0`.) -/
theorem eq_of_sum_lt_of_trace {ι κ : Type u} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ k, (W k).PosSemidef) (hW' : ∀ l, (W' l).PosSemidef)
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l)
    {μ μ' : ℝ} {A A' : Matrix (Fin M) (Fin M) ℂ}
    (hA : ∑ k, (if ω k < μ then (1 : ℂ) else 0) • W k = A)
    (hA' : ∑ l, (if ω' l < μ' then (1 : ℂ) else 0) • W' l = A') (htr : A.trace = A'.trace) :
    A = A' := by
  -- reduce to the case `μ ≤ μ'`
  wlog hμ : μ ≤ μ' generalizing ι κ ω W ω' W' μ μ' A A'
  · exact (this hW' hW (fun z hz => (hG z hz).symm) hA' hA htr.symm (le_of_not_ge hμ)).symm
  rw [← sum_smul_eq_of_lehmann hG (fun y => if y < μ' then (1 : ℂ) else 0)] at hA'
  set D := ∑ k, (if μ ≤ ω k ∧ ω k < μ' then (1 : ℂ) else 0) • W k
  have hD : A' = A + D := by
    rw [← hA, ← hA', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    congr 1
    by_cases h1 : ω k < μ
    · simp [h1, lt_of_lt_of_le h1 hμ, not_le.mpr h1]
    · by_cases h2 : ω k < μ' <;> simp [h1, h2, not_lt.mp h1]
  have hDpsd : D.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun k _ => ?_
    split_ifs
    · rw [one_smul]; exact hW k
    · rw [zero_smul]; exact PosSemidef.zero
  have hD0 : D.trace = 0 := by
    have := congrArg trace hD
    rw [trace_add, ← htr] at this
    linear_combination -this
  rw [hD, (hDpsd.trace_eq_zero_iff).mp hD0, add_zero]

end QM.Green
