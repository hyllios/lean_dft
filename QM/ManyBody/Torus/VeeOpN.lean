/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.VeeOp
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# The two-body operator `𝒱₀₁ = V_ee(x₁ - x₂)` on `N`-body coefficient functions

`(𝒱 c)(r⃗) = ∑_q V̂(q) ĉ(σ_q r⃗)` with `σ_q r⃗ = (r₁ - q, r₂ + q, r₃, …)` (`vonShift`), the
interaction between particles `1` and `2` (indices `0` and `1` here), for `N ≥ 2`. It preserves the
total momentum. In the coordinates `(ν, y)` with `y = r₁` and `ν` the other momenta with `r₂`
replaced by `r₁ + r₂` (`vonSplit`), `σ_q` is `y ↦ y - q`, so `𝒱` acts on each slice `ν` as the
one-body convolution `V̂ ⋆ ·` of `VeeOp.lean`. This gives, for real even `V̂ ∈ ℓ²` with the form
bound of Assumption 2.1:

* `von_summable`: the series defining `𝒱 c` converge absolutely for `c ∈ L²`;
* `von_bound`: `∑ W |𝒱 c|² ≤ C ∑ W (1 + |r₁|²) |c|²` for weights `W > 0` invariant under the
  transfers `σ_q` (functions of the total momentum);
* `von_dual`: `∑ (1 + |r₁|²)⁻¹ |𝒱 c|² ≤ C ‖c‖²₂`;
* `von_sym`: `⟨a, 𝒱 c⟩ = ⟨𝒱 a, c⟩` for `a` in `H¹` in `r₁` and `c ∈ L²`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Filter Set Topology Complex
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-- The momentum transfer `σ_q r⃗ = (r₁ - q, r₂ + q, r₃, …)` between particles `1` and `2`. -/
def vonShift (q : Mom D) (r : Fin N → Mom D) : Fin N → Mom D :=
  Function.update (Function.update r 0 (r 0 - q)) 1 (r 1 + q)

/-- The two-body operator `(𝒱 c)(r⃗) = ∑_q V̂(q) ĉ(σ_q r⃗)`. -/
noncomputable def vonOp (V : Fn D) (c : Wf N D) : Wf N D := fun r =>
  ∑' q, V q * c (vonShift q r)

variable (h01 : (1 : Fin N) ≠ 0)
include h01

/-- The slice coordinates `r⃗ ↦ (ν, r₁)`, with `ν j = r_j` for `j ≥ 3`, `ν 2 = r₁ + r₂`
(particle labels 1-based: `Fin` index `j.1 = 1` is particle 2). -/
def vonSplit : (Fin N → Mom D) ≃ ({j : Fin N // j ≠ 0} → Mom D) × Mom D where
  toFun r := (fun j => if j.1 = 1 then r 0 + r 1 else r j.1, r 0)
  invFun p := fun i => if h : i = 0 then p.2 else if i = 1 then p.1 ⟨1, h01⟩ - p.2 else p.1 ⟨i, h⟩
  left_inv r := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h1 : i = 1
      · subst h1; simp [h01]
      · simp [h0, h1]
  right_inv p := by
    obtain ⟨ν, y⟩ := p
    ext j
    · by_cases h1 : j.1 = 1
      · have hj : j = ⟨1, h01⟩ := Subtype.ext h1
        subst hj; simp [h01]
      · simp [h1, j.2]
    · simp

theorem vonSplit_symm_zero (ν : {j : Fin N // j ≠ 0} → Mom D) (y : Mom D) :
    (vonSplit h01).symm (ν, y) 0 = y := by
  simp [vonSplit]

/-- `σ_q` is `y ↦ y - q` in the slice coordinates. -/
theorem vonShift_vonSplit_symm (q : Mom D) (ν : {j : Fin N // j ≠ 0} → Mom D) (y : Mom D) :
    vonShift q ((vonSplit h01).symm (ν, y)) = (vonSplit h01).symm (ν, y - q) := by
  funext i
  simp only [vonShift, vonSplit, Equiv.coe_fn_symm_mk]
  by_cases h0 : i = 0
  · subst h0; simp [h01.symm]
  · by_cases h1 : i = 1
    · subst h1; simp [h01]; abel
    · simp [h0, h1]

/-- `σ_q` preserves the total momentum. -/
theorem totalMom_vonShift (q : Mom D) (r : Fin N → Mom D) :
    totalMom (vonShift q r) = totalMom r := by
  simp only [totalMom, vonShift]
  rw [von_sum_update, von_sum_update, Function.update_of_ne h01]
  abel

/-- Slices of an `ℓ²` function are `ℓ²`. -/
theorem von_slice_memL2 {c : Wf N D} (hc : MemL2N c) (ν : {j : Fin N // j ≠ 0} → Mom D) :
    MemL2 (fun y => c ((vonSplit h01).symm (ν, y))) := by
  have h := ((vonSplit h01).symm.summable_iff (f := fun r => ‖c r‖ ^ 2)).mpr hc
  exact h.prod_factor ν

/-- In slice coordinates, `𝒱` is the one-body convolution. -/
theorem vonOp_vonSplit_symm (V : Fn D) (c : Wf N D) (ν : {j : Fin N // j ≠ 0} → Mom D)
    (y : Mom D) :
    vonOp V c ((vonSplit h01).symm (ν, y)) =
      keConv V (fun x => c ((vonSplit h01).symm (ν, x))) y := by
  simp only [vonOp, keConv, vonShift_vonSplit_symm h01]

/-- **`𝒱 c` is well defined**: its series converge absolutely for `V̂, c ∈ ℓ²`. -/
theorem von_summable {V : Fn D} (hV : MemL2 V) {c : Wf N D} (hc : MemL2N c)
    (r : Fin N → Mom D) : Summable fun q => V q * c (vonShift q r) := by
  obtain ⟨ν, y⟩ := vonSplit h01 r
  have hr : r = (vonSplit h01).symm (vonSplit h01 r) := ((vonSplit h01).symm_apply_apply r).symm
  set p := vonSplit h01 r
  rw [hr]
  simp only [vonShift_vonSplit_symm h01]
  exact Summable.of_norm (vo_summable_conv hV (von_slice_memL2 h01 hc p.1) p.2).1

/-- `𝒱` is additive. -/
theorem vonOp_sub {V : Fn D} (hV : MemL2 V) {a b : Wf N D} (ha : MemL2N a) (hb : MemL2N b) :
    vonOp V (a - b) = vonOp V a - vonOp V b := by
  funext r
  simp only [vonOp, Pi.sub_apply, mul_sub]
  exact (von_summable h01 hV ha r).tsum_sub (von_summable h01 hV hb r)

/-- Transport of a sum to slice coordinates. -/
theorem von_tsum_split {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {F : (Fin N → Mom D) → α} (hF : Summable fun r => ‖F r‖) :
    (∀ ν, Summable fun y => F ((vonSplit h01).symm (ν, y))) ∧
      ∑' r, F r = ∑' ν, ∑' y, F ((vonSplit h01).symm (ν, y)) := by
  have h := ((vonSplit h01).symm.summable_iff (f := fun r => ‖F r‖)).mpr hF
  have h' : Summable fun p => F ((vonSplit h01).symm p) := Summable.of_norm h
  refine ⟨fun ν => h'.prod_factor ν, ?_⟩
  rw [← (vonSplit h01).symm.tsum_eq]
  exact h'.tsum_prod

/-- Transport of a nonnegative summable family to slice coordinates. -/
theorem von_tsum_split_nonneg {F : (Fin N → Mom D) → ℝ} (h0 : ∀ r, 0 ≤ F r) (hF : Summable F) :
    (∀ ν, Summable fun y => F ((vonSplit h01).symm (ν, y))) ∧
      (Summable fun ν => ∑' y, F ((vonSplit h01).symm (ν, y))) ∧
      ∑' r, F r = ∑' ν, ∑' y, F ((vonSplit h01).symm (ν, y)) := by
  have hn : Summable fun r => ‖F r‖ := hF.congr fun r => (Real.norm_of_nonneg (h0 r)).symm
  obtain ⟨h1, h2⟩ := von_tsum_split h01 hn
  have h := ((vonSplit h01).symm.summable_iff (f := F)).mpr hF
  exact ⟨h1, h.prod, h2⟩

/-- Summability on slices gives summability on `(Fin N → Mom D)`, for nonnegative families. -/
theorem von_summable_of_slices {G : (Fin N → Mom D) → ℝ} (h0 : ∀ r, 0 ≤ G r)
    (h1 : ∀ ν, Summable fun y => G ((vonSplit h01).symm (ν, y)))
    (h2 : Summable fun ν => ∑' y, G ((vonSplit h01).symm (ν, y))) : Summable G := by
  have h : Summable fun p => G ((vonSplit h01).symm p) :=
    (summable_prod_of_nonneg (fun p => h0 _)).mpr ⟨h1, h2⟩
  exact ((vonSplit h01).symm.summable_iff (f := G)).mp h

section Bounds

variable {V : Fn D} (hreal : ∀ q, conj (V q) = V q) (heven : ∀ q, V (-q) = V q)
  (hV : MemL2 V) {C : ℝ} (hC0 : 0 ≤ C) (hC : VoFormBound V C)
include hreal heven hV hC0 hC

/-- **`𝒱 : H¹ → L²` with invariant weights**: for `W > 0` with `W ∘ σ_q = W`,
`∑ W |𝒱 c|² ≤ C ∑ W (1 + |r₁|²) |c|²`. -/
theorem von_bound {W : (Fin N → Mom D) → ℝ} (hW : ∀ r, 0 < W r)
    (hWinv : ∀ q r, W (vonShift q r) = W r) {c : Wf N D}
    (hc : Summable fun r => W r * ((1 + kSq (r 0)) * ‖c r‖ ^ 2)) :
    Summable (fun r => W r * ‖vonOp V c r‖ ^ 2) ∧
      ∑' r, W r * ‖vonOp V c r‖ ^ 2 ≤ C * ∑' r, W r * ((1 + kSq (r 0)) * ‖c r‖ ^ 2) := by
  have hWν : ∀ ν y, W ((vonSplit h01).symm (ν, y)) = W ((vonSplit h01).symm (ν, 0)) := fun ν y => by
    rw [← hWinv y, vonShift_vonSplit_symm h01, sub_self]
  have hH0 : ∀ r, 0 ≤ W r * ((1 + kSq (r 0)) * ‖c r‖ ^ 2) := fun r =>
    mul_nonneg (hW r).le (mul_nonneg (bracket_pos _).le (sq_nonneg _))
  obtain ⟨hs1, hs2, hsum⟩ := von_tsum_split_nonneg h01 hH0 hc
  -- each slice of `c` is in `H¹`
  have hslice : ∀ ν, MemHs 1 (fun y => c ((vonSplit h01).symm (ν, y))) := fun ν => by
    have h := (hs1 ν).mul_left (W ((vonSplit h01).symm (ν, 0)))⁻¹
    have hw := hW ((vonSplit h01).symm (ν, 0))
    refine (h.congr fun y => ?_)
    simp only [hWν ν y, vonSplit_symm_zero h01, pow_one]
    field_simp
  have hG0 : ∀ r, 0 ≤ W r * ‖vonOp V c r‖ ^ 2 := fun r => mul_nonneg (hW r).le (sq_nonneg _)
  have hGs : ∀ ν, Summable fun y =>
      W ((vonSplit h01).symm (ν, y)) * ‖vonOp V c ((vonSplit h01).symm (ν, y))‖ ^ 2 :=
    fun ν => by
      simp only [hWν ν, vonOp_vonSplit_symm h01]
      exact (vo_form_ext hreal heven hV hC0 hC (hslice ν)).1.mul_left _
  have hGle : ∀ ν, ∑' y, W ((vonSplit h01).symm (ν, y))
        * ‖vonOp V c ((vonSplit h01).symm (ν, y))‖ ^ 2 ≤
      C * ∑' y, W ((vonSplit h01).symm (ν, y)) * ((1 + kSq ((vonSplit h01).symm (ν, y) 0))
        * ‖c ((vonSplit h01).symm (ν, y))‖ ^ 2) :=
    fun ν => by
      simp only [hWν ν, vonOp_vonSplit_symm h01, vonSplit_symm_zero h01, tsum_mul_left]
      have := (vo_form_ext hreal heven hV hC0 hC (hslice ν)).2
      have hw := (hW ((vonSplit h01).symm (ν, 0))).le
      nlinarith
  have hGo : Summable fun ν => ∑' y, W ((vonSplit h01).symm (ν, y))
      * ‖vonOp V c ((vonSplit h01).symm (ν, y))‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun ν => tsum_nonneg fun y => hG0 _) hGle (hs2.mul_left C)
  have hG := von_summable_of_slices h01 hG0 hGs hGo
  refine ⟨hG, ?_⟩
  rw [(von_tsum_split_nonneg h01 hG0 hG).2.2, hsum, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hGle hGo (hs2.mul_left C)

/-- **`𝒱 : L² → H⁻¹` in `r₁`**: `∑ (1 + |r₁|²)⁻¹ |𝒱 c|² ≤ C ‖c‖²₂`. -/
theorem von_dual {c : Wf N D} (hc : MemL2N c) :
    Summable (fun r => (1 + kSq (r 0))⁻¹ * ‖vonOp V c r‖ ^ 2) ∧
      ∑' r, (1 + kSq (r 0))⁻¹ * ‖vonOp V c r‖ ^ 2 ≤ C * normL2SqN c := by
  have hH0 : ∀ r, 0 ≤ ‖c r‖ ^ 2 := fun r => sq_nonneg _
  obtain ⟨hs1, hs2, hsum⟩ := von_tsum_split_nonneg h01 hH0 hc
  have hG0 : ∀ r, 0 ≤ (1 + kSq (r 0))⁻¹ * ‖vonOp V c r‖ ^ 2 := fun r =>
    mul_nonneg (inv_nonneg.mpr (bracket_pos _).le) (sq_nonneg _)
  have hGs : ∀ ν, Summable fun y =>
      (1 + kSq ((vonSplit h01).symm (ν, y) 0))⁻¹
        * ‖vonOp V c ((vonSplit h01).symm (ν, y))‖ ^ 2 := fun ν => by
    simp only [vonOp_vonSplit_symm h01, vonSplit_symm_zero h01]
    exact (vo_dual_bound hreal heven hV hC0 hC (von_slice_memL2 h01 hc ν)).1
  have hGle : ∀ ν, ∑' y, (1 + kSq ((vonSplit h01).symm (ν, y) 0))⁻¹
        * ‖vonOp V c ((vonSplit h01).symm (ν, y))‖ ^ 2 ≤
      C * ∑' y, ‖c ((vonSplit h01).symm (ν, y))‖ ^ 2 := fun ν => by
    simp only [vonOp_vonSplit_symm h01, vonSplit_symm_zero h01]
    exact (vo_dual_bound hreal heven hV hC0 hC (von_slice_memL2 h01 hc ν)).2
  have hGo := Summable.of_nonneg_of_le (fun ν => tsum_nonneg fun y => hG0 _) hGle
    (hs2.mul_left C)
  have hG := von_summable_of_slices h01 hG0 hGs hGo
  refine ⟨hG, ?_⟩
  rw [(von_tsum_split_nonneg h01 hG0 hG).2.2, normL2SqN, hsum, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hGle hGo (hs2.mul_left C)

/-- **Symmetry of `𝒱`**: `∑ conj a · 𝒱 c = ∑ conj (𝒱 a) · c` for `a` in `H¹` in `r₁` and
`c ∈ L²`, both series absolutely convergent. -/
theorem von_sym {a c : Wf N D} (ha : Summable fun r => (1 + kSq (r 0)) * ‖a r‖ ^ 2)
    (hc : MemL2N c) :
    Summable (fun r => ‖conj (a r) * vonOp V c r‖) ∧
      Summable (fun r => ‖conj (vonOp V a r) * c r‖) ∧
      ∑' r, conj (a r) * vonOp V c r = ∑' r, conj (vonOp V a r) * c r := by
  have h1 := vo_cs (w := fun r : Fin N → Mom D => 1 + kSq (r 0)) (fun r => bracket_pos _)
    (u := a) (v := vonOp V c) ha (von_dual h01 hreal heven hV hC0 hC hc).1
  have hVa := (von_bound h01 hreal heven hV hC0 hC (W := fun _ => 1) (fun _ => one_pos)
    (fun _ _ => rfl) (c := a) (by simpa using ha)).1
  have h2 := vo_cs (w := fun _ : Fin N → Mom D => (1 : ℝ)) (fun _ => one_pos)
    (u := vonOp V a) (v := c) (by simpa using hVa) (by simpa [MemL2N] using hc)
  refine ⟨h1.1, h2.1, ?_⟩
  rw [(von_tsum_split h01 h1.1).2, (von_tsum_split h01 h2.1).2]
  refine tsum_congr fun ν => ?_
  have haν : MemHs 1 (fun y => a ((vonSplit h01).symm (ν, y))) := by
    have h := (((vonSplit h01).symm.summable_iff
      (f := fun r => (1 + kSq (r 0)) * ‖a r‖ ^ 2)).mpr ha).prod_factor ν
    simpa [MemHs, vonSplit_symm_zero h01] using h
  simp only [vonOp_vonSplit_symm h01]
  exact vo_sym hreal heven hV hC0 hC haν (von_slice_memL2 h01 hc ν)

end Bounds

end QM.ManyBody.Torus
