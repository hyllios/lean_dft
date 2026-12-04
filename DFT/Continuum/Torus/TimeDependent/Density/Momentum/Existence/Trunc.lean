/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Compactness
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.ForceBalance
import Mathlib.Analysis.InnerProductSpace.PiL2
import ForMathlib.Analysis.Fourier.TorusMomenta

/-!
# The momentum cutoff for the proof of Lemma 3.9 (existence for the `U_Ψ` equation)

The regularized problem of Lemma 3.6 of arXiv:2611.22942 lives on a finite-dimensional space.
The paper uses the spectral projection `Π_L = 1(H₀ ≤ L)`; here we use the momentum cutoff
`P_S`, the indicator of a finite set `S` of `N`-body momenta (for instance `S_n = {|p⃗|² ≤ n}`,
`nxS`). Functions supported in `S` are identified with the Euclidean space `ℂ^S` (`NxE S`) through
the extension by zero (`nxExt`) and the restriction (`nxRes`).

## Main results

* `nxS`, `nxProj`, `NxSupp`: the cutoff sets, the cutoff and finitely supported functions.
* `NxSupp.memHsN`, `NxSupp.memH12`, `NxSupp.memL2N`: finitely supported functions lie in every
  Sobolev class.
* `nx_inner_res`, `nx_norm_sq`: the inner product and norm of `ℂ^S` are those of `L²(Λ^N)`.
* `nx_norm_coeff_potAct_le`: one coefficient of `∑ⱼ W(x_j) Φ` is at most `N ‖Ŵ‖₂ ‖Φ‖₂`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Cutoff sets and finitely supported functions -/

/-- The momentum cutoff set `S_n = {p⃗ : |p⃗|² ≤ n}`. -/
noncomputable def nxS (n : ℕ) : Finset (Fin N → Mom D) := (finite_kSqN_le (n : ℝ)).toFinset

theorem nx_mem_nxS {n : ℕ} {p : Fin N → Mom D} : p ∈ nxS n ↔ kSqN p ≤ n := by
  simp [nxS]

/-- The cutoff `P_S Φ = 1_S Φ`. -/
def nxProj (S : Finset (Fin N → Mom D)) (Φ : Wf N D) : Wf N D := fun p => if p ∈ S then Φ p else 0

/-- `Φ` vanishes outside `S`. -/
def NxSupp (S : Finset (Fin N → Mom D)) (Φ : Wf N D) : Prop := ∀ p, p ∉ S → Φ p = 0

theorem nx_supp_proj (S : Finset (Fin N → Mom D)) (Φ : Wf N D) : NxSupp S (nxProj S Φ) :=
  fun p hp => by simp [nxProj, hp]

theorem nx_proj_of_supp {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) :
    nxProj S Φ = Φ := by
  funext p
  by_cases hp : p ∈ S
  · simp [nxProj, hp]
  · simp [nxProj, hp, h p hp]

theorem NxSupp.sub {S : Finset (Fin N → Mom D)} {Φ Ψ : Wf N D} (hΦ : NxSupp S Φ)
    (hΨ : NxSupp S Ψ) : NxSupp S (Φ - Ψ) := fun p hp => by simp [hΦ p hp, hΨ p hp]

theorem NxSupp.add {S : Finset (Fin N → Mom D)} {Φ Ψ : Wf N D} (hΦ : NxSupp S Φ)
    (hΨ : NxSupp S Ψ) : NxSupp S (Φ + Ψ) := fun p hp => by simp [hΦ p hp, hΨ p hp]

theorem NxSupp.smul {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (hΦ : NxSupp S Φ) (c : ℂ) :
    NxSupp S (c • Φ) := fun p hp => by simp [hΦ p hp]

/-- A weighted series of a finitely supported function converges. -/
theorem NxSupp.summable {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ)
    (w : (Fin N → Mom D) → ℝ) : Summable fun p => w p * ‖Φ p‖ ^ 2 :=
  summable_of_ne_finset_zero (s := S) fun p hp => by simp [h p hp]

theorem NxSupp.memHsN {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) (s : ℕ) :
    MemHsN s Φ := h.summable _

theorem NxSupp.memH12 {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) :
    MemH12 Φ := h.summable _

theorem NxSupp.memL2N {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ) :
    MemL2N Φ := (h.summable fun _ => 1).congr fun _ => one_mul _

/-- A weighted norm of a finitely supported function is a finite sum. -/
theorem NxSupp.tsum_eq {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ)
    (w : (Fin N → Mom D) → ℝ) : ∑' p, w p * ‖Φ p‖ ^ 2 = ∑ p ∈ S, w p * ‖Φ p‖ ^ 2 :=
  tsum_eq_sum fun p hp => by simp [h p hp]

/-- `⟨Φ, Y⟩` is a finite sum when `Φ` is finitely supported. -/
theorem NxSupp.innerN_eq {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ)
    (Y : Wf N D) : innerN Φ Y = ∑ p ∈ S, conj (Φ p) * Y p :=
  tsum_eq_sum fun p hp => by simp [h p hp]

theorem NxSupp.summable_inner {S : Finset (Fin N → Mom D)} {Φ : Wf N D} (h : NxSupp S Φ)
    (Y : Wf N D) : Summable fun p => conj (Φ p) * Y p :=
  summable_of_ne_finset_zero (s := S) fun p hp => by simp [h p hp]

/-- The `L²` norm of the cutoff is at most the `L²` norm. -/
theorem nx_normL2SqN_proj_le (S : Finset (Fin N → Mom D)) {Φ : Wf N D} (hΦ : MemL2N Φ) :
    normL2SqN (nxProj S Φ) ≤ normL2SqN Φ := by
  refine Summable.tsum_le_tsum (fun p => ?_) ((nx_supp_proj S Φ).memL2N) hΦ
  by_cases hp : p ∈ S <;> simp [nxProj, hp]

/-! ## The Euclidean space `ℂ^S` -/

/-- Functions on `S`, with the `ℓ²` inner product. -/
abbrev NxE (S : Finset (Fin N → Mom D)) := EuclideanSpace ℂ S

/-- Extension by zero `ℂ^S → L²(Λ^N)`. -/
noncomputable def nxExt (S : Finset (Fin N → Mom D)) (x : NxE S) : Wf N D := fun p =>
  if h : p ∈ S then x ⟨p, h⟩ else 0

/-- Restriction `L²(Λ^N) → ℂ^S`. -/
noncomputable def nxRes (S : Finset (Fin N → Mom D)) (Φ : Wf N D) : NxE S :=
  WithLp.toLp 2 fun i => Φ i.1

variable {S : Finset (Fin N → Mom D)}

@[simp] theorem nxRes_apply (Φ : Wf N D) (i : S) : nxRes S Φ i = Φ i.1 := rfl

theorem nx_supp_ext (x : NxE S) : NxSupp S (nxExt S x) := fun p hp => by simp [nxExt, hp]

theorem nxExt_apply_mem (x : NxE S) (i : S) : nxExt S x i.1 = x i := by
  simp [nxExt, i.2]

theorem nxRes_ext (x : NxE S) : nxRes S (nxExt S x) = x := by
  ext i
  simp [nxExt_apply_mem]

theorem nxExt_res (Φ : Wf N D) : nxExt S (nxRes S Φ) = nxProj S Φ := by
  funext p
  by_cases hp : p ∈ S <;> simp [nxExt, nxProj, hp]

theorem nxExt_res_of_supp {Φ : Wf N D} (h : NxSupp S Φ) : nxExt S (nxRes S Φ) = Φ := by
  rw [nxExt_res, nx_proj_of_supp h]

theorem nxExt_add (x y : NxE S) : nxExt S (x + y) = nxExt S x + nxExt S y := by
  funext p; by_cases hp : p ∈ S <;> simp [nxExt, hp]

theorem nxExt_sub (x y : NxE S) : nxExt S (x - y) = nxExt S x - nxExt S y := by
  funext p; by_cases hp : p ∈ S <;> simp [nxExt, hp]

theorem nxExt_smul (c : ℂ) (x : NxE S) : nxExt S (c • x) = c • nxExt S x := by
  funext p; by_cases hp : p ∈ S <;> simp [nxExt, hp]

theorem nxRes_sub (Φ Ψ : Wf N D) : nxRes S (Φ - Ψ) = nxRes S Φ - nxRes S Ψ := by
  ext i; simp

theorem nxRes_add (Φ Ψ : Wf N D) : nxRes S (Φ + Ψ) = nxRes S Φ + nxRes S Ψ := by
  ext i; simp

theorem nxRes_smul (c : ℂ) (Φ : Wf N D) : nxRes S (c • Φ) = c • nxRes S Φ := by
  ext i; simp

/-- The inner product of `ℂ^S` is the `L²(Λ^N)` pairing. -/
theorem nx_inner_res (x : NxE S) (Φ : Wf N D) :
    inner ℂ x (nxRes S Φ) = innerN (nxExt S x) Φ := by
  rw [(nx_supp_ext x).innerN_eq, PiLp.inner_apply, ← nx_sum_subtype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nxExt_apply_mem, nxRes_apply, RCLike.inner_apply, mul_comm]

theorem nx_inner_eq (x y : NxE S) : inner ℂ x y = innerN (nxExt S x) (nxExt S y) := by
  conv_lhs => rw [← nxRes_ext y]
  exact nx_inner_res x _

/-- The norm of `ℂ^S` is the `L²(Λ^N)` norm. -/
theorem nx_norm_sq (x : NxE S) : ‖x‖ ^ 2 = normL2SqN (nxExt S x) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), normL2SqN,
    tsum_eq_sum (s := S) fun p hp => by simp [nx_supp_ext x p hp]]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nxExt_apply_mem]

theorem nx_norm_sq_res (Φ : Wf N D) : ‖nxRes S Φ‖ ^ 2 = normL2SqN (nxProj S Φ) := by
  rw [nx_norm_sq, nxExt_res]

theorem nx_norm_res_le {Φ : Wf N D} (hΦ : MemL2N Φ) : ‖nxRes S Φ‖ ^ 2 ≤ normL2SqN Φ := by
  rw [nx_norm_sq_res]; exact nx_normL2SqN_proj_le S hΦ

/-- Each coefficient of a finitely supported `Φ` is bounded by the norm. -/
theorem nx_norm_coeff_le (Φ : Wf N D) (hΦ : MemL2N Φ) (p : Fin N → Mom D) :
    ‖Φ p‖ ^ 2 ≤ normL2SqN Φ :=
  hΦ.le_tsum p fun _ _ => sq_nonneg _

/-! ## Coefficient bounds for the one-body potential -/

/-- Cauchy–Schwarz along an injective slice: `‖∑_q Ŵ(q) Φ̂(f q)‖² ≤ ‖Ŵ‖² ‖Φ‖²`. -/
theorem nx_norm_slice_sq_le {W : Fn D} (hW : Summable fun q => ‖W q‖ ^ 2) {Φ : Wf N D}
    (hΦ : MemL2N Φ) {f : Mom D → (Fin N → Mom D)} (hf : Function.Injective f) :
    ‖∑' q, W q * Φ (f q)‖ ^ 2 ≤ (∑' q, ‖W q‖ ^ 2) * normL2SqN Φ := by
  have hΦf : Summable fun q => ‖Φ (f q)‖ ^ 2 := hΦ.comp_injective hf
  obtain ⟨hs, hle⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le (fun q => norm_nonneg (W q))
    (fun q => norm_nonneg (Φ (f q))) hW hΦf
  have h1 : ‖∑' q, W q * Φ (f q)‖ ≤ ∑' q, ‖W q‖ * ‖Φ (f q)‖ := by
    refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun q => norm_mul _ _)
    exact hs.congr fun q => (norm_mul _ _).symm
  have h2 : ∑' q, ‖Φ (f q)‖ ^ 2 ≤ normL2SqN Φ :=
    tsum_comp_le_tsum_of_inj hΦ (fun _ => sq_nonneg _) hf
  have h0 : 0 ≤ ∑' q, ‖W q‖ * ‖Φ (f q)‖ := tsum_nonneg fun q => by positivity
  calc ‖∑' q, W q * Φ (f q)‖ ^ 2 ≤ (∑' q, ‖W q‖ * ‖Φ (f q)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑' q, ‖W q‖ ^ 2) * ∑' q, ‖Φ (f q)‖ ^ 2 := hle
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (tsum_nonneg fun _ => sq_nonneg _)

/-- One coefficient of `∑ⱼ W(x_j) Φ`: `‖(∑ⱼ W(x_j)Φ)^(p⃗)‖ ≤ N ‖Ŵ‖₂ ‖Φ‖₂`. -/
theorem nx_norm_coeff_potAct_le {W : Fn D} (hW : Summable fun q => ‖W q‖ ^ 2) {Φ : Wf N D}
    (hΦ : MemL2N Φ) (p : Fin N → Mom D) :
    ‖potAct W Φ p‖ ≤ N * (√(∑' q, ‖W q‖ ^ 2) * √(normL2SqN Φ)) := by
  rw [potAct]
  refine (norm_sum_le _ _).trans ?_
  have hj : ∀ j : Fin N, ‖∑' q, W q * Φ (Function.update p j (p j - q))‖
      ≤ √(∑' q, ‖W q‖ ^ 2) * √(normL2SqN Φ) := by
    intro j
    rw [← Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (nx_norm_slice_sq_le hW hΦ (nx_update_injective p j))
  refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
  simp

end DFT.Continuum.Torus.TimeDependent.Density
