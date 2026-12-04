/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Basic
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The nonlinear potentials `V_Ψ`, `U_Ψ` and the nonlinear Schrödinger equations (2.6), (2.8)

Momentum-space versions of the objects in the proof of Theorem 2.6 of arXiv:2611.22942
(Sec. 2.1 and 3):

* `K_ρ f = -∇·(ρ∇f)` (`kAct`): `(K_ρ f)^(k) = ∑_q (k·q) ρ̂(k - q) f̂(q)` (`Δ²` is `bilap`, in
  `ForMathlib/Analysis/Fourier/TorusSobolev.lean`);
* `Q_Ψ` of (2.5) (`qPsi`):
  `Q̂_Ψ(k) = -4N ∑_{p⃗} (k·p₁)(k·(p₁+k)) conj Ψ̂(p⃗) Ψ̂(p⃗ + k e₁)`
  `       - 2N(N-1) ∑_{p⃗,q} V̂_ee(q) (k·q) conj Ψ̂(p⃗) Ψ̂(p₁ + k - q, p₂ + q, p₃, …)`;
* `V_Ψ(t)` of (2.4) is characterized by `IsVPsi`: mean zero, in `H²`, and
  `2 K_{ρ(t)} V = -∂ₜ²ρ(t) - Δ²ρ(t) + Q_Ψ`;
* `U_Ψ = V_Ψ - (∇·j_Ψ + ∂ₜρ)` of (2.7) (`nlsPot`);
* `IsNLS` (equation (2.8)) and `IsNLSV` (equation (2.6)) in the solution class
  `C⁰([0,T]; H²) ∩ L^∞([0,T]; H¹₂) ∩ C¹([0,T]; L²)` (`InClass`, in
  `QM/ManyBody/Torus/Defs.lean`).

These formulas were checked numerically: with them the force balance
`∂ₜ²ρ_Ψ = -Δ²ρ_Ψ - 2K_{ρ_Ψ}W + Q_Ψ` holds exactly for finitely supported states (workstream script
`check_force_balance.py`).

Time derivatives of density-type quantities are taken Fourier coefficient by Fourier coefficient;
on the torus this is the distributional time derivative used in the paper.

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main results

* `InD.isReal_deriv`: the derivatives of a real density are real (`isReal_density`,
  `isReal_divCurrent` and `ContH12.bdd` are in `QM/ManyBody/Torus/Basic.lean`; the one-body facts
  `memHs_mono`, `MemHs.sub`, `hasDerivWithinAt_coeff`, `ContHs.bdd` in
  `ForMathlib/Analysis/Fourier/TorusSobolev.lean`).
* `kAct_add_right`, `kAct_sub_left`: linearity of `K_ρ f` in `f` and in `ρ`.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-- `K_ρ f = -∇·(ρ∇f)`: `(K_ρ f)^(k) = ∑_q (k·q) ρ̂(k - q) f̂(q)`. -/
noncomputable def kAct (ρ f : Fn D) : Fn D := fun m => ∑' q, (kDot m q : ℂ) * ρ (m - q) * f q

section NeZero

variable [NeZero N]

/-- `Q_Ψ` of (2.5) in momentum space. -/
noncomputable def qPsi (Vee : Fn D) (Ψ : Wf N D) : Fn D := fun m =>
  -4 * (N : ℂ) * ∑' pv, ((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
      * (conj (Ψ pv) * Ψ (Function.update pv 0 (pv 0 + m)))
  - 2 * (N : ℂ) * ((N : ℂ) - 1) * ∑' pv, ∑' q, Vee q * (kDot m q : ℂ)
      * (conj (Ψ pv) * Ψ (Function.update (Function.update pv 0 (pv 0 + m - q)) 1 (pv 1 + q)))

/-- `V` is the nonlinear potential `V_Ψ(t)` of (2.4): mean zero, in `H²`, and
`2 K_{ρ(t)} V = -∂ₜ²ρ(t) - Δ²ρ(t) + Q_Ψ`. -/
def IsVPsi (Vee : Fn D) (ρ ρ'' : ℝ → Fn D) (t : ℝ) (Ψ : Wf N D) (V : Fn D) : Prop :=
  MemHs 2 V ∧ V 0 = 0 ∧ ∀ m, 2 * kAct (ρ t) V m = -ρ'' t m - bilap (ρ t) m + qPsi Vee Ψ m

/-- `U_Ψ = V_Ψ - (∇·j_Ψ + ∂ₜρ)` of (2.7), with `V` the curve `t ↦ V_{Ψ(t)}(t)`. -/
noncomputable def nlsPot (V ρ' : ℝ → Fn D) (Ψ : ℝ → Wf N D) : ℝ → Fn D := fun t =>
  V t - divCurrent (Ψ t) - ρ' t

/-- `Ψ` solves the nonlinear Schrödinger equation (2.8) with `U_Ψ`, `i∂ₜΨ = H_{U_Ψ} Ψ` on `[0,T]`
in the solution class, with `V(t) = V_{Ψ(t)}(t)` real and bounded in `H²`. -/
def IsNLS (Vee : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (Ψ₀ : Wf N D) (T : ℝ) (Ψ : ℝ → Wf N D)
    (V : ℝ → Fn D) : Prop :=
  InClass Ψ T ∧ BddHs 2 V T ∧ (∀ t ∈ Icc 0 T, IsReal (V t) ∧ IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) ∧
    IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T Ψ

/-- `Ψ` solves the nonlinear Schrödinger equation (2.6) `i∂ₜΨ = H_{V_Ψ} Ψ` on `[0,T]` in the
solution class, with `V(t) = V_{Ψ(t)}(t)` real and bounded in `H²`. -/
def IsNLSV (Vee : Fn D) (ρ ρ'' : ℝ → Fn D) (Ψ₀ : Wf N D) (T : ℝ) (Ψ : ℝ → Wf N D)
    (V : ℝ → Fn D) : Prop :=
  InClass Ψ T ∧ BddHs 2 V T ∧ (∀ t ∈ Icc 0 T, IsReal (V t) ∧ IsVPsi Vee ρ ρ'' t (Ψ t) (V t)) ∧
    IsSolution Vee V Ψ₀ T Ψ

end NeZero

/-! ## Bounded curves, reality, summability of `K_ρ` -/

/-- Real one-body functions in the density space have real time derivatives. -/
theorem InD.isReal_deriv {ρ ρ' ρ'' : ℝ → Fn D} {T : ℝ} (hT : 0 < T) (hρ : InD ρ ρ' ρ'' T)
    (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) :
    ∀ t ∈ Icc 0 T, IsReal (ρ' t) ∧ IsReal (ρ'' t) := by
  obtain ⟨h4, hd1, hc2, hd2, -⟩ := hρ
  have hmem2 : ∀ t ∈ Icc 0 T, MemHs 2 (ρ t) := fun t ht => memHs_mono (by norm_num) (h4.1 t ht)
  have hmem0 : ∀ t ∈ Icc 0 T, MemHs 0 (ρ' t) := fun t ht => memHs_mono (by norm_num) (hc2.1 t ht)
  have hU : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have key : ∀ g g' : ℝ → Fn D, (∀ t ∈ Icc 0 T, IsReal (g t)) →
      (∀ m, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => g u m) (g' t m) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, IsReal (g' t) := by
    intro g g' hg hd t ht m
    have h1 := hd (-m) t ht
    have h2 : HasDerivWithinAt (fun u => g u (-m)) (star (g' t m)) (Icc 0 T) t :=
      (hd m t ht).star.congr (fun u hu => hg u hu m) (hg t ht m)
    exact (hU t ht).eq_deriv _ h1 h2
  have hρ'r := key ρ ρ' hreal (fun m => hasDerivWithinAt_coeff hd1 hmem2 m)
  exact fun t ht =>
    ⟨hρ'r t ht, key ρ' ρ'' hρ'r (fun m => hasDerivWithinAt_coeff hd2 hmem0 m) t ht⟩

/-- The series defining `(K_ρ f)^(k)` converges absolutely when `ρ ∈ H¹` and `f ∈ L²`. -/
theorem summable_kAct {ρ f : Fn D} (hρ : MemHs 1 ρ) (hf : MemHs 0 f) (m : Mom D) :
    Summable fun q => (kDot m q : ℂ) * ρ (m - q) * f q := by
  set C := kSq m * (1 + kSq m) with hC
  have hρ' : Summable fun q => (1 + kSq (m - q)) * ‖ρ (m - q)‖ ^ 2 := by
    have := (Equiv.subLeft m).summable_iff.mpr hρ
    simpa [Function.comp_def, pow_one] using this
  refine Summable.of_norm_bounded ((hρ'.mul_left C).add hf.summable_sq) (fun q => ?_)
  have hm := kSq_nonneg m
  have hmq := kSq_nonneg (m - q)
  have h1 : kDot m q ^ 2 ≤ kSq m * kSq q := by
    have hs : (√(kSq m) * √(kSq q)) ^ 2 = kSq m * kSq q := by
      rw [mul_pow, Real.sq_sqrt (kSq_nonneg m), Real.sq_sqrt (kSq_nonneg q)]
    rw [← sq_abs, ← hs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_kDot_le m q) 2
  have h2 : kSq q ≤ 2 * kSq (m - q) + 2 * kSq m := by
    have := kSq_sub_le m (m - q)
    rw [sub_sub_cancel] at this
    linarith
  have ha : 0 ≤ ‖ρ (m - q)‖ := norm_nonneg _
  have hb : 0 ≤ ‖f q‖ := norm_nonneg _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |kDot m q| * ‖ρ (m - q)‖ * ‖f q‖
      ≤ (kDot m q ^ 2 * ‖ρ (m - q)‖ ^ 2 + ‖f q‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (|kDot m q| * ‖ρ (m - q)‖ - ‖f q‖), sq_abs (kDot m q)]
  have h4 : kDot m q ^ 2 ≤ 2 * C * (1 + kSq (m - q)) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hm, mul_nonneg hm (mul_nonneg hm hmq)]
  have h5 : kDot m q ^ 2 * ‖ρ (m - q)‖ ^ 2 ≤ 2 * C * (1 + kSq (m - q)) * ‖ρ (m - q)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have h6 : 0 ≤ ‖f q‖ ^ 2 := sq_nonneg _
  nlinarith

/-- `K_ρ f` is additive in `f` when `ρ ∈ H¹` and `f, g ∈ L²`. -/
theorem kAct_add_right {ρ f g : Fn D} (hρ : MemHs 1 ρ) (hf : MemHs 0 f) (hg : MemHs 0 g) :
    kAct ρ (f + g) = kAct ρ f + kAct ρ g := by
  funext m
  simp only [kAct, Pi.add_apply, mul_add]
  exact (summable_kAct hρ hf m).tsum_add (summable_kAct hρ hg m)

/-- `K_ρ f` is additive in `ρ`: `K_ρ f - K_σ f = K_{ρ-σ} f` when `ρ, σ ∈ H¹` and `f ∈ L²`. -/
theorem kAct_sub_left {ρ σ f : Fn D} (hρ : MemHs 1 ρ) (hσ : MemHs 1 σ) (hf : MemHs 0 f) :
    kAct ρ f - kAct σ f = kAct (ρ - σ) f := by
  funext m
  simp only [kAct, Pi.sub_apply]
  rw [← (summable_kAct hρ hf m).tsum_sub (summable_kAct hσ hf m)]
  congr 1
  funext q
  ring

section NeZero

variable [NeZero N]

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
