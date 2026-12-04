/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Rearrangement
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusTruncatedSymbol

/-!
# Lemma 3.8: the regularized energy propagation

For `Ψ ∈ H²` (anti)symmetric, `W` real in `H²`, `M ≥ 0` and `b = b_M(𝒫) = |𝒫|²_M`, the quantity
`D = 2 Im ⟨(H₀ + K) Ψ, ∑ⱼ W(x_j) Ψ⟩ + 2 Im ⟨(H₀ + K) bΨ, b ∑ⱼ W(x_j) Ψ⟩` (`rgD`; it is the time
derivative of the regularized energy `E₂^M`, see `Energy.lean`) obeys (`rg_D_bound`)
`|D| ≤ C ‖W‖_{H²} (‖∇·j_Ψ‖_{H²} + ‖Ψ‖_{H²} Ē^{1/2} + Ē)`, `Ē = ‖Ψ‖²_{H¹} + ‖bΨ‖²_{H¹}`,
with `C` independent of `M`. This is Lemma 3.8 of arXiv:2611.22942 together with the bound of the
current term used in the proof of Lemma 3.12 (there `∇·j_Ψ = -∂ₜρ`).

The proof follows the paper. By symmetry `∑ⱼ W(x_j)` is replaced by `N W(x₁)`. With
`H₀ + K = κ + V_ee`, `κ = -Δ + K`:
* the `V_ee` terms reduce to `A₂ = 2 Im ⟨V_ee bΨ, [b, W(x₁)] Ψ⟩`, since `⟨V_ee Φ, W(x₁) Φ⟩` is
  real (`rg_im_inner_vee_mulOne`);
* the `κ` terms give `A₁ = 2 Im ∑ F conj Ψ̂ (W(x₁)Ψ)^` with `F = (|p⃗|² + K)(1 + b²)`, which
  equals `Im ∑_{p⃗,q} (F(p⃗) - F(p⃗')) conj Ψ̂(p⃗) Ŵ(q) Ψ̂(p⃗')` (`rg_two_im_eq`), and
  `F(p⃗) - F(p⃗') = (|p₁|² - |p₁ - q|²)(1 + |q|⁴_M) + Ξ`: the first part is the current term
  `A₁₁` (`rg_divCurrent_eq`), the second `A₁₂` is bounded by (3.14) (`rg_xi_bound`) and
  `rg_tri_sum`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-- `κ = -Δ + K`. -/
noncomputable def rgKap (K : ℝ) (Φ : Wf N D) : Wf N D := kinAct Φ + (K : ℂ) • Φ

/-- The time derivative of the regularized energy (Lemma 3.8):
`D = 2 Im ⟨(H₀ + K) Ψ, ∑ⱼ W(x_j) Ψ⟩ + 2 Im ⟨(H₀ + K) bΨ, b ∑ⱼ W(x_j) Ψ⟩`, `b = b_M(𝒫)`. -/
noncomputable def rgD [NeZero N] (Vee : Fn D) (K M : ℝ) (W : Fn D) (Ψ : Wf N D) : ℝ :=
  2 * (innerN (hamK Vee K Ψ) (potAct W Ψ)).im
    + 2 * (innerN (hamK Vee K (rgMul (rgB M) Ψ)) (rgMul (rgB M) (potAct W Ψ))).im

/-- `Ē = ‖Ψ‖²_{H¹} + ‖bΨ‖²_{H¹} = ∑ (1 + |p⃗|²)(1 + b²) |Ψ̂|²`. -/
noncomputable def rgEbar (M : ℝ) (Ψ : Wf N D) : ℝ :=
  normHsSqN 1 Ψ + normHsSqN 1 (rgMul (rgB M) Ψ)

theorem rgMul_one (Φ : Wf N D) : rgMul (fun _ => 1) Φ = Φ := by
  funext p; simp [rgMul]

/-- `b Ψ ∈ H^s` for `Ψ ∈ H^s`. -/
theorem rg_memHsN_rgMul_b (s : ℕ) (M : ℝ) {Ψ : Wf N D} (hΨ : MemHsN s Ψ) :
    MemHsN s (rgMul (rgB M) Ψ) :=
  (rg_rgMul_weighted (rg_rgB_abs_le M) (fun p => by have := kSqN_nonneg p; positivity) hΨ).1

theorem rg_memL2N_rgMul_b (M : ℝ) {Ψ : Wf N D} (hΨ : MemL2N Ψ) : MemL2N (rgMul (rgB M) Ψ) := by
  have h := (rg_rgMul_weighted (rg_rgB_abs_le M) (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (Φ := Ψ) (Summable.congr hΨ fun p => (one_mul _).symm)).1
  exact Summable.congr h fun p => one_mul _

theorem rg_rgEbar_eq (M : ℝ) {Ψ : Wf N D} (hΨ : MemHsN 1 Ψ) :
    rgEbar M Ψ = ∑' p, (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2 := by
  have h2 := rg_memHsN_rgMul_b 1 M hΨ
  rw [rgEbar, normHsSqN, normHsSqN, ← hΨ.tsum_add h2]
  refine tsum_congr fun p => ?_
  simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, pow_one]
  ring

theorem rg_rgEbar_nonneg (M : ℝ) (Ψ : Wf N D) : 0 ≤ rgEbar M Ψ :=
  add_nonneg (ne_normHsSqN_nonneg 1 Ψ) (ne_normHsSqN_nonneg 1 _)

section NeZero

variable [NeZero N]

omit [NeZero N] in
theorem rg_hamK_eq_kap (Vee : Fn D) (K : ℝ) (Φ : Wf N D) :
    hamK Vee K Φ = rgKap K Φ + veeAct Vee Φ := by
  rw [rg_hamK_eq, rgKap]; abel

omit [NeZero N] in
theorem rg_kap_memL2N (K : ℝ) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) : MemL2N (rgKap K Φ) :=
  (ne_kinAct_bound hΦ).1.add (rg_memL2N_csmul _ hΦ.memL2N)

omit [NeZero N] in
/-- `κ` commutes with `b`. -/
theorem rg_kap_rgMul (K : ℝ) (g : Mom D → ℝ) (Φ : Wf N D) :
    rgKap K (rgMul g Φ) = rgMul g (rgKap K Φ) := by
  funext p; simp only [rgKap, kinAct, rgMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `(∑ⱼ W(x_j)) Ψ`, `W(x₁) Ψ ∈ L²` for `W ∈ H²`, `Ψ ∈ H²` (`D ≤ 3`). -/
theorem rg_mulOne_memL2N (hD : D ≤ 3) {W : Fn D} (hW : MemHs 2 W) {Ψ : Wf N D}
    (hΨ : MemHsN 2 Ψ) : MemL2N (mulOne W Ψ) := by
  obtain ⟨C, -, h⟩ := mulOne_bound_L2 (N := N) hD
  refine (h W Ψ (memHs_mono (by norm_num) hW) ?_).1
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg 1 p) (sq_nonneg _))
    (fun p => ?_) (ne_totWeight_two_summable hΨ).1
  have h1 : totWeight 1 p ≤ totWeight 2 p :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by norm_num)
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem rg_potAct_memL2N (hD : D ≤ 3) {W : Fn D} (hW : MemHs 2 W) {Ψ : Wf N D}
    (hΨ : MemHsN 2 Ψ) : MemL2N (potAct W Ψ) := by
  have hj : ∀ j : Fin N, MemL2N (fun p => ∑' q, W q * Ψ (Function.update p j (p j - q))) := by
    intro j
    set σ := Equiv.swap (0 : Fin N) j
    let e := fbPermEquiv (D := D) σ
    have hΨσ : MemHsN 2 (permWf σ Ψ) := (memHsN_permWf σ 2 Ψ).mpr hΨ
    have h0 := rg_mulOne_memL2N hD hW hΨσ
    rw [MemL2N, ← e.summable_iff]
    refine h0.congr fun p => ?_
    simp only [e, ne_fbPermEquiv_apply, Function.comp_apply, mulOne, permWf]
    congr 2
    refine tsum_congr fun q => ?_
    rw [show σ j = 0 from Equiv.swap_apply_right 0 j, ne_update_swap]
  have : potAct W Ψ = ∑ j, fun p => ∑' q, W q * Ψ (Function.update p j (p j - q)) := by
    funext p; simp [potAct, Finset.sum_apply]
  rw [this]
  exact ne_memL2N_sum _ fun j _ => hj j

/-! ## The kinetic terms `A₁ = A₁₁ + A₁₂` -/

/-- The weight `F = (|p⃗|² + K)(1 + b_M(P)²)`. -/
noncomputable def rgF (K M : ℝ) (p : Fin N → Mom D) : ℝ :=
  (kSqN p + K) * (1 + rgB M (totalMom p) ^ 2)

/-- `Ξ` of (3.14). -/
noncomputable def rgXi (K M : ℝ) (p : Fin N → Mom D) (q : Mom D) : ℝ :=
  (kSqN p + K) * (rgB M (totalMom p) ^ 2 - rgB M q ^ 2)
    - (kSqN (Function.update p 0 (p 0 - q)) + K) * (rgB M (totalMom p - q) ^ 2 - rgB M q ^ 2)

/-- `F(p⃗) - F(p⃗') = (|p₁|² - |p₁ - q|²)(1 + |q|⁴_M) + Ξ`. -/
theorem rgF_sub (K M : ℝ) (p : Fin N → Mom D) (q : Mom D) :
    rgF K M p - rgF K M (Function.update p 0 (p 0 - q))
      = (kSq (p 0) - kSq (p 0 - q)) * (1 + rgB M q ^ 2) + rgXi K M p q := by
  simp only [rgF, rgXi, rg_totalMom_update, ne_kSqN_update]
  ring

omit [NeZero N] in
theorem rgF_nonneg {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (p : Fin N → Mom D) : 0 ≤ rgF K M p :=
  mul_nonneg (by have := kSqN_nonneg p; linarith) (by positivity)

omit [NeZero N] in
theorem rgF_le {K : ℝ} (hK : 0 ≤ K) (M : ℝ) (p : Fin N → Mom D) :
    rgF K M p ≤ (1 + M ^ 4) * (kSqN p + K) := by
  have h1 : rgB M (totalMom p) ^ 2 ≤ M ^ 4 := by
    have := pow_le_pow_left₀ (rgB_nonneg M _) (rgB_le_sq M (totalMom p)) 2
    nlinarith [this]
  have := kSqN_nonneg p
  rw [rgF]
  nlinarith

omit [NeZero N] in
/-- `α = ⟨p⃗⟩ (1 + b_M(P)) |Ψ̂|`, with `‖α‖²₂ ≤ 2 Ē`. -/
theorem rg_alpha_sq (M : ℝ) {Ψ : Wf N D} (hΨ1 : MemHsN 1 Ψ) :
    Summable (fun p => (√(1 + kSqN p) * (1 + rgB M (totalMom p)) * ‖Ψ p‖) ^ 2) ∧
      ∑' p, (√(1 + kSqN p) * (1 + rgB M (totalMom p)) * ‖Ψ p‖) ^ 2 ≤ 2 * rgEbar M Ψ := by
  have hαle : ∀ p, (√(1 + kSqN p) * (1 + rgB M (totalMom p)) * ‖Ψ p‖) ^ 2
      ≤ 2 * ((1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2) := by
    intro p
    simp only [mul_pow, Real.sq_sqrt (add_nonneg zero_le_one (kSqN_nonneg p))]
    have hb := rgB_nonneg M (totalMom p)
    have h1 : (1 + rgB M (totalMom p)) ^ 2 ≤ 2 * (1 + rgB M (totalMom p) ^ 2) := by
      nlinarith [sq_nonneg (rgB M (totalMom p) - 1)]
    have h2 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 := mul_nonneg (by have := kSqN_nonneg p; linarith)
      (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hEs : Summable fun p => (1 + kSqN p) * (1 + rgB M (totalMom p) ^ 2) * ‖Ψ p‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg
      (by have := kSqN_nonneg p; linarith) (by positivity)) (sq_nonneg _)) (fun p => ?_)
      (hΨ1.mul_left (1 + M ^ 4))
    have h1 : rgB M (totalMom p) ^ 2 ≤ M ^ 4 := by
      have := pow_le_pow_left₀ (rgB_nonneg M _) (rgB_le_sq M (totalMom p)) 2
      nlinarith [this]
    have h2 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 := mul_nonneg (by have := kSqN_nonneg p; linarith)
      (sq_nonneg _)
    simp only [pow_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hα2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hαle (hEs.mul_left 2)
  refine ⟨hα2, ?_⟩
  rw [rg_rgEbar_eq M hΨ1, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hαle hα2 (hEs.mul_left 2)

/-- **The term `A₁₂`** (`D ≤ 3`): the double series with `Ξ` converges absolutely, with
`∑ |Ξ| |Ψ̂| |Ŵ| |Ψ̂'| ≤ C ‖W‖_{H²} Ē`, uniformly in `M`. -/
theorem rg_A12_bound (hD : D ≤ 3) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), 0 ≤ M → MemHs 2 W → MemHsN 1 Ψ →
      Summable (fun x : (Fin N → Mom D) × Mom D => (rgXi K M x.1 x.2 : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))) ∧
      ‖∑' x : (Fin N → Mom D) × Mom D, (rgXi K M x.1 x.2 : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))‖
        ≤ C * √(normHsSq 2 W) * rgEbar M Ψ := by
  obtain ⟨CT, hCT, hTs⟩ := rg_tri_sum (N := N) hD
  set CΞ := 60 * (√(N : ℝ) + 1) ^ 2 * (1 + K) with hCΞ
  have hCΞ0 : 0 ≤ CΞ := by positivity
  refine ⟨CΞ * CT * 2, by positivity, fun M W Ψ hM hW hΨ1 => ?_⟩
  obtain ⟨hα2, hαsum⟩ := rg_alpha_sq M hΨ1
  obtain ⟨sR, bR⟩ := hTs W (fun p => √(1 + kSqN p) * (1 + rgB M (totalMom p)) * ‖Ψ p‖) hW
    (fun p => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (by have := rgB_nonneg M (totalMom p); linarith)) (norm_nonneg _)) hα2
  have hle : ∀ x : (Fin N → Mom D) × Mom D, ‖(rgXi K M x.1 x.2 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))‖
      ≤ CΞ * (‖W x.2‖ * ((√(1 + kSqN x.1) * (1 + rgB M (totalMom x.1)) * ‖Ψ x.1‖)
        * (√(1 + kSqN (Function.update x.1 0 (x.1 0 - x.2)))
          * (1 + rgB M (totalMom (Function.update x.1 0 (x.1 0 - x.2))))
          * ‖Ψ (Function.update x.1 0 (x.1 0 - x.2))‖))
        * (1 + (1 + kSq x.2) / (1 + kSq (totalMom x.1))
          + (1 + kSq x.2) / (1 + kSq (totalMom x.1 - x.2)))) := by
    intro x
    have hx := rg_xi_bound (N := N) hM hK x.1 x.2
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      rg_totalMom_update, rgXi]
    have h0 : 0 ≤ ‖Ψ x.1‖ * (‖W x.2‖ * ‖Ψ (Function.update x.1 0 (x.1 0 - x.2))‖) := by
      positivity
    refine (mul_le_mul_of_nonneg_right hx h0).trans_eq ?_
    ring
  have sG := Summable.of_norm_bounded (sR.mul_left CΞ) hle
  refine ⟨sG, (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (sR.mul_left CΞ)
    (fun x => by rw [norm_norm]; exact hle x))).trans ?_⟩
  refine (Summable.tsum_le_tsum hle (Summable.of_norm_bounded (sR.mul_left CΞ)
    (fun x => by rw [norm_norm]; exact hle x)) (sR.mul_left CΞ)).trans ?_
  rw [tsum_mul_left]
  have := mul_le_mul_of_nonneg_left (bR.trans (mul_le_mul_of_nonneg_left hαsum
    (by positivity))) hCΞ0
  refine this.trans_eq ?_
  ring

/-- The two double series `∑ F(p⃗) …` and `∑ F(p⃗') …` converge absolutely (`D ≤ 3`). -/
theorem rg_T_summable (hD : D ≤ 3) {K : ℝ} (hK : 0 ≤ K) (M : ℝ) {W : Fn D} (hW : MemHs 2 W)
    {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    Summable (fun x : (Fin N → Mom D) × Mom D => (rgF K M x.1 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))) ∧
    Summable (fun x : (Fin N → Mom D) × Mom D =>
      (rgF K M (Function.update x.1 0 (x.1 0 - x.2)) : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))) := by
  obtain ⟨C₁, hC₁, hl1⟩ := du_l1_le_H2 hD
  have hΨ2 := hΨ.memL2N
  set a : (Fin N → Mom D) → ℝ := fun p => (kSqN p + K) * ‖Ψ p‖ with ha
  have ha0 : ∀ p, 0 ≤ a p := fun p => mul_nonneg (by have := kSqN_nonneg p; linarith)
    (norm_nonneg _)
  have ha2 : Summable fun p => a p ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
      (hΨ.mul_left (2 + 2 * K ^ 2))
    simp only [ha, mul_pow]
    have hk := kSqN_nonneg p
    have : (kSqN p + K) ^ 2 ≤ (2 + 2 * K ^ 2) * (1 + kSqN p ^ 2) := by
      nlinarith [sq_nonneg (kSqN p - K), sq_nonneg (kSqN p * K), sq_nonneg K]
    nlinarith [sq_nonneg ‖Ψ p‖]
  have hWl1 := (hl1 W hW).1
  obtain ⟨s1, -⟩ := rg_tri_l1 (fun q => norm_nonneg (W q)) ha0 (fun p => norm_nonneg (Ψ p)) hWl1
    ha2 hΨ2
  obtain ⟨s2, -⟩ := rg_tri_l1 (fun q => norm_nonneg (W q)) (fun p => norm_nonneg (Ψ p)) ha0 hWl1
    hΨ2 ha2
  refine ⟨Summable.of_norm_bounded (s1.mul_left (1 + M ^ 4)) fun x => ?_,
    Summable.of_norm_bounded (s2.mul_left (1 + M ^ 4)) fun x => ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      abs_of_nonneg (rgF_nonneg hK M x.1)]
    have := mul_le_mul_of_nonneg_right (rgF_le hK M x.1)
      (mul_nonneg (norm_nonneg (Ψ x.1)) (mul_nonneg (norm_nonneg (W x.2))
        (norm_nonneg (Ψ (Function.update x.1 0 (x.1 0 - x.2))))))
    refine this.trans_eq ?_
    simp only [ha]; ring
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      abs_of_nonneg (rgF_nonneg hK M _)]
    have := mul_le_mul_of_nonneg_right (rgF_le hK M (Function.update x.1 0 (x.1 0 - x.2)))
      (mul_nonneg (norm_nonneg (Ψ x.1)) (mul_nonneg (norm_nonneg (W x.2))
        (norm_nonneg (Ψ (Function.update x.1 0 (x.1 0 - x.2))))))
    refine this.trans_eq ?_
    simp only [ha]; ring

/-- **The kinetic terms** (`D ≤ 3`): for `Ψ ∈ H²`, `W` real in `H²`, `∇·j_Ψ ∈ H²`,
`|2 Im ∑ F conj Ψ̂ (W(x₁)Ψ)^| ≤ N⁻¹ ‖W‖_{H²} ‖∇·j_Ψ‖_{H²} + C ‖W‖_{H²} Ē`, uniformly in `M`. -/
theorem rg_kin_bound (hD : D ≤ 3) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), 0 ≤ M → IsReal W → MemHs 2 W → MemHsN 2 Ψ →
      MemHs 2 (divCurrent Ψ) →
      |2 * (∑' p, (rgF K M p : ℂ) * (conj (Ψ p) * mulOne W Ψ p)).im|
        ≤ (1 / N) * (√(normHsSq 2 W) * √(normHsSq 2 (divCurrent Ψ)))
          + C * √(normHsSq 2 W) * rgEbar M Ψ := by
  obtain ⟨C, hC, hA⟩ := rg_A12_bound (N := N) hD hK
  refine ⟨C, hC, fun M W Ψ hM hWr hW hΨ hdiv => ?_⟩
  obtain ⟨hT, hT'⟩ := rg_T_summable hD hK M hW hΨ
  obtain ⟨s12, b12⟩ := hA M W Ψ hM hW (ne_memHsN_one hΨ).1
  obtain ⟨-, bcur⟩ := rg_current_bound (N := N) M hW hdiv
  rw [rg_two_im_eq hWr hT hT']
  set G₁₂ := fun x : (Fin N → Mom D) × Mom D => (rgXi K M x.1 x.2 : ℂ)
      * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
  set G₁₁ := fun x : (Fin N → Mom D) × Mom D =>
    (((1 + rgB M x.2 ^ 2) : ℝ) : ℂ) * W x.2 * (((kSq (x.1 0) - kSq (x.1 0 - x.2) : ℝ) : ℂ)
      * (conj (Ψ x.1) * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
  have hsplit : ∀ x : (Fin N → Mom D) × Mom D,
      ((rgF K M x.1 - rgF K M (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2))))
        = G₁₁ x + G₁₂ x := by
    intro x
    simp only [G₁₁, G₁₂]
    rw [rgF_sub]
    push_cast
    ring
  have sG : Summable fun x : (Fin N → Mom D) × Mom D =>
      ((rgF K M x.1 - rgF K M (Function.update x.1 0 (x.1 0 - x.2)) : ℝ) : ℂ)
        * (conj (Ψ x.1) * (W x.2 * Ψ (Function.update x.1 0 (x.1 0 - x.2)))) :=
    (hT.sub hT').congr fun x => by push_cast; ring
  have s11 : Summable G₁₁ := (sG.sub s12).congr fun x => by rw [hsplit]; ring
  have hrow : ∀ q, ∑' p, G₁₁ (p, q)
      = (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * divCurrent Ψ (-q) / N) := by
    intro q
    simp only [G₁₁]
    rw [tsum_mul_left, (rg_divCurrent_eq hΨ q).2]
  let e := Equiv.prodComm (Mom D) (Fin N → Mom D)
  have s11' : Summable (G₁₁ ∘ e) := e.summable_iff.mpr s11
  have hsum11 : ∑' x, G₁₁ x = ∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q
      * (I * divCurrent Ψ (-q) / N) := by
    rw [← e.tsum_eq]
    refine s11'.tsum_prod.trans (tsum_congr fun q => ?_)
    exact hrow q
  rw [tsum_congr hsplit, s11.tsum_add s12, hsum11]
  refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add bcur b12))

/-! ## Assembly -/

omit [NeZero N] in
/-- `H₀ + K` preserves (anti)symmetry. -/
theorem rg_isSymm_hamK {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) {fermionic : Bool}
    {Ψ : Wf N D} (hΨ : IsSymm fermionic Ψ) : IsSymm fermionic (hamK Vee K Ψ) := by
  intro σ p
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1
  have hperm : permWf σ Ψ = ε • Ψ := by
    funext r; simp only [permWf, Pi.smul_apply, smul_eq_mul]; exact hΨ σ r
  have h1 : hamAct Vee 0 Ψ (p ∘ σ) = ε * hamAct Vee 0 Ψ p := by
    have := congrFun (hamAct_permWf σ hVee.even 0 Ψ) p
    simp only [permWf] at this
    rw [← this, hperm, hamAct_smul]
    rfl
  simp only [hamK, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, hΨ σ p]
  ring

omit [NeZero N] in
/-- Multiplication by `g(P)` preserves (anti)symmetry. -/
theorem rg_isSymm_rgMul (g : Mom D → ℝ) {fermionic : Bool} {Ψ : Wf N D}
    (hΨ : IsSymm fermionic Ψ) : IsSymm fermionic (rgMul g Ψ) := by
  intro σ p
  simp only [rgMul, ne_totalMom_comp, hΨ σ p]
  ring

/-- The two first-particle pairings contributing to the regularized energy rate,
including the particle multiplicity. -/
noncomputable def rgTaggedD (Vee : Fn D) (K M : ℝ) (W : Fn D) (Ψ : Wf N D) : ℝ :=
  2 * N * (innerN (hamK Vee K Ψ) (mulOne W Ψ)).im
    + 2 * N * (innerN (hamK Vee K (rgMul (rgB M) Ψ))
      (rgMul (rgB M) (mulOne W Ψ))).im

/-- The potential and multiplier commutator identity for one tagged orbital. -/
theorem rg_tagged_D_eq (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K M : ℝ) {W : Fn D}
    (hWr : IsReal W) (hW : MemHs 2 W) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    rgTaggedD Vee K M W Ψ = N * (2 * (∑' p, (rgF K M p : ℂ) * (conj (Ψ p) * mulOne W Ψ p)).im
      + 2 * (innerN (veeAct Vee (rgMul (rgB M) Ψ)) (rgComm M W Ψ)).im) := by
  obtain ⟨Cv, -, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cc, -, hc⟩ := rg_comm_bound (N := N) hD
  set b := rgB M
  set bΨ := rgMul b Ψ with hbΨdef
  set Y := mulOne W Ψ with hYdef
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  have hY : MemL2N Y := rg_mulOne_memL2N hD hW hΨ
  have hbY : MemL2N (rgMul b Y) := rg_memL2N_rgMul_b M hY
  have hYb : MemL2N (mulOne W bΨ) := rg_mulOne_memL2N hD hW hbΨ
  have hcm : MemL2N (rgComm M W Ψ) := (hc M W Ψ hW hΨ).1
  have hvΨ := (hv Ψ (ne_memHsN_one hΨ).1).1
  have hvb := (hv bΨ (ne_memHsN_one hbΨ).1).1
  have hkΨ := rg_kap_memL2N K hΨ
  have hkb := rg_kap_memL2N K hbΨ
  -- splitting `H₀ + K = κ + V_ee` and `b W(x₁) Ψ = W(x₁)(bΨ) + [b, W(x₁)]Ψ`
  have h3 : innerN (hamK Vee K Ψ) Y = innerN (rgKap K Ψ) Y + innerN (veeAct Vee Ψ) Y := by
    rw [rg_hamK_eq_kap]
    exact ne_inner_add_left (ne_summable_inner hkΨ hY) (ne_summable_inner hvΨ hY)
  have hbYeq : rgMul b Y = mulOne W bΨ + rgComm M W Ψ := by
    rw [rgComm]; abel
  have h4 : innerN (hamK Vee K bΨ) (rgMul b Y) = innerN (rgKap K bΨ) (rgMul b Y)
      + innerN (veeAct Vee bΨ) (mulOne W bΨ) + innerN (veeAct Vee bΨ) (rgComm M W Ψ) := by
    rw [rg_hamK_eq_kap, ne_inner_add_left (ne_summable_inner hkb hbY)
      (ne_summable_inner hvb hbY), hbYeq, ne_inner_add_right (ne_summable_inner hvb hYb)
      (ne_summable_inner hvb hcm)]
    ring
  have h5 : innerN (rgKap K Ψ) Y + innerN (rgKap K bΨ) (rgMul b Y)
      = ∑' p, (rgF K M p : ℂ) * (conj (Ψ p) * Y p) := by
    rw [innerN, innerN, ← (ne_summable_inner hkΨ hY).tsum_add (ne_summable_inner hkb hbY)]
    refine tsum_congr fun p => ?_
    simp only [rgKap, kinAct, rgMul, hbΨdef, rgF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have r1 : (innerN (veeAct Vee Ψ) Y).im = 0 := rg_im_inner_vee_mulOne hD hVee hWr hW hΨ
  have r2 : (innerN (veeAct Vee bΨ) (mulOne W bΨ)).im = 0 :=
    rg_im_inner_vee_mulOne hD hVee hWr hW hbΨ
  rw [rgTaggedD, h3, h4, ← h5]
  simp only [Complex.add_im, r1, r2]
  ring

/-- **The decomposition of Lemma 3.8**: `D = N (A₁ + A₂)` with
`A₁ = 2 Im ∑ F conj Ψ̂ (W(x₁)Ψ)^` and `A₂ = 2 Im ⟨V_ee bΨ, [b, W(x₁)] Ψ⟩`. -/
theorem rg_D_eq (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K M : ℝ) {W : Fn D}
    (hWr : IsReal W) (hW : MemHs 2 W) {fermionic : Bool} {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ)
    (hsym : IsSymm fermionic Ψ) :
    rgD Vee K M W Ψ = N * (2 * (∑' p, (rgF K M p : ℂ) * (conj (Ψ p) * mulOne W Ψ p)).im
      + 2 * (innerN (veeAct Vee (rgMul (rgB M) Ψ)) (rgComm M W Ψ)).im) := by
  obtain ⟨_, _, hH⟩ := rg_hamK_bound (N := N) hVee K
  let b : Mom D → ℝ := rgB M
  let bΨ := rgMul b Ψ
  let Y := mulOne W Ψ
  have hbΨ := rg_memHsN_rgMul_b 2 M hΨ
  have hY : MemL2N Y := rg_mulOne_memL2N hD hW hΨ
  have hbY := rg_memL2N_rgMul_b M hY
  have hHΨ := (hH Ψ hΨ).1
  have hHb := (hH bΨ hbΨ).1
  have h1 : innerN (hamK Vee K Ψ) (potAct W Ψ) = N * innerN (hamK Vee K Ψ) Y := by
    have := rg_inner_potAct_symm (rg_isSymm_hamK hVee K hsym) hsym (fun _ => 1) W
      (by rw [rgMul_one]; exact ne_summable_inner hHΨ hY)
    rwa [rgMul_one, rgMul_one] at this
  have h2 : innerN (hamK Vee K bΨ) (rgMul b (potAct W Ψ)) = N * innerN (hamK Vee K bΨ) (rgMul b Y)
      := rg_inner_potAct_symm (rg_isSymm_hamK hVee K (rg_isSymm_rgMul b hsym)) hsym b W
        (ne_summable_inner hHb hbY)
  rw [← rg_tagged_D_eq hD hVee K M hWr hW hΨ, rgD, h1, h2, rgTaggedD,
    rg_natCast_mul_im, rg_natCast_mul_im]
  ring

/-- **Lemma 3.8 with the current term** (`D ≤ 3`): uniformly in `M ≥ 0`,
`|D| ≤ C ‖W‖_{H²} (‖∇·j_Ψ‖_{H²} + ‖Ψ‖_{H²} Ē^{1/2} + Ē)` for (anti)symmetric `Ψ ∈ H²` and
real `W ∈ H²`. -/
theorem rg_D_bound (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ → IsSymm fermionic Ψ → MemHs 2 (divCurrent Ψ) →
      |rgD Vee K M W Ψ| ≤ C * √(normHsSq 2 W) * (√(normHsSq 2 (divCurrent Ψ))
        + √(normHsSqN 2 Ψ) * √(rgEbar M Ψ) + rgEbar M Ψ) := by
  obtain ⟨Ck, hCk, hk⟩ := rg_kin_bound (N := N) hD hK
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cc, hCc, hc⟩ := rg_comm_bound (N := N) hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  refine ⟨N * (1 / N + 2 * (√Cv * √Cc) + Ck), by positivity,
    fun M W Ψ fermionic hM hWr hW hΨ hsym hdiv => ?_⟩
  rw [rg_D_eq hD hVee K M hWr hW hΨ hsym]
  set bΨ := rgMul (rgB M) Ψ
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  set nW := normHsSq 2 W
  set nd := normHsSq 2 (divCurrent Ψ)
  set nΨ := normHsSqN 2 Ψ
  set E := rgEbar M Ψ
  have hnW0 : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  have hE0 : 0 ≤ E := rg_rgEbar_nonneg M Ψ
  have hkin := hk M W Ψ hM hWr hW hΨ hdiv
  obtain ⟨hvm, hvle⟩ := hv bΨ (ne_memHsN_one hbΨ).1
  obtain ⟨hcm, hcle⟩ := hc M W Ψ hW hΨ
  have hb1 : normHsSqN 1 bΨ ≤ E := le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 Ψ)
  have hA2 : |2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ 2 * (√Cv * √Cc) * (√nW * (√nΨ * √E)) := by
    rw [abs_mul, abs_two]
    suffices key : |(innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
        ≤ (√Cv * √Cc) * (√nW * (√nΨ * √E)) by linarith
    refine (Complex.abs_im_le_norm _).trans ((ne_norm_inner_le hvm hcm).trans ?_)
    have e1 : √(normL2SqN (veeAct Vee bΨ)) ≤ √Cv * √E := by
      rw [← Real.sqrt_mul hCv]
      exact Real.sqrt_le_sqrt (hvle.trans (mul_le_mul_of_nonneg_left hb1 hCv))
    have e2 : √(normL2SqN (rgComm M W Ψ)) ≤ √Cc * (√nW * √nΨ) := by
      rw [← Real.sqrt_mul hnW0, ← Real.sqrt_mul hCc, ← mul_assoc]
      exact Real.sqrt_le_sqrt hcle
    calc _ ≤ (√Cv * √E) * (√Cc * (√nW * √nΨ)) :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hsW := Real.sqrt_nonneg nW
  have hsd := Real.sqrt_nonneg nd
  have hsΨ := Real.sqrt_nonneg nΨ
  have hsE := Real.sqrt_nonneg E
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have htot := (abs_add_le _ _).trans (add_le_add hkin hA2)
  calc (N : ℝ) * |2 * (∑' p, (rgF K M p : ℂ) * (conj (Ψ p) * mulOne W Ψ p)).im
        + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ N * ((1 / N) * (√nW * √nd) + Ck * √nW * E
          + 2 * (√Cv * √Cc) * (√nW * (√nΨ * √E))) :=
        mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg N)
    _ ≤ _ := by
        have hA : 0 ≤ √nW * √nd := by positivity
        have hB : 0 ≤ √nW * (√nΨ * √E) := by positivity
        have hC : 0 ≤ √nW * E := by positivity
        have h1N : 0 ≤ 1 / (N : ℝ) := by positivity
        have hCC : 0 ≤ 2 * (√Cv * √Cc) := by positivity
        nlinarith [mul_nonneg h1N hB, mul_nonneg h1N hC, mul_nonneg hCC hA, mul_nonneg hCC hC,
          mul_nonneg hCk hA, mul_nonneg hCk hB]

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
