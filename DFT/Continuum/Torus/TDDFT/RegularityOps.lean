/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Operators
import DFT.Continuum.Torus.TDDFT.QPsiBound
import DFT.Continuum.Torus.TDDFT.ForceBalance
import DFT.Continuum.Torus.TDDFT.DampedBounds

/-!
# Tools for Lemma 3.12: multiplication by `g(P)` and `H₀ + K`

Operator facts used in the proof of Lemma 3.12 of arXiv:2611.22942 (`Regularity.lean`), all in
momentum space. The pairings, the pair interaction, `V_ee` and `H₀` on `H²` and the product rule
for `t ↦ Re ⟨δ, A δ⟩` are shared with the energy step of Lemma 3.11
(`QM/ManyBody/Torus/Operators.lean`).

New here:
* `rgMul g Φ`: multiplication by a real function `g(P)` of the total momentum; it commutes
  with `V_ee` (`rg_veeAct_rgMul`), since the interaction conserves the total momentum.
* `hamK`: `H₀ + K`, additive, bounded `H² → L²` and symmetric.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Multiplication by a function of the total momentum -/

/-- Multiplication by a real function `g(P)` of the total momentum `P = ∑ⱼ pⱼ`. -/
noncomputable def rgMul (g : Mom D → ℝ) (Φ : Wf N D) : Wf N D := fun p =>
  (g (totalMom p) : ℂ) * Φ p

/-- A momentum transfer `p_j ↦ p_j - q`, `p_k ↦ p_k + q` (`j ≠ k`) preserves the total momentum. -/
theorem rg_totalMom_pair (p : Fin N → Mom D) {j k : Fin N} (hjk : j ≠ k) (q : Mom D) :
    totalMom (Function.update (Function.update p j (p j - q)) k (p k + q)) = totalMom p := by
  simp only [totalMom]
  rw [von_sum_update, von_sum_update, Function.update_of_ne hjk.symm]
  abel

/-- `|g| ≤ G` gives `∑ w |g Φ|² ≤ G² ∑ w |Φ|²` for any nonnegative weight `w`. -/
theorem rg_rgMul_weighted {g : Mom D → ℝ} {G : ℝ} (hg : ∀ P, |g P| ≤ G)
    {w : (Fin N → Mom D) → ℝ} (hw : ∀ p, 0 ≤ w p) {Φ : Wf N D}
    (hΦ : Summable fun p => w p * ‖Φ p‖ ^ 2) :
    Summable (fun p => w p * ‖rgMul g Φ p‖ ^ 2) ∧
      ∑' p, w p * ‖rgMul g Φ p‖ ^ 2 ≤ G ^ 2 * ∑' p, w p * ‖Φ p‖ ^ 2 := by
  have hle : ∀ p, w p * ‖rgMul g Φ p‖ ^ 2 ≤ G ^ 2 * (w p * ‖Φ p‖ ^ 2) := fun p => by
    simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |g (totalMom p)| ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hg _) 2
    have := mul_nonneg (hw p) (sq_nonneg ‖Φ p‖)
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (hw p) (sq_nonneg _)) hle
    (hΦ.mul_left _)
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hs (hΦ.mul_left _)

theorem rgMul_sub (g : Mom D → ℝ) (a b : Wf N D) : rgMul g (a - b) = rgMul g a - rgMul g b := by
  funext p; simp [rgMul, mul_sub]

theorem rgMul_smul (g : Mom D → ℝ) (c : ℂ) (a : Wf N D) : rgMul g (c • a) = c • rgMul g a := by
  funext p; simp only [rgMul, Pi.smul_apply, smul_eq_mul]; ring

theorem rgMul_rsmul (g : Mom D → ℝ) (r : ℝ) (a : Wf N D) : rgMul g (r • a) = r • rgMul g a := by
  funext p; simp only [rgMul, Pi.smul_apply, Complex.real_smul]; ring

/-- `⟨g a, b⟩ = ⟨a, g b⟩` for real `g`. -/
theorem rg_inner_rgMul (g : Mom D → ℝ) (a b : Wf N D) :
    innerN (rgMul g a) b = innerN a (rgMul g b) := by
  simp only [innerN, rgMul, map_mul, Complex.conj_ofReal]
  exact tsum_congr fun p => by ring

/-- `g (h a) = (g h) a`. -/
theorem rgMul_rgMul (g h : Mom D → ℝ) (a : Wf N D) :
    rgMul g (rgMul h a) = rgMul (fun P => g P * h P) a := by
  funext p; simp only [rgMul]; push_cast; ring

theorem rg_memL2N_csmul {a : Wf N D} (c : ℂ) (ha : MemL2N a) : MemL2N (c • a) :=
  (ha.mul_left (‖c‖ ^ 2)).congr fun p => by simp [mul_pow]

section NeZero

variable [NeZero N]

omit [NeZero N] in
/-- **`V_ee` conserves the total momentum**: it commutes with every `g(P)`. -/
theorem rg_veeAct_rgMul (Vee : Fn D) (g : Mom D → ℝ) (Φ : Wf N D) :
    veeAct Vee (rgMul g Φ) = rgMul g (veeAct Vee Φ) := by
  funext p
  simp only [veeAct, rgMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [rg_totalMom_pair p (ne_of_lt hjk) q]
    ring
  · simp

omit [NeZero N] in
theorem rg_kinAct_rgMul (g : Mom D → ℝ) (Φ : Wf N D) :
    kinAct (rgMul g Φ) = rgMul g (kinAct Φ) := by
  funext p; simp only [kinAct, rgMul]; ring

/-- `H₀ + K`, with `K ≥ 0` a constant making the form `⟨Φ, (H₀ + K) Φ⟩` coercive on `H¹`. -/
noncomputable def hamK (Vee : Fn D) (K : ℝ) (Φ : Wf N D) : Wf N D :=
  hamAct Vee 0 Φ + (K : ℂ) • Φ

omit [NeZero N] in
theorem rg_hamK_eq (Vee : Fn D) (K : ℝ) (Φ : Wf N D) :
    hamK Vee K Φ = kinAct Φ + veeAct Vee Φ + (K : ℂ) • Φ := by
  rw [hamK, ne_ham0_eq]

omit [NeZero N] in
theorem rg_hamK_rgMul (Vee : Fn D) (K : ℝ) (g : Mom D → ℝ) (Φ : Wf N D) :
    hamK Vee K (rgMul g Φ) = rgMul g (hamK Vee K Φ) := by
  rw [rg_hamK_eq, rg_hamK_eq, rg_kinAct_rgMul, rg_veeAct_rgMul]
  funext p
  simp only [rgMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {Vee : Fn D} (hVee : VeeAssumption Vee)
include hVee

omit [NeZero N] in
theorem rg_hamK_sub (K : ℝ) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemHsN 2 b) :
    hamK Vee K (a - b) = hamK Vee K a - hamK Vee K b := by
  rw [hamK, hamK, hamK, ne_ham0_sub hVee ha hb, smul_sub]
  abel

theorem rg_hamK_bound (K : ℝ) :
    ∃ C ≥ 0, ∀ a : Wf N D, MemHsN 2 a →
      MemL2N (hamK Vee K a) ∧ normL2SqN (hamK Vee K a) ≤ C * normHsSqN 2 a := by
  obtain ⟨C₀, hC₀, h0⟩ := ne_ham0_bound (N := N) hVee
  refine ⟨2 * C₀ + 2 * K ^ 2, by positivity, fun a ha => ?_⟩
  obtain ⟨h1, h1b⟩ := h0 a ha
  have hKa : MemL2N ((K : ℂ) • a) ∧ normL2SqN ((K : ℂ) • a) = K ^ 2 * normL2SqN a := by
    have e : ∀ p, ‖((K : ℂ) • a) p‖ ^ 2 = K ^ 2 * ‖a p‖ ^ 2 := fun p => by
      simp [mul_pow, sq_abs]
    refine ⟨(ha.memL2N.mul_left (K ^ 2)).congr fun p => (e p).symm, ?_⟩
    rw [normL2SqN, tsum_congr e, tsum_mul_left, normL2SqN]
  refine ⟨h1.add hKa.1, (normL2SqN_add_le h1 hKa.1).trans ?_⟩
  rw [hKa.2]
  have := ne_normL2SqN_le_H2 ha
  have := ne_normL2SqN_nonneg a
  nlinarith [sq_nonneg K]

theorem rg_hamK_sym (K : ℝ) {a b : Wf N D} (ha : MemHsN 2 a) (hb : MemHsN 2 b) :
    innerN a (hamK Vee K b) = innerN (hamK Vee K a) b := by
  obtain ⟨C₀, hC₀, h0⟩ := ne_ham0_bound (N := N) hVee
  rw [hamK, hamK, ne_inner_add_right (ne_summable_inner ha.memL2N (h0 b hb).1)
    (ne_summable_inner ha.memL2N (rg_memL2N_csmul (K : ℂ) hb.memL2N)),
    ne_inner_add_left (ne_summable_inner (h0 a ha).1 hb.memL2N)
    (ne_summable_inner (rg_memL2N_csmul (K : ℂ) ha.memL2N) hb.memL2N), ne_ham0_sym hVee ha hb,
    ne_inner_smul_right, ne_inner_smul_left, Complex.conj_ofReal]

end NeZero

end DFT.Continuum.Torus.TDDFT
