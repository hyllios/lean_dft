/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyOps

/-!
# The commutator of `-Δ` with a one-body potential, and the current

For a real one-body potential `f` and `Φ ∈ H²`, the imaginary part of `⟨∑ⱼ f(x_j) Φ, -ΔΦ⟩` is a
commutator: with `M_j Φ (p⃗) = ∑_q f̂(q) Φ̂(p⃗ - q e_j)`,
`⟨M_j Φ, -ΔΦ⟩ - ⟨-ΔΦ, M_j Φ⟩ = ∑_{p⃗,q} (|p_j - q|² - |p_j|²) conj Φ̂(p⃗) f̂(q) Φ̂(p⃗ - q e_j)`
(`ne_comm_identity`; the substitution `(p⃗, q) ↦ (p⃗ - q e_j, -q)` in an absolutely convergent
double series). For an (anti)symmetric `Φ` all particles give the same sum, and the sum over
`p⃗` is the divergence of the current, `∇·j_Φ(-q) / (iN)` (`ne_im_potAct_kin`). This is the
continuity-equation cancellation in the proof of Lemma 3.11 of arXiv:2611.22942.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

section NeZero

variable [NeZero N]

/-- `‖f(x_j) Φ‖²₂ ≤ C ‖f‖²₂ ‖Φ‖²_{H²}` (`D ≤ 3`), with absolutely convergent series. -/
theorem ne_Mj_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (j : Fin N) (f : Fn D) (Φ : Wf N D), MemL2 f → MemHsN 2 Φ →
      (∀ p, Summable fun q => ‖f q‖ * ‖Φ (Function.update p j (p j - q))‖) ∧
      MemL2N (neMj j f Φ) ∧ normL2SqN (neMj j f Φ) ≤ C * normL2Sq f * normHsSqN 2 Φ := by
  have hDr : (D : ℝ) / 2 < 0 + 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  obtain ⟨C, hC, hb⟩ := ne_mulJ_bound (N := N) (D := D) le_rfl (by norm_num) hDr
  refine ⟨C * (2 * (N : ℝ) ^ 2), by positivity, fun j f Φ hf hΦ => ?_⟩
  have hf' : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * ‖f q‖ ^ 2 :=
    (show Summable fun q => ‖f q‖ ^ 2 from hf).congr fun q => by rw [Real.rpow_zero, one_mul]
  obtain ⟨hw, hwb⟩ := ne_totWeight_two_summable hΦ
  obtain ⟨hpt, hsm, hle⟩ := hb j (fun q => ‖f q‖) (fun r => ‖Φ r‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hf' hw
  have hptw : ∀ p, ‖neMj j f Φ p‖ ^ 2
      ≤ neMulJ j (fun q => ‖f q‖) (fun r => ‖Φ r‖) p ^ 2 := fun p => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_tsum_le_tsum_norm ((hpt p).congr fun q => (norm_mul _ _).symm)).trans
      (le_of_eq ?_)
    exact tsum_congr fun q => norm_mul _ _
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hptw hsm
  refine ⟨hpt, hs, (Summable.tsum_le_tsum hptw hs hsm).trans (hle.trans ?_)⟩
  have hF : ∑' q, (1 + kSq q) ^ (0 : ℝ) * ‖f q‖ ^ 2 = normL2Sq f := by
    simp [Real.rpow_zero, normL2Sq]
  rw [hF]
  have h0 : 0 ≤ C * normL2Sq f := mul_nonneg hC (tsum_nonneg fun _ => sq_nonneg _)
  calc C * normL2Sq f * ∑' p, totWeight 2 p * ‖Φ p‖ ^ 2
      ≤ C * normL2Sq f * (2 * (N : ℝ) ^ 2 * normHsSqN 2 Φ) := mul_le_mul_of_nonneg_left hwb h0
    _ = _ := by ring

theorem ne_potAct_memL2N (hD : D ≤ 3) {f : Fn D} {Φ : Wf N D} (hf : MemL2 f)
    (hΦ : MemHsN 2 Φ) : MemL2N (potAct f Φ) := by
  obtain ⟨C, -, hb⟩ := ne_Mj_bound (N := N) hD
  rw [ne_potAct_eq_sum]
  exact ne_memL2N_sum _ fun j _ => (hb j f Φ hf hΦ).2.1

/-- **The commutator identity**: for `f` real in `ℓ²` and `Φ ∈ H²` (`D ≤ 3`),
`⟨M_j Φ, -ΔΦ⟩ - ⟨-ΔΦ, M_j Φ⟩ = ∑_{p⃗,q} (|p_j - q|² - |p_j|²) conj Φ̂(p⃗) f̂(q) Φ̂(p⃗ - q e_j)`,
with an absolutely convergent double series. -/
theorem ne_comm_identity (hD : D ≤ 3) {f : Fn D} (hf : ∀ q, f (-q) = conj (f q))
    (hf2 : MemL2 f) {Φ : Wf N D} (hΦ : MemHsN 2 Φ) (j : Fin N) :
    Summable (fun x : (Fin N → Mom D) × Mom D => ((kSq (x.1 j - x.2) - kSq (x.1 j) : ℝ) : ℂ)
        * (conj (Φ x.1) * (f x.2 * Φ (Function.update x.1 j (x.1 j - x.2))))) ∧
      innerN (neMj j f Φ) (kinAct Φ) - innerN (kinAct Φ) (neMj j f Φ)
        = ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
          * (conj (Φ p) * (f q * Φ (Function.update p j (p j - q)))) := by
  have hDr : (D : ℝ) / 2 < 0 + 2 := by
    have : (D : ℝ) ≤ 3 := by exact_mod_cast hD
    linarith
  obtain ⟨C, -, hb⟩ := ne_mulJ_pair (N := N) (D := D) le_rfl (by norm_num) hDr
  have ha2 : Summable fun p => (kSqN p * ‖Φ p‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hΦ
    rw [mul_pow]
    nlinarith [sq_nonneg ‖Φ p‖]
  have hf' : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * ‖f q‖ ^ 2 :=
    (show Summable fun q => ‖f q‖ ^ 2 from hf2).congr fun q => by rw [Real.rpow_zero, one_mul]
  obtain ⟨hpt, hsum, -⟩ := hb j (fun p => kSqN p * ‖Φ p‖) (fun q => ‖f q‖) (fun r => ‖Φ r‖)
    (fun p => mul_nonneg (kSqN_nonneg p) (norm_nonneg _)) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) ha2 hf' (ne_totWeight_two_summable hΦ).1
  obtain ⟨g, hgd⟩ : ∃ g : (Fin N → Mom D) × Mom D → ℝ, ∀ x, g x =
      kSqN x.1 * ‖Φ x.1‖ * (‖f x.2‖ * ‖Φ (Function.update x.1 j (x.1 j - x.2))‖) :=
    ⟨_, fun _ => rfl⟩
  have hg : Summable g := by
    refine (summable_prod_of_nonneg fun x => ?_).mpr ⟨fun p => ?_, ?_⟩
    · rw [hgd]
      exact mul_nonneg (mul_nonneg (kSqN_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp only [hgd]
      exact (hpt p).mul_left _
    · refine hsum.congr fun p => ?_
      simp only [hgd, neMulJ]
      exact tsum_mul_left.symm
  obtain ⟨F1, hF1d⟩ : ∃ F : (Fin N → Mom D) × Mom D → ℂ, ∀ x, F x =
      conj (f x.2 * Φ (Function.update x.1 j (x.1 j - x.2))) * ((kSqN x.1 : ℂ) * Φ x.1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F2, hF2d⟩ : ∃ F : (Fin N → Mom D) × Mom D → ℂ, ∀ x, F x =
      conj ((kSqN x.1 : ℂ) * Φ x.1) * (f x.2 * Φ (Function.update x.1 j (x.1 j - x.2))) :=
    ⟨_, fun _ => rfl⟩
  have hk : ∀ p : Fin N → Mom D, ‖((kSqN p : ℝ) : ℂ)‖ = kSqN p := fun p => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kSqN_nonneg p)]
  have hn1 : ∀ x, ‖F1 x‖ ≤ g x := fun x => by
    rw [hF1d, hgd]
    simp only [norm_mul, Complex.norm_conj, hk]
    exact le_of_eq (by ring)
  have hn2 : ∀ x, ‖F2 x‖ ≤ g x := fun x => by
    rw [hF2d, hgd]
    simp only [norm_mul, Complex.norm_conj, hk]
    exact le_of_eq (by ring)
  have hF1 : Summable F1 := Summable.of_norm_bounded hg hn1
  have hF2 : Summable F2 := Summable.of_norm_bounded hg hn2
  have hLneg : ∀ q : Mom D, Pi.single (M := fun _ : Fin N => Mom D) j (-q) = -Pi.single j q :=
    fun q => by rw [Pi.single_neg]
  obtain ⟨R, hRd⟩ : ∃ R : ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D),
      ∀ x, R x = (x.1 - Pi.single (M := fun _ : Fin N => Mom D) j x.2, -x.2) :=
    ⟨reflEquiv (fun q => Pi.single (M := fun _ : Fin N => Mom D) j q) hLneg, fun _ => rfl⟩
  have hUR : ∀ (p : Fin N → Mom D) (q : Mom D),
      Function.update (p - Pi.single j q) j ((p - Pi.single j q : Fin N → Mom D) j - -q) = p :=
      fun p q => by
    rw [update_sub_eq, Pi.single_neg, sub_neg_eq_add, sub_add_cancel]
  have hF1R : ∀ x, F1 (R x) = ((kSqN (Function.update x.1 j (x.1 j - x.2)) : ℝ) : ℂ)
      * (conj (Φ x.1) * (f x.2 * Φ (Function.update x.1 j (x.1 j - x.2)))) := fun x => by
    obtain ⟨p, q⟩ := x
    rw [hRd, hF1d]
    simp only
    rw [hUR]
    have e : p - Pi.single j q = Function.update p j (p j - q) := (update_sub_eq p j q).symm
    rw [e, hf, map_mul, Complex.conj_conj]
    ring
  have hF1Rs : Summable (fun x => F1 (R x)) := R.summable_iff.mpr hF1
  have hI1 : innerN (neMj j f Φ) (kinAct Φ) = ∑' p, ∑' q, F1 (R (p, q)) := by
    rw [← hF1Rs.tsum_prod, R.tsum_eq F1, hF1.tsum_prod]
    simp only [innerN, neMj, kinAct, hF1d, Complex.conj_tsum, ← tsum_mul_right]
  have hI2 : innerN (kinAct Φ) (neMj j f Φ) = ∑' p, ∑' q, F2 (p, q) := by
    simp only [innerN, neMj, kinAct, hF2d, ← tsum_mul_left]
  have hterm : ∀ p q, F1 (R (p, q)) - F2 (p, q) = ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
      * (conj (Φ p) * (f q * Φ (Function.update p j (p j - q)))) := fun p q => by
    rw [hF1R, hF2d]
    simp only [ne_kSqN_update, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  refine ⟨(hF1Rs.sub hF2).congr fun x => hterm x.1 x.2, ?_⟩
  rw [hI1, hI2, ← (hF1Rs.prod).tsum_sub hF2.prod]
  refine tsum_congr fun p => ?_
  rw [← ((hF1Rs.prod_factor p)).tsum_sub (hF2.prod_factor p)]
  exact tsum_congr fun q => hterm p q

omit [NeZero N] in
theorem ne_inner_sum_left {ι : Type*} (s : Finset ι) {M : ι → Wf N D} {Y : Wf N D}
    (h : ∀ i ∈ s, Summable fun p => conj (M i p) * Y p) :
    innerN (∑ i ∈ s, M i) Y = ∑ i ∈ s, innerN (M i) Y := by
  simp only [innerN, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Summable.tsum_finsetSum h

/-- The commutator identity summed over the particles:
`⟨∑ⱼ f(x_j) Φ, -ΔΦ⟩ - conj ⟨∑ⱼ f(x_j) Φ, -ΔΦ⟩ = ∑ⱼ ∑_{p⃗,q} (|p_j - q|² - |p_j|²) …`. -/
theorem ne_potAct_kin_sub_conj (hD : D ≤ 3) {f : Fn D} (hf : IsReal f) (hf2 : MemL2 f)
    {Φ : Wf N D} (hΦ : MemHsN 2 Φ) :
    innerN (potAct f Φ) (kinAct Φ) - conj (innerN (potAct f Φ) (kinAct Φ))
      = ∑ j, ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
          * (conj (Φ p) * (f q * Φ (Function.update p j (p j - q)))) := by
  obtain ⟨C, -, hb⟩ := ne_Mj_bound (N := N) hD
  have hk := (ne_kinAct_bound hΦ).1
  have hs : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      Summable fun p => conj (neMj j f Φ p) * kinAct Φ p :=
    fun j _ => ne_summable_inner (hb j f Φ hf2 hΦ).2.1 hk
  rw [ne_potAct_eq_sum, ne_inner_sum_left _ hs, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ne_inner_conj]
  exact (ne_comm_identity hD hf hf2 hΦ j).2

/-- For an (anti)symmetric `Φ`, every particle gives the same commutator sum. -/
theorem ne_comm_swap_eq {fermionic : Bool} {Φ : Wf N D} (hsym : IsSymm fermionic Φ) (f : Fn D)
    (j : Fin N) :
    ∑' p, ∑' q, ((kSq (p j - q) - kSq (p j) : ℝ) : ℂ)
        * (conj (Φ p) * (f q * Φ (Function.update p j (p j - q))))
      = ∑' p, ∑' q, ((kSq (p 0 - q) - kSq (p 0) : ℝ) : ℂ)
        * (conj (Φ p) * (f q * Φ (Function.update p 0 (p 0 - q)))) := by
  set τ := Equiv.swap (0 : Fin N) j with hτ
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign τ : ℤ) : ℂ) else 1 with hε
  have hεε : conj ε * ε = 1 := by
    rw [hε]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · simp
  rw [← (fbPermEquiv (D := D) τ).tsum_eq]
  refine tsum_congr fun p => tsum_congr fun q => ?_
  simp only [ne_fbPermEquiv_apply, hτ, ne_comp_swap_apply]
  rw [← ne_update_swap, hsym, hsym]
  rw [← hε, map_mul]
  linear_combination (((kSq (p 0 - q) - kSq (p 0) : ℝ) : ℂ) * (conj (Φ p) *
    (f q * Φ (Function.update p 0 (p 0 - q))))) * hεε

/-- The particle-`1` commutator sum is the divergence of the current:
`∑_{p⃗,q} (|p₁ - q|² - |p₁|²) conj Φ̂(p⃗) f̂(q) Φ̂(p⃗ - q e₁) = ∑_q f̂(q) ∇·j_Φ(-q) / (iN)`. -/
theorem ne_comm_zero_eq {Φ : Wf N D} (hΦ : MemHsN 2 Φ) {f : Fn D}
    (hG : Summable (fun x : (Fin N → Mom D) × Mom D => ((kSq (x.1 0 - x.2) - kSq (x.1 0) : ℝ) : ℂ)
        * (conj (Φ x.1) * (f x.2 * Φ (Function.update x.1 0 (x.1 0 - x.2)))))) :
    ∑' p, ∑' q, ((kSq (p 0 - q) - kSq (p 0) : ℝ) : ℂ)
        * (conj (Φ p) * (f q * Φ (Function.update p 0 (p 0 - q))))
      = ∑' q, f q * (divCurrent Φ (-q) / (I * N)) := by
  have hN0 : (I * N : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hG' : Summable (Function.uncurry fun (p : Fin N → Mom D) (q : Mom D) =>
      ((kSq (p 0 - q) - kSq (p 0) : ℝ) : ℂ)
        * (conj (Φ p) * (f q * Φ (Function.update p 0 (p 0 - q))))) := hG
  rw [← hG'.tsum_comm]
  refine tsum_congr fun q => ?_
  have hd := divCurrent_eq Φ (-q)
    ((summable_pairS hΦ.memL2N hΦ.lapOne (Pi.single 0 (-q))).congr fun pv => by
      rw [update_zero_add])
    ((summable_pairS hΦ.lapOne hΦ.memL2N (Pi.single 0 (-q))).congr fun pv => by
      rw [update_zero_add])
  have hk : ∀ pv : Fin N → Mom D, kDot (-q) (pv 0) + kDot (-q) (pv 0 - q)
      = kSq (pv 0 - q) - kSq (pv 0) := fun pv => by
    have := kSq_add_sub (pv 0) (-q)
    rw [← sub_eq_add_neg] at this
    linarith
  simp only [← sub_eq_add_neg] at hd
  rw [hd, mul_div_cancel_left₀ _ hN0, ← tsum_mul_left]
  exact tsum_congr fun p => by rw [hk]; ring

/-- **The continuity-equation cancellation**: for `Φ ∈ H²` (anti)symmetric and `f` real in `ℓ²`,
`2i Im ⟨∑ⱼ f(x_j) Φ, -ΔΦ⟩ = N ∑_q f̂(q) ∇·j_Φ(-q) / (iN)` depends on `Φ` only through `∇·j_Φ`. -/
theorem ne_im_potAct_kin (hD : D ≤ 3) {f : Fn D} (hf : IsReal f) (hf2 : MemL2 f)
    {fermionic : Bool} {Φ : Wf N D} (hsym : IsSymm fermionic Φ) (hΦ : MemHsN 2 Φ) :
    innerN (potAct f Φ) (kinAct Φ) - conj (innerN (potAct f Φ) (kinAct Φ))
      = N * ∑' q, f q * (divCurrent Φ (-q) / (I * N)) := by
  rw [ne_potAct_kin_sub_conj hD hf hf2 hΦ]
  simp_rw [ne_comm_swap_eq hsym f]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ne_comm_zero_eq hΦ (ne_comm_identity hD hf hf2 hΦ 0).1]

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
