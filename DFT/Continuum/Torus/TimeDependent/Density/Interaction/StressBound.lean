/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.Stress
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents

/-!
# Asymmetric real-exponent bound for the bilinear force stress

## Main results

* `qFullStress_bound` is the intermediate Sobolev estimate in the proof of Lemma 3.5.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

variable {D N : ℕ} [NeZero N]

private def Bounded (s : ℝ) (f : Fn D) (R : ℝ) := MemHsR s f ∧ normHsRSq s f ≤ R

private theorem weight_pos' (s : ℝ) (m : Mom D) : 0 ≤ 1 + kSq m ^ s :=
  add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg _) _)

private theorem bounded_mul {s R K : ℝ} {f u : Fn D} (hb : Bounded s f R)
    (hu : ∀ m, ‖u m‖ ≤ K) : Bounded s (u * f) (K ^ 2 * R) := by
  have hle m : (1 + kSq m ^ s) * ‖(u * f) m‖ ^ 2 ≤ K ^ 2 * ((1 + kSq m ^ s) * ‖f m‖ ^ 2) := by
    rw [Pi.mul_apply, norm_mul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu m) 2)
      (mul_nonneg (weight_pos' s m) (sq_nonneg _))
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_pos' s m) (sq_nonneg _))
    hle (hb.1.mul_left _)
  exact ⟨hs, (hs.tsum_le_tsum hle (hb.1.mul_left _)).trans
    (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _))⟩

private theorem bounded_sum {s R : ℝ} {ι : Type} [Fintype ι] (f : ι → Fn D)
    (hb : ∀ i, Bounded s (f i) R) :
    Bounded s (∑ i, f i) ((Fintype.card ι : ℝ) ^ 2 * R) := by
  classical
  let k : ℝ := Fintype.card ι
  let a i m := (1 + kSq m ^ s) * ‖f i m‖ ^ 2
  have hle m : (1 + kSq m ^ s) * ‖(∑ i, f i) m‖ ^ 2 ≤ k * ∑ i, a i m := by
    rw [Finset.sum_apply]
    have hn := norm_sum_le Finset.univ (fun i => f i m)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i m‖))
    have h := mul_le_mul_of_nonneg_left hsq (weight_pos' s m)
    simpa only [a, k, Finset.card_univ, ← Finset.mul_sum, mul_left_comm] using h
  have ha i : Summable (a i) := (hb i).1
  have hsm := (summable_sum (fun i (_ : i ∈ Finset.univ) => ha i)).mul_left k
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_pos' s m) (sq_nonneg _))
    hle hsm
  refine ⟨hs, (hs.tsum_le_tsum hle hsm).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ha i)]
  calc k * ∑ i, ∑' m, a i m ≤ k * ∑ _ : ι, R := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun i _ => (hb i).2
    _ = _ := by simp [k, sq, nsmul_eq_mul, mul_assoc]

private theorem bounded_add {s A B : ℝ} {f g : Fn D} (hf : Bounded s f A)
    (hg : Bounded s g B) : Bounded s (f + g) (2 * (A + B)) := by
  let w (m : Mom D) := 1 + kSq m ^ s
  have hle m : w m * ‖(f + g) m‖ ^ 2 ≤
      2 * (w m * ‖f m‖ ^ 2 + w m * ‖g m‖ ^ 2) := by
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f m) (g m)) 2).trans
      (show (‖f m‖ + ‖g m‖)^2 ≤ 2 * (‖f m‖^2 + ‖g m‖^2) by nlinarith [sq_nonneg (‖f m‖-‖g m‖)])
    have h' := mul_le_mul_of_nonneg_left h (weight_pos' s m)
    change _ ≤ 2 * (w m * _ + w m * _)
    exact h'.trans_eq (by dsimp only [w]; ring)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (weight_pos' s m) (sq_nonneg _))
    hle ((hf.1.add hg.1).mul_left 2)
  refine ⟨hs, (hs.tsum_le_tsum hle ((hf.1.add hg.1).mul_left 2)).trans ?_⟩
  rw [tsum_mul_left, hf.1.tsum_add hg.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hf.2 hg.2) (by norm_num)

private noncomputable def bracketPower (r : ℝ) (q : Mom D) := (1 + kSq q) ^ (r / 2)

omit [NeZero N] in
private theorem weight_eq (r : ℝ) (a : Wf N D) (p) :
    ‖rgMul (bracketPower r) a p‖ ^ 2 = totWeight r p * ‖a p‖ ^ 2 := by
  simp only [rgMul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    bracketPower, totWeight]
  rw [← Real.rpow_mul_natCast (bracket_pos _).le]
  norm_num

private def Weighted (r : ℝ) (a : Wf N D) (K : ℝ) :=
  Summable (fun p => totWeight r p * ‖a p‖ ^ 2) ∧ totNormSq r (fun p => ‖a p‖) ≤ K

omit [NeZero N] in
private theorem weighted_of_L2 {r K : ℝ} {a : Wf N D}
    (h : MemL2N (rgMul (bracketPower r) a)) (hk : normL2SqN (rgMul (bracketPower r) a) ≤ K) :
    Weighted r a K := by
  simpa only [Weighted, MemL2N, normL2SqN, weight_eq, totNormSq] using And.intro h hk

omit [NeZero N] in
private theorem weighted_L2 {r K : ℝ} (hr : 0 ≤ r) {a : Wf N D} (h : Weighted r a K) :
    MemL2N a := ne_summable_sq_of_weight (ne_one_le_totWeight hr) h.1

private theorem weighted_inputs {V : Fn D} {C : ℝ}
    (hv : ∀ a : Wf N D, MemHsN 1 a →
      MemL2N (veeAct V a) ∧ normL2SqN (veeAct V a) ≤ C * normHsSqN 1 a)
    {r : ℝ} {a : Wf N D} (ha : MemHsN 1 (rgMul (bracketPower r) a)) :
    let A := max 1 C * normHsSqN 1 (rgMul (bracketPower r) a)
    Weighted r a A ∧ Weighted r (veeAct V a) A ∧ ∀ i, Weighted r (derivCoeff a i) A := by
  let u := rgMul (bracketPower r) a
  have hu : 0 ≤ normHsSqN 1 u := ne_normHsSqN_nonneg _ _
  have hle : normHsSqN 1 u ≤ max 1 C * normHsSqN 1 u := le_mul_of_one_le_left hu (le_max_left _ _)
  have hm : MemL2N u := memL2N_of_memHsN ha
  have hpt p : ‖u p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖u p‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by simp [kSqN_nonneg])
  refine ⟨weighted_of_L2 hm ((hm.tsum_le_tsum hpt ha).trans hle), ?_, fun i => ?_⟩
  · have hv' := hv u ha
    rw [rg_veeAct_rgMul] at hv'
    exact weighted_of_L2 hv'.1 (hv'.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))
  · have hpt p : ‖derivCoeff u i p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖u p‖ ^ 2 := by
      have he : derivCoeff u i p = ((kComp (p 0) i : ℝ) : ℂ) * Complex.I * u p := by
        dsimp only [derivCoeff, kComp]; push_cast; ring
      rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, pow_one]
      exact mul_le_mul_of_nonneg_right
        ((ke_kComp_sq_le _ _).trans ((kSq_le_kSqN p 0).trans (le_add_of_nonneg_left zero_le_one)))
        (sq_nonneg _)
    have hg := memL2N_derivCoeff ha i
    have heq : derivCoeff u i = rgMul (bracketPower r) (derivCoeff a i) := by
      funext p; dsimp [u, rgMul, derivCoeff]; ring
    apply weighted_of_L2
    · rwa [← heq]
    · rw [← heq]
      exact (hg.tsum_le_tsum hpt ha).trans hle

/-- The real-exponent asymmetric bound for the regularized full stress of Lemma 3.5. -/
theorem qFullStress_bound {V : Fn D} (hV : VeeAssumption V) {s s₁ s₂ : ℝ}
    (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : s ≤ s₂) (hsum : s + D / 2 < s₁ + s₂) :
    ∃ C ≥ (0 : ℝ), ∀ a b : Wf N D,
      let A := rgMul (fun q => (1 + kSq q) ^ (s₁ / 2)) a
      let B := rgMul (fun q => (1 + kSq q) ^ (s₂ / 2)) b
      MemHsN 1 A → MemHsN 1 B →
      let f := fun m => ((1 + kSq m : ℝ) : ℂ)⁻¹ * qFullStress V a b m
      MemHsR s f ∧ √(normHsRSq s f) ≤ C * √(normHsSqN 1 A) * √(normHsSqN 1 B)
  := by
  obtain ⟨C, hC, hbil⟩ := paper_lemma_3_3_real (N := N) hs h₁ h₂ hsum
  obtain ⟨Cv, _, hv⟩ := ne_veeAct_bound (N := N) hV
  let U := max 1 Cv
  let K := (2 * (2 * (16 * (D : ℝ)^4 + 4) + 16 * (D : ℝ)^2)) * (C ^ 2 * U ^ 2)
  refine ⟨√K, Real.sqrt_nonneg _, fun a b ha hb => ?_⟩
  let X := normHsSqN 1 (rgMul (bracketPower s₁) a)
  let Y := normHsSqN 1 (rgMul (bracketPower s₂) b)
  have hX : 0 ≤ X := ne_normHsSqN_nonneg _ _
  have hY : 0 ≤ Y := ne_normHsSqN_nonneg _ _
  have hU : 0 ≤ U := le_trans zero_le_one (le_max_left _ _)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let R := C ^ 2 * (U * X) * (U * Y)
  obtain ⟨ha₀, haV, hag⟩ := weighted_inputs hv ha
  obtain ⟨hb₀, hbV, hbg⟩ := weighted_inputs hv hb
  have rho {x y : Wf N D} (hx : Weighted s₁ x (U * X)) (hy : Weighted s₂ y (U * Y)) :
      Bounded s (rhoBil x y) R := by
    have he := (hbil x y (weighted_L2 (hs.trans h₁) hx) (weighted_L2 (hs.trans h₂) hy)
      hx.1 hy.1).2
    have h := he.2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hC)
        (Real.sqrt_le_sqrt hy.2) (Real.sqrt_nonneg _) (by positivity))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    simpa only [Bounded, R, mul_pow, Real.sq_sqrt (normHsRSq_nonneg _),
      Real.sq_sqrt (mul_nonneg hU hX), Real.sq_sqrt (mul_nonneg hU hY)] using And.intro he.1 hsq
  let d (m : Mom D) : ℂ := ((1 + kSq m : ℝ) : ℂ)⁻¹
  let kin (i j : Fin D) (m : Mom D) := d m * (-4) * (kComp m i : ℂ) * kComp m j
  let lap (m : Mom D) := d m * (-2) * (kSq m : ℂ)
  let grad (i : Fin D) (m : Mom D) := d m * (-2) * Complex.I * (kComp m i : ℂ)
  have hd m : ‖d m‖ = (1 + kSq m)⁻¹ := by
    simp only [d, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (bracket_pos _)]
  have hkin i j m : ‖kin i j m‖ ≤ 4 := by
    simp only [kin, norm_mul, hd, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    rw [show (1 + kSq m)⁻¹ * 4 * |kComp m i| * |kComp m j| =
      (1 + kSq m)⁻¹ * (4 * (|kComp m i| * |kComp m j|)) by ring, inv_mul_le_iff₀ (bracket_pos _)]
    have hi := ke_kComp_sq_le m i
    have hj := ke_kComp_sq_le m j
    nlinarith [sq_nonneg (|kComp m i| - |kComp m j|), sq_abs (kComp m i), sq_abs (kComp m j)]
  have hlap m : ‖lap m‖ ≤ 2 := by
    simp only [lap, norm_mul, hd, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (kSq_nonneg m), mul_assoc, inv_mul_le_iff₀ (bracket_pos _)]
    linarith
  have hgrad i m : ‖grad i m‖ ≤ 2 := by
    simp only [grad, norm_mul, hd, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_assoc, inv_mul_le_iff₀ (bracket_pos _)]
    linarith [ke_abs_kComp_le m i]
  let kinTerm i j := kin i j * rhoBil (derivCoeff a i) (derivCoeff b j)
  let lapTerm := lap * rhoBil a (veeAct V b)
  let gradTerm i := grad i * (rhoBil (derivCoeff a i) (veeAct V b) +
    rhoBil (veeAct V a) (derivCoeff b i))
  have h₁' i := bounded_sum (kinTerm i) (fun j => bounded_mul (rho (hag i) (hbg j)) (hkin i j))
  have h₂' := bounded_mul (rho ha₀ hbV) hlap
  have h₃' := bounded_sum gradTerm (fun i =>
    bounded_mul (bounded_add (rho (hag i) hbV) (rho haV (hbg i))) (hgrad i))
  have h := bounded_add (bounded_add (bounded_sum _ h₁') h₂') h₃'
  let f (m : Mom D) := d m * qFullStress V a b m
  have he : (∑ i, ∑ j, kinTerm i j) + lapTerm + (∑ i, gradTerm i) = f := by
    funext m
    simp only [kinTerm, lapTerm, gradTerm, Pi.mul_apply, Pi.add_apply, Finset.sum_apply,
      f, qFullStress, qFullInteraction, kin, lap, grad, Finset.mul_sum]
    simp only [mul_add, mul_sub, Finset.mul_sum, mul_assoc, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
    ring_nf
    simp only [sub_eq_add_neg, ← neg_add, Finset.sum_neg_distrib]
  rw [he] at h
  refine ⟨h.1, paper_aux_sqrt_le hK hX (h.2.trans_eq ?_)⟩
  change _ = K * X * Y
  simp only [R, K, Fintype.card_fin]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
