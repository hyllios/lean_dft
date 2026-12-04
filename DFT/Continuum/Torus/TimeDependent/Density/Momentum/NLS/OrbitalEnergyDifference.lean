/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyBound

/-!
# Difference energy before cancelling the traced current

The two differentiated kinetic pairings of Lemma 3.11 agree after summing over
spin configurations. This component estimate keeps their difference and allows
the common upper bound on the total H¹ norm of the difference.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {Vee : Fn D}

/-- The shifted component energy rate with the uncancelled kinetic commutator.
For a spinor all components can use the same squared H¹ bound `e`. -/
theorem orbital_energy_rate_with_defect (hD : D ≤ 3) (hVee : VeeAssumption Vee) {BV B CL K : ℝ} (hBV : 0 ≤ BV)
    (_hB : 0 ≤ B) (hCL : 0 ≤ CL) (hK : 0 ≤ K) :
    ∃ C0 ≥ 0, ∀ (Ψ Ψ' P P' : Wf N D) (V V' : Fn D) (e : ℝ),
      MemHsN 2 Ψ → MemHsN 2 Ψ' → MemH12 Ψ → MemH12 Ψ' → normH12Sq Ψ ≤ B →
      normH12Sq Ψ' ≤ B → MemHs 2 V → MemHs 2 V' → normHsSq 2 V ≤ BV → IsReal V → IsReal V' →
      normHsSqN 1 (Ψ - Ψ') ≤ e →
      I • P = hamAct Vee V Ψ → I • P' = hamAct Vee V' Ψ' →
      normL2Sq (V - V') ≤ CL * e →
      2 * (innerN (P - P') (hamAct Vee 0 (Ψ - Ψ'))).re
          + K * (2 * (innerN (P - P') (Ψ - Ψ')).re)
        + 2 * ((innerN (potAct (V - V') Ψ) (kinAct Ψ)).im -
          (innerN (potAct (V - V') Ψ') (kinAct Ψ')).im) ≤ C0 * e := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨C20, hC20, h20⟩ := ne_inner_potAct_bound (N := N) (D := D) (s₁ := 2) (s₂ := 0)
    (by norm_num) le_rfl (by linarith)
  obtain ⟨C02, hC02, h02⟩ := ne_inner_potAct_bound (N := N) (D := D) (s₁ := 0) (s₂ := 2)
    le_rfl (by norm_num) (by linarith)
  obtain ⟨Kc, hKc, hcomm⟩ := ne_comm_bound (N := N) hD
  obtain ⟨Kr, hKr, hrem⟩ := ne_kin_rem_bound (N := N) hD
  set C0 := 2 * (Kc * √BV + Kr * √CL * √B + √(C20 * (Cv * (2 * BV)))
    + √(C02 * (Cv * (CL * (2 * B))))) + 2 * K * (√(C20 * (2 * BV)) + √(C02 * (CL * (2 * B))))
    with hC0
  refine ⟨C0, by positivity, ?_⟩
  intro Ψ Ψ' P P' V V' e hΨ hΨ' hΨ12 hΨ'12 hBΨ hBΨ' hV hV' hBVV hVr hV'r hele
    hP hP' hlip
  have hΨL := hΨ.memL2N
  have hΨ'L := hΨ'.memL2N
  have hδ := ne_memHsN_sub hΨ hΨ'
  have hδ1 := (ne_memHsN_one hδ).1
  have he : 0 ≤ e := (ne_normHsSqN_nonneg 1 _).trans hele
  have hVs : Summable fun q => ‖V q‖ ^ 2 := hV.summable_sq
  have hV's : Summable fun q => ‖V' q‖ ^ 2 := hV'.summable_sq
  have hu : MemHs 2 (V - V') := hV.sub hV'
  have huL : MemL2 (V - V') := hu.memL2
  have hur : IsReal (V - V') := hVr.sub hV'r
  have hkδ := (ne_kinAct_bound hδ).1
  have hkΨ := (ne_kinAct_bound hΨ).1
  have hkΨ' := (ne_kinAct_bound hΨ').1
  obtain ⟨hvδ, hvδb'⟩ := hv _ hδ1
  have hvδb := hvδb'.trans (mul_le_mul_of_nonneg_left hele hCv)
  have hH : MemL2N (hamAct Vee 0 (Ψ - Ψ')) := by rw [ne_ham0_eq]; exact hkδ.add hvδ
  have hpVδ := ne_potAct_memL2N hD hV.memL2 hδ
  have hpuΨ := ne_potAct_memL2N hD huL hΨ
  have hpuΨ' := ne_potAct_memL2N hD huL hΨ'
  have hpuδ := ne_potAct_memL2N hD huL hδ
  have hW : MemL2N (potAct V (Ψ - Ψ') + potAct (V - V') Ψ') := hpVδ.add hpuΨ'
  -- `i ∂ₜ δ = H₀ δ + W`
  have hkin : kinAct (Ψ - Ψ') = kinAct Ψ - kinAct Ψ' := by funext p; simp [kinAct, mul_sub]
  have hXW : hamAct Vee V Ψ - hamAct Vee V' Ψ'
      = hamAct Vee 0 (Ψ - Ψ') + (potAct V (Ψ - Ψ') + potAct (V - V') Ψ') := by
    rw [ne_ham0_eq, potAct_sub hVs hΨL hΨ'L, ne_potAct_sub_left hVs hV's hΨ'L,
      veeAct_sub hVee.summable_sq hΨL hΨ'L, hkin]
    simp only [hamAct]
    abel
  have hPd : P - P' = (-I) • (hamAct Vee 0 (Ψ - Ψ') + (potAct V (Ψ - Ψ') + potAct (V - V') Ψ'))
      := by
    rw [← hXW, ← hP, ← hP', ← smul_sub, smul_smul]
    simp
  have hre : ∀ Y : Wf N D, (innerN (P - P') Y).re
      = -(innerN (hamAct Vee 0 (Ψ - Ψ') + (potAct V (Ψ - Ψ') + potAct (V - V') Ψ')) Y).im := by
    intro Y
    rw [hPd, ne_inner_smul_left]
    simp [Complex.mul_re]
  -- splitting the pairings
  set H := hamAct Vee 0 (Ψ - Ψ') with hHdef
  set W := potAct V (Ψ - Ψ') + potAct (V - V') Ψ' with hWdef
  have hHH : (innerN (H + W) H).im = (innerN W H).im := by
    rw [ne_inner_add_left (ne_summable_inner hH hH) (ne_summable_inner hW hH), Complex.add_im,
      ne_inner_self, Complex.ofReal_im, zero_add]
  have hHδ : (innerN H (Ψ - Ψ')).im = 0 := by
    have h1 := ne_ham0_sym hVee hδ hδ
    have h2 : conj (innerN H (Ψ - Ψ')) = innerN H (Ψ - Ψ') := by
      rw [← ne_inner_conj, h1]
    exact Complex.conj_eq_iff_im.mp h2
  have hWδ : (innerN (H + W) (Ψ - Ψ')).im = (innerN W (Ψ - Ψ')).im := by
    rw [ne_inner_add_left (ne_summable_inner hH hδ.memL2N) (ne_summable_inner hW hδ.memL2N),
      Complex.add_im, hHδ, zero_add]
  have hWH : innerN W H = innerN W (kinAct (Ψ - Ψ')) + innerN W (veeAct Vee (Ψ - Ψ')) := by
    rw [hHdef, ne_ham0_eq]
    exact ne_inner_add_right (ne_summable_inner hW hkδ) (ne_summable_inner hW hvδ)
  have hsplitW : ∀ Y : Wf N D, MemL2N Y → innerN W Y
      = innerN (potAct V (Ψ - Ψ')) Y + innerN (potAct (V - V') Ψ') Y := fun Y hY =>
    ne_inner_add_left (ne_summable_inner hpVδ hY) (ne_summable_inner hpuΨ' hY)
  -- the continuity-equation cancellation
  have hcanc : (innerN (potAct (V - V') Ψ') (kinAct (Ψ - Ψ'))).im
      = -(innerN (potAct (V - V') (Ψ - Ψ')) (kinAct Ψ)).im +
        ((innerN (potAct (V - V') Ψ) (kinAct Ψ)).im -
          (innerN (potAct (V - V') Ψ') (kinAct Ψ')).im) := by
    have hpu : potAct (V - V') Ψ' = potAct (V - V') Ψ - potAct (V - V') (Ψ - Ψ') := by
      rw [potAct_sub hu.summable_sq hΨL hΨ'L]; abel
    rw [hkin, ne_inner_sub_right (ne_summable_inner hpuΨ' hkΨ) (ne_summable_inner hpuΨ' hkΨ'),
      Complex.sub_im, hpu, ne_inner_sub_left (ne_summable_inner hpuΨ hkΨ)
      (ne_summable_inner hpuδ hkΨ), Complex.sub_im]
    ring
  -- the estimates
  have hF2 : Summable (fun q => (1 + kSq q) ^ (2 : ℝ) * ‖V q‖ ^ 2) ∧
      ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖V q‖ ^ 2 ≤ 2 * BV := by
    obtain ⟨s1, b1⟩ := ne_sum_le_of_le (F := fun q => (1 + kSq q) ^ (2 : ℝ) * ‖V q‖ ^ 2)
      (G := fun q => (1 + kSq q ^ 2) * ‖V q‖ ^ 2) (c := 2)
      (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _)) (fun q => by
        rw [Real.rpow_two]
        have := sq_nonneg (kSq q - 1)
        nlinarith [sq_nonneg ‖V q‖, mul_nonneg (sq_nonneg (kSq q - 1)) (sq_nonneg ‖V q‖)]) hV
    exact ⟨s1, b1.trans (by have : ∑' q, (1 + kSq q ^ 2) * ‖V q‖ ^ 2 = normHsSq 2 V := rfl
                            linarith)⟩
  have hF0 : Summable (fun q => (1 + kSq q) ^ (0 : ℝ) * ‖(V - V') q‖ ^ 2) ∧
      ∑' q, (1 + kSq q) ^ (0 : ℝ) * ‖(V - V') q‖ ^ 2 ≤ CL * e := by
    have hc : ∀ q, (1 + kSq q) ^ (0 : ℝ) * ‖(V - V') q‖ ^ 2 = ‖(V - V') q‖ ^ 2 := fun q => by
      rw [Real.rpow_zero, one_mul]
    simp only [hc]
    exact ⟨huL, hlip⟩
  have hδ0 : Summable (fun p => totWeight 0 p * ‖(Ψ - Ψ') p‖ ^ 2) ∧
      ∑' p, totWeight 0 p * ‖(Ψ - Ψ') p‖ ^ 2 ≤ e :=
    let h := ne_parts_H1 hδ1
    ⟨h.1, h.2.1.trans hele⟩
  have hn0 : normL2SqN (Ψ - Ψ') ≤ e := by
    have : normL2SqN (Ψ - Ψ') = ∑' p, totWeight 0 p * ‖(Ψ - Ψ') p‖ ^ 2 :=
      tsum_congr fun p => by rw [ne_totWeight_zero, one_mul]
    rw [this]; exact hδ0.2
  obtain ⟨sΨ'2, -, -, -, -, -⟩ := qb_summable_parts hΨ'12
  have nΨ'2 : ∑' p, totWeight 2 p * ‖Ψ' p‖ ^ 2 ≤ 2 * B :=
    (qb_summable_parts hΨ'12).2.1.trans (by linarith)
  have hnorm : ∀ z : ℂ, -z.im ≤ ‖z‖ := fun z =>
    (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
  -- (i) the commutator
  have t1 : -(innerN (potAct V (Ψ - Ψ')) (kinAct (Ψ - Ψ'))).im ≤ Kc * √BV * e := by
    refine (neg_le_abs _).trans ((hcomm V (Ψ - Ψ') hVr hV hδ).trans ?_)
    gcongr
    exact ne_normHsSqN_nonneg 1 _
  -- (ii) the kinetic remainder
  have t2 : (innerN (potAct (V - V') (Ψ - Ψ')) (kinAct Ψ)).im ≤ Kr * √CL * √B * e := by
    refine (Complex.im_le_norm _).trans ((hrem (V - V') (Ψ - Ψ') Ψ huL hδ1 hΨ12).trans ?_)
    have h1 : √(normL2Sq (V - V')) ≤ √CL * √e := by
      rw [← Real.sqrt_mul hCL]; exact Real.sqrt_le_sqrt hlip
    have h2 : √(normH12Sq Ψ) ≤ √B := Real.sqrt_le_sqrt hBΨ
    calc Kr * √(normL2Sq (V - V')) * √(normH12Sq Ψ) * √(normHsSqN 1 (Ψ - Ψ'))
        ≤ Kr * (√CL * √e) * √B * √e := by gcongr
      _ = Kr * √CL * √B * (√e * √e) := by ring
      _ = Kr * √CL * √B * e := by rw [Real.mul_self_sqrt he]
  -- (iii)–(vi) pairings
  have t3 : ‖innerN (potAct V (Ψ - Ψ')) (veeAct Vee (Ψ - Ψ'))‖
      ≤ √(C20 * (Cv * (2 * BV))) * e := by
    obtain ⟨-, h⟩ := h20 V (Ψ - Ψ') (veeAct Vee (Ψ - Ψ')) hF2.1 hδ0.1 hvδ
    refine ne_le_of_sq_le he (h.trans ?_)
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hvδb hC20) hF2.2
      (tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
      (by positivity)) hδ0.2 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
      (sq_nonneg _)) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have t4 : ‖innerN (potAct (V - V') Ψ') (veeAct Vee (Ψ - Ψ'))‖
      ≤ √(C02 * (Cv * (CL * (2 * B)))) * e := by
    obtain ⟨-, h⟩ := h02 (V - V') Ψ' (veeAct Vee (Ψ - Ψ')) hF0.1 sΨ'2 hvδ
    refine ne_le_of_sq_le he (h.trans ?_)
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hvδb hC02) hF0.2
      (tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
      (by positivity)) nΨ'2 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p)
      (sq_nonneg _)) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have t5 : ‖innerN (potAct V (Ψ - Ψ')) (Ψ - Ψ')‖ ≤ √(C20 * (2 * BV)) * e := by
    obtain ⟨-, h⟩ := h20 V (Ψ - Ψ') (Ψ - Ψ') hF2.1 hδ0.1 hδ.memL2N
    refine ne_le_of_sq_le he (h.trans ?_)
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn0 hC20) hF2.2
      (tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
      (by positivity)) hδ0.2 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
      (sq_nonneg _)) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have t6 : ‖innerN (potAct (V - V') Ψ') (Ψ - Ψ')‖ ≤ √(C02 * (CL * (2 * B))) * e := by
    obtain ⟨-, h⟩ := h02 (V - V') Ψ' (Ψ - Ψ') hF0.1 sΨ'2 hδ.memL2N
    refine ne_le_of_sq_le he (h.trans ?_)
    have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn0 hC02) hF0.2
      (tsum_nonneg fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _) (sq_nonneg _))
      (by positivity)) nΨ'2 (tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p)
      (sq_nonneg _)) (by positivity)
    exact this.trans (le_of_eq (by ring))
  -- assembly
  rw [hre, hre, hHH, hWδ, hWH, hsplitW _ hkδ, hsplitW _ hvδ, hsplitW _ hδ.memL2N]
  simp only [Complex.add_im]
  rw [hcanc]
  have n3 := hnorm (innerN (potAct V (Ψ - Ψ')) (veeAct Vee (Ψ - Ψ')))
  have n4 := hnorm (innerN (potAct (V - V') Ψ') (veeAct Vee (Ψ - Ψ')))
  have n5 := hnorm (innerN (potAct V (Ψ - Ψ')) (Ψ - Ψ'))
  have n6 := hnorm (innerN (potAct (V - V') Ψ') (Ψ - Ψ'))
  have ex : C0 * e = 2 * (Kc * √BV * e + Kr * √CL * √B * e + √(C20 * (Cv * (2 * BV))) * e
      + √(C02 * (Cv * (CL * (2 * B)))) * e)
      + 2 * K * (√(C20 * (2 * BV)) * e + √(C02 * (CL * (2 * B))) * e) := by
    rw [hC0]; ring
  rw [ex]
  nlinarith

end DFT.Continuum.Torus.TimeDependent.Density
