/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.CoulombRegularity
import QM.ManyBody.Torus.VeeOp
import ForMathlib.Analysis.Normed.FiniteSchur
import ForMathlib.Analysis.Fourier.CubicLatticeConvolution

/-! # The periodic three-dimensional Coulomb interaction satisfies Assumption 2.1 -/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

private noncomputable def radius (m : Mom 3) := 1 + ‖m‖

private theorem radius_pos (m : Mom 3) : 0 < radius m := by
  dsimp [radius]
  positivity

private theorem radius_bound (m : Mom 3) : radius m ^ 2 ≤ 2 * (1 + kSq m) := by
  let Z := ∑ i, (m i : ℝ) ^ 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖m‖ ≤ √Z := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Real.sq_sqrt hZ] at hsq
  have hpi : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hk : Z ≤ kSq m := le_mul_of_one_le_left hZ hpi
  dsimp [radius]
  nlinarith [sq_nonneg (‖m‖ - 1)]

private theorem kernel_bound (m : Mom 3) :
    ‖periodicCoulombCoeff m‖ ≤ (16 * Real.pi) * radius m ^ (-2 : ℝ) := by
  have h := radius_pos m
  rw [Real.rpow_neg h.le, Real.rpow_two, periodicCoulombCoeff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (kSq_nonneg m))]
  by_cases hm : m = 0
  · subst m
    simp [kSq, mul_nonneg (by positivity : 0 ≤ 16 * Real.pi) (by positivity : 0 ≤ (radius 0 ^ 2)⁻¹)]
  · have hk : 1 ≤ kSq m := by nlinarith [ke_four_pi_sq_le_kSq hm,Real.pi_gt_three]
    have hp : 0 < kSq m := by linarith
    have hR : radius m ^ 2 ≤ 4 * kSq m := by linarith [radius_bound m]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp (sq_pos_of_pos h)]
    nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 4 * Real.pi)]

private theorem form_of_lattice
    (conv : ∀ s : ℝ, 1 < s → s < 3 → ∃ C ≥ 0, ∀ p : Mom 3, ∀ F : Finset (Mom 3),
      (∑ q ∈ F, radius (p-q)^(-2 : ℝ) * radius q^(-s)) ≤ C * radius p^(1-s)) :
    VeeAssumption periodicCoulombCoeff := by
  classical
  obtain ⟨A,hA,rows⟩ := conv (5/2) (by norm_num) (by norm_num)
  obtain ⟨B,hB,cols⟩ := conv (3/2) (by norm_num) (by norm_num)
  let K (p q : Mom 3) := radius (p-q)^(-2 : ℝ) * radius q^(-1 : ℝ)
  let u (q : Mom 3) := radius q^(-(3/2) : ℝ)
  have hk (p q) : 0 ≤ K p q := mul_nonneg (Real.rpow_nonneg (radius_pos _).le _)
    (Real.rpow_nonneg (radius_pos _).le _)
  have hu q : 0 < u q := Real.rpow_pos_of_pos (radius_pos q) _
  have row p F : (∑ q ∈ F, K p q * u q) ≤ A * u p := by
    have h := rows p F
    norm_num at h
    calc (∑ q ∈ F, K p q * u q) = ∑ q ∈ F, radius (p-q)^(-2 : ℝ) * radius q^(-(5/2) : ℝ) := by
           apply Finset.sum_congr rfl
           intro q _
           dsimp only [K,u]
           rw [mul_assoc,← Real.rpow_add (radius_pos _)]
           norm_num
         _ ≤ _ := by convert h using 1; norm_num [u]
  have col q G : (∑ p ∈ G, K p q * u p) ≤ B * u q := by
    have e (p) : K p q * u p =
        (radius (q-p)^(-2 : ℝ) * radius p^(-(3/2) : ℝ)) * radius q^(-1 : ℝ) := by
      simp only [K,u,radius,norm_sub_rev p q]
      ring
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_mul]
    calc _ ≤ (B * radius q^(1-(3/2 : ℝ))) * radius q^(-1 : ℝ) :=
           mul_le_mul_of_nonneg_right (cols q G) (Real.rpow_nonneg (radius_pos _).le _)
         _ = _ := by dsimp only [u]; rw [mul_assoc, ← Real.rpow_add (radius_pos _)]; norm_num
  refine ⟨fun q => by simp [periodicCoulombCoeff,kSq_neg], fun q => Complex.conj_ofReal _,
    ⟨(16*Real.pi)^2 * (A*B) * 2, ?_⟩⟩
  intro f hf
  let F := hf.toFinset
  have hf0 q (hq : q ∉ F) : f q = 0 := by
    simpa [F,Function.mem_support] using hq
  let x (q : Mom 3) := radius q * ‖f q‖
  have hx q : 0 ≤ x q := mul_nonneg (radius_pos q).le (norm_nonneg _)
  let y (p : Mom 3) := ∑ q ∈ F, K p q * x q
  have hy := ForMathlib.schur_finite_input K hk u u hu hu hA row col F x
  have hmajor (p : Mom 3) : ‖keConv periodicCoulombCoeff f p‖^2 ≤ (16*Real.pi)^2 * y p ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [vo_conv_eq,tsum_eq_sum (s := F) fun q hq => by rw [hf0 _ hq, mul_zero]]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [y]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [norm_mul]
    calc _ ≤ ((16*Real.pi) * radius (p-q)^(-2 : ℝ)) * ‖f q‖ :=
           mul_le_mul_of_nonneg_right (kernel_bound _) (norm_nonneg _)
         _ = _ := by
           dsimp only [K,x]
           rw [Real.rpow_neg_one]
           field_simp [(radius_pos q).ne']
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg ‖keConv periodicCoulombCoeff f p‖)
    hmajor (hy.1.mul_left ((16*Real.pi)^2))
  have hX : ∑ q ∈ F, x q ^ 2 ≤ 2 * ∑' q, (1+kSq q)*‖f q‖^2 := by
    rw [tsum_eq_sum (s := F) fun q hq => by simp [hf0 _ hq], Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    dsimp only [x]
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radius_bound _) (sq_nonneg _)
  refine ⟨hs, ?_⟩
  calc ∑' p, ‖keConv periodicCoulombCoeff f p‖ ^ 2 ≤
      ∑' p, (16*Real.pi)^2 * y p ^ 2 := hs.tsum_le_tsum hmajor (hy.1.mul_left _)
       _ = (16*Real.pi)^2 * ∑' p, y p ^ 2 := tsum_mul_left
       _ ≤ (16*Real.pi)^2 * (A*B * (2 * ∑' q, (1+kSq q)*‖f q‖^2)) :=
         mul_le_mul_of_nonneg_left (hy.2.trans (mul_le_mul_of_nonneg_left hX (mul_nonneg hA hB)))
           (sq_nonneg _)
       _ = _ := by ring

/-- The three-dimensional periodic Coulomb pair field of TeX 335–337 is real and even
and satisfies the H¹ → L² form estimate on coefficient polynomials. -/
theorem periodicCoulombCoeff_veeAssumption : VeeAssumption periodicCoulombCoeff := by
  apply form_of_lattice
  intro s hs hs'
  obtain ⟨C,hC,h⟩ := ForMathlib.cubic_lattice_convolution_bound hs hs'
  refine ⟨C,hC,fun p F => ?_⟩
  exact ((h p).1.sum_le_tsum F fun q _ =>
    mul_nonneg (Real.rpow_nonneg (radius_pos _).le _) (Real.rpow_nonneg (radius_pos _).le _)).trans
    (h p).2

end DFT.Continuum.Torus.TimeDependent.Density
