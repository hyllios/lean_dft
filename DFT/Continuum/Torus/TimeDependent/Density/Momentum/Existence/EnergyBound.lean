/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Energy

/-!
# The energy inequality of Lemma 3.7 for the truncated equations

The derivative `E' = D - err` of `Energy.lean` is estimated as in the proof of Lemma 3.7 of
arXiv:2611.22942: the current term `A₁₁` of Lemma 3.8 is kept exactly (`nx_rgD_split`), and
for `W = (V - ∂ₜρ) - ∇·j_Ψ` it produces the dissipation `-‖∇·j_Ψ‖²_{H²}` (`nx_A11_le`). All other
terms, including the error `err` of the momentum cutoff (`nx_err_bound`), are bounded by
`C ‖W‖_{H²} (Ē + ‖Ψ‖_{H²} Ē^{1/2})`, uniformly in `M` and in the cutoff.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N]

/-! ## Symmetry -/

omit [NeZero N] in
theorem nx_isSymm_veeAct {Vee : Fn D} (hVee : VeeAssumption Vee) {fermionic : Bool}
    {Ψ : Wf N D} (hΨ : IsSymm fermionic Ψ) : IsSymm fermionic (veeAct Vee Ψ) := by
  have hsmul : ∀ (c : ℂ) (Φ : Wf N D), veeAct Vee (c • Φ) = c • veeAct Vee Φ := by
    intro c Φ; funext p
    simp only [veeAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [← tsum_mul_left]; exact tsum_congr fun q => by ring
    · simp
  intro σ p
  have hperm : permWf σ Ψ = (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) • Ψ := by
    funext r; simp only [permWf, Pi.smul_apply, smul_eq_mul]; exact hΨ σ r
  have h := congrFun (veeAct_permWf σ hVee.even Ψ) p
  simp only [permWf] at h
  rw [← h, hperm, hsmul]
  rfl

omit [NeZero N] in
theorem nx_isSymm_proj {S : Finset (Fin N → Mom D)} (hS : NxPermInv S) {fermionic : Bool}
    {Ψ : Wf N D} (hΨ : IsSymm fermionic Ψ) : IsSymm fermionic (nxProj S Ψ) := by
  intro σ p
  by_cases hp : p ∈ S
  · have : p ∘ σ ∈ S := (hS σ p).1 hp
    simp [nxProj, hp, this, hΨ σ p]
  · have : p ∘ σ ∉ S := fun h => hp ((hS σ p).2 h)
    simp [nxProj, hp, this]

omit [NeZero N] in
theorem nx_isSymm_sub {fermionic : Bool} {Ψ Φ : Wf N D} (hΨ : IsSymm fermionic Ψ)
    (hΦ : IsSymm fermionic Φ) : IsSymm fermionic (Ψ - Φ) := fun σ p => by
  simp only [Pi.sub_apply, hΨ σ p, hΦ σ p]; ring

omit [NeZero N] in
/-- `‖(1 - P)Y‖² ≤ ‖Y‖²`. -/
theorem nx_normL2SqN_sub_proj_le (S : Finset (Fin N → Mom D)) {Y : Wf N D} (hY : MemL2N Y) :
    MemL2N (Y - nxProj S Y) ∧ normL2SqN (Y - nxProj S Y) ≤ normL2SqN Y := by
  have hle : ∀ p, ‖(Y - nxProj S Y) p‖ ^ 2 ≤ ‖Y p‖ ^ 2 := fun p => by
    by_cases hp : p ∈ S <;> simp [nxProj, hp]
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hY
  exact ⟨hs, Summable.tsum_le_tsum hle hs hY⟩

/-! ## The error of the cutoff -/

/-- `‖W(x₁)Φ‖²₂ ≤ C ‖W‖²_{H²} ‖Φ‖²_{H¹}`. -/
theorem nx_mulOne_L2_H1 (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (Φ : Wf N D), MemHs 2 W → MemHsN 1 Φ →
      MemL2N (mulOne W Φ) ∧ normL2SqN (mulOne W Φ) ≤ C * normHsSq 2 W * normHsSqN 1 Φ := by
  obtain ⟨C, hC, h⟩ := mulOne_bound_L2 (N := N) hD
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  refine ⟨C * 2 * N, by positivity, fun W Φ hW hΦ => ?_⟩
  have hle : ∀ p, totWeight 1 p * ‖Φ p‖ ^ 2 ≤ N * ((1 + kSqN p ^ 1) * ‖Φ p‖ ^ 2) := fun p => by
    rw [totWeight, Real.rpow_one, pow_one]
    have := kSq_totalMom_le p
    have := kSqN_nonneg p
    nlinarith [sq_nonneg ‖Φ p‖]
  have hs : Summable fun p => totWeight 1 p * ‖Φ p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
      (sq_nonneg _)) hle (hΦ.mul_left (N : ℝ))
  obtain ⟨hm, hb⟩ := h W Φ (memHs_mono (by norm_num) hW) hs
  refine ⟨hm, hb.trans ?_⟩
  have h1 : normHsSq 1 W ≤ 2 * normHsSq 2 W := by
    refine Summable.tsum_le_tsum (fun m => ?_) (memHs_mono (by norm_num) hW) (hW.mul_left 2)
      |>.trans_eq tsum_mul_left
    have := kSq_nonneg m
    nlinarith [sq_nonneg (kSq m - 1), sq_nonneg ‖W m‖]
  have h2 : totNormSq 1 (fun p => ‖Φ p‖) ≤ N * normHsSqN 1 Φ := by
    rw [totNormSq, normHsSqN, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hle hs (hΦ.mul_left (N : ℝ))
  have h0 : 0 ≤ normHsSq 1 W := tsum_nonneg fun m => mul_nonneg (by
    have := kSq_nonneg m; positivity) (sq_nonneg _)
  have h0' : 0 ≤ totNormSq 1 (fun p => ‖Φ p‖) :=
    tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _) (sq_nonneg _)
  calc C * normHsSq 1 W * totNormSq 1 (fun p => ‖Φ p‖)
      ≤ C * (2 * normHsSq 2 W) * (N * normHsSqN 1 Φ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 h0' (mul_nonneg hC (by linarith))
    _ = _ := by ring

/-- **The error of the momentum cutoff** is bounded like `A₂` of Lemma 3.8:
`|err| ≤ C ‖W‖_{H²} (Ē + ‖Ψ‖_{H²} Ē^{1/2})`, uniformly in `M` and `S`. -/
theorem nx_err_bound (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ (S : Finset (Fin N → Mom D)) (M : ℝ) (W : Fn D) (Ψ : Wf N D) (fermionic : Bool),
      NxPermInv S → IsReal W → MemHs 2 W → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |nxErr Vee S M W Ψ| ≤ C * √(normHsSq 2 W) *
        (rgEbar M Ψ + √(normHsSqN 2 Ψ) * √(rgEbar M Ψ)) := by
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cm, hCm, hm⟩ := nx_mulOne_L2_H1 (N := N) hD
  obtain ⟨Cc, hCc, hc⟩ := rg_comm_bound (N := N) hD
  refine ⟨2 * N * (2 * √Cv * √Cm + √Cv * √Cc), by positivity,
    fun S M W Ψ fermionic hS hWr hW hΨ hsym => ?_⟩
  set b := rgB (D := D) M
  set bΨ := rgMul b Ψ
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  have hbsym : IsSymm fermionic bΨ := rg_isSymm_rgMul b hsym
  set E := rgEbar M Ψ
  have hE1 : normHsSqN 1 Ψ ≤ E := le_add_of_nonneg_right (ne_normHsSqN_nonneg 1 _)
  have hE2 : normHsSqN 1 bΨ ≤ E := le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 Ψ)
  set nW := normHsSq 2 W
  have hnW : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  -- the two vectors `(1 - P) V_ee Ψ`, `(1 - P) V_ee bΨ`
  obtain ⟨hv1, hv1b⟩ := hv Ψ (ne_memHsN_one hΨ).1
  obtain ⟨hv2, hv2b⟩ := hv bΨ (ne_memHsN_one hbΨ).1
  obtain ⟨hY1, hY1b⟩ := nx_normL2SqN_sub_proj_le S hv1
  obtain ⟨hY2, hY2b⟩ := nx_normL2SqN_sub_proj_le S hv2
  have hY1s : IsSymm fermionic (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ)) :=
    nx_isSymm_sub (nx_isSymm_veeAct hVee hsym) (nx_isSymm_proj hS (nx_isSymm_veeAct hVee hsym))
  have hY2s : IsSymm fermionic (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) :=
    nx_isSymm_sub (nx_isSymm_veeAct hVee hbsym)
      (nx_isSymm_proj hS (nx_isSymm_veeAct hVee hbsym))
  obtain ⟨hm1, hm1b⟩ := hm W Ψ hW (ne_memHsN_one hΨ).1
  obtain ⟨hm2, hm2b⟩ := hm W bΨ hW (ne_memHsN_one hbΨ).1
  obtain ⟨hcm, hcb⟩ := hc M W Ψ hW hΨ
  -- reduction to the first particle
  have r1 : innerN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ)) (potAct W Ψ)
      = N * innerN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ)) (mulOne W Ψ) := by
    have := rg_inner_potAct_symm hY1s hsym (fun _ => 1) W
      (by rw [rgMul_one]; exact ne_summable_inner hY1 hm1)
    rwa [rgMul_one, rgMul_one] at this
  have r2 : innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (rgMul b (potAct W Ψ))
      = N * (innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (mulOne W bΨ)
        + innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (rgComm M W Ψ)) := by
    have hbm : MemL2N (rgMul b (mulOne W Ψ)) := rg_memL2N_rgMul_b M hm1
    have e : rgMul b (mulOne W Ψ) = mulOne W bΨ + rgComm M W Ψ := by
      simp only [rgComm, bΨ, b]; abel
    rw [rg_inner_potAct_symm hY2s hsym b W (ne_summable_inner hY2 hbm), e,
      ne_inner_add_right (ne_summable_inner hY2 hm2) (ne_summable_inner hY2 hcm)]
  -- the norms
  have n1 : √(normL2SqN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ))) ≤ √Cv * √E := by
    rw [← Real.sqrt_mul hCv]
    exact Real.sqrt_le_sqrt (hY1b.trans (hv1b.trans (mul_le_mul_of_nonneg_left hE1 hCv)))
  have n2 : √(normL2SqN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ))) ≤ √Cv * √E := by
    rw [← Real.sqrt_mul hCv]
    exact Real.sqrt_le_sqrt (hY2b.trans (hv2b.trans (mul_le_mul_of_nonneg_left hE2 hCv)))
  have n3 : √(normL2SqN (mulOne W Ψ)) ≤ √Cm * √nW * √E := by
    rw [← Real.sqrt_mul hCm, ← Real.sqrt_mul (mul_nonneg hCm hnW)]
    exact Real.sqrt_le_sqrt (hm1b.trans (mul_le_mul_of_nonneg_left hE1 (mul_nonneg hCm hnW)))
  have n4 : √(normL2SqN (mulOne W bΨ)) ≤ √Cm * √nW * √E := by
    rw [← Real.sqrt_mul hCm, ← Real.sqrt_mul (mul_nonneg hCm hnW)]
    exact Real.sqrt_le_sqrt (hm2b.trans (mul_le_mul_of_nonneg_left hE2 (mul_nonneg hCm hnW)))
  have n5 : √(normL2SqN (rgComm M W Ψ)) ≤ √Cc * √nW * √(normHsSqN 2 Ψ) := by
    rw [← Real.sqrt_mul hCc, ← Real.sqrt_mul (mul_nonneg hCc hnW)]
    exact Real.sqrt_le_sqrt hcb
  have hsE := Real.sqrt_nonneg E
  have hsW := Real.sqrt_nonneg nW
  have hsH := Real.sqrt_nonneg (normHsSqN 2 Ψ)
  have hsv := Real.sqrt_nonneg Cv
  have hsm := Real.sqrt_nonneg Cm
  have hsc := Real.sqrt_nonneg Cc
  have i1 : ‖innerN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ)) (mulOne W Ψ)‖
      ≤ √Cv * √E * (√Cm * √nW * √E) :=
    (ne_norm_inner_le hY1 hm1).trans (mul_le_mul n1 n3 (Real.sqrt_nonneg _) (by positivity))
  have i2 : ‖innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (mulOne W bΨ)‖
      ≤ √Cv * √E * (√Cm * √nW * √E) :=
    (ne_norm_inner_le hY2 hm2).trans (mul_le_mul n2 n4 (Real.sqrt_nonneg _) (by positivity))
  have i3 : ‖innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (rgComm M W Ψ)‖
      ≤ √Cv * √E * (√Cc * √nW * √(normHsSqN 2 Ψ)) :=
    (ne_norm_inner_le hY2 hcm).trans (mul_le_mul n2 n5 (Real.sqrt_nonneg _) (by positivity))
  have hEE : √E * √E = E := Real.mul_self_sqrt (rg_rgEbar_nonneg M Ψ)
  rw [nxErr, r1, r2]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have a1 := (Complex.abs_im_le_norm ((N : ℂ) * innerN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ))
    (mulOne W Ψ)))
  have a2 := (Complex.abs_im_le_norm ((N : ℂ) * (innerN (veeAct Vee bΨ
    - nxProj S (veeAct Vee bΨ)) (mulOne W bΨ) + innerN (veeAct Vee bΨ
    - nxProj S (veeAct Vee bΨ)) (rgComm M W Ψ))))
  rw [norm_mul, Complex.norm_natCast] at a1 a2
  have a2' := norm_add_le (innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (mulOne W bΨ))
    (innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (rgComm M W Ψ))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  have k1 : (N : ℝ) * ‖innerN (veeAct Vee Ψ - nxProj S (veeAct Vee Ψ)) (mulOne W Ψ)‖
      ≤ N * (√Cv * √E * (√Cm * √nW * √E)) := mul_le_mul_of_nonneg_left i1 hN0
  have k2 : (N : ℝ) * ‖innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (mulOne W bΨ)
      + innerN (veeAct Vee bΨ - nxProj S (veeAct Vee bΨ)) (rgComm M W Ψ)‖
      ≤ N * (√Cv * √E * (√Cm * √nW * √E) + √Cv * √E * (√Cc * √nW * √(normHsSqN 2 Ψ))) :=
    mul_le_mul_of_nonneg_left (a2'.trans (add_le_add i2 i3)) hN0
  have goal : 2 * (N * (√Cv * √E * (√Cm * √nW * √E)))
      + 2 * (N * (√Cv * √E * (√Cm * √nW * √E) + √Cv * √E * (√Cc * √nW * √(normHsSqN 2 Ψ))))
      = 2 * N * (2 * √Cv * √Cm + √Cv * √Cc) * √nW * E
        - 2 * N * √Cv * √Cc * √nW * E + 2 * N * √Cv * √Cc * √nW * (√(normHsSqN 2 Ψ) * √E) := by
    linear_combination (4 * N * √Cv * √Cm * √nW) * hEE
  have hfin : 2 * N * (2 * √Cv * √Cm + √Cv * √Cc) * √nW * E
        - 2 * N * √Cv * √Cc * √nW * E + 2 * N * √Cv * √Cc * √nW * (√(normHsSqN 2 Ψ) * √E)
      ≤ 2 * N * (2 * √Cv * √Cm + √Cv * √Cc) * √nW * (E + √(normHsSqN 2 Ψ) * √E) := by
    have : 0 ≤ 2 * N * √Cv * √Cm * √nW * (√(normHsSqN 2 Ψ) * √E) := by positivity
    have : 0 ≤ 2 * N * √Cv * √Cc * √nW * E := by
      have := rg_rgEbar_nonneg M Ψ; positivity
    nlinarith
  linarith

/-! ## The exact current term of Lemma 3.8 -/

/-- The current term `A₁₁ = ∑_q (1 + b(q)²) Ŵ(q) i ∇·j(-q) / N`. -/
noncomputable def nxA11 (n : ℕ) (M : ℝ) (W dv : Fn D) : ℂ :=
  ∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * dv (-q) / n)

/-- **Lemma 3.8 with the current term kept**: `D = N Im A₁₁ + R` with
`|R| ≤ C ‖W‖_{H²} (‖Ψ‖_{H²} Ē^{1/2} + Ē)`, uniformly in `M ≥ 0`. -/
theorem nx_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M W Ψ - N * (nxA11 N M W (divCurrent Ψ)).im|
        ≤ C * √(normHsSq 2 W) * (√(normHsSqN 2 Ψ) * √(rgEbar M Ψ) + rgEbar M Ψ) := by
  obtain ⟨C₁, hC₁, hA⟩ := rg_A12_bound (N := N) hD hK
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cc, hCc, hc⟩ := rg_comm_bound (N := N) hD
  refine ⟨N * (C₁ + 2 * (√Cv * √Cc)), by positivity,
    fun M W Ψ fermionic hM hWr hW hΨ hsym => ?_⟩
  rw [rg_D_eq hD hVee K M hWr hW hΨ hsym]
  obtain ⟨hT, hT'⟩ := rg_T_summable hD hK M hW hΨ
  obtain ⟨s12, b12⟩ := hA M W Ψ hM hW (ne_memHsN_one hΨ).1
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
  have hsum11 : ∑' x, G₁₁ x = nxA11 N M W (divCurrent Ψ) := by
    rw [← e.tsum_eq]
    exact s11'.tsum_prod.trans (tsum_congr fun q => hrow q)
  rw [tsum_congr hsplit, s11.tsum_add s12, hsum11]
  set bΨ := rgMul (rgB M) Ψ
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  obtain ⟨hvm, hvle⟩ := hv bΨ (ne_memHsN_one hbΨ).1
  obtain ⟨hcm, hcle⟩ := hc M W Ψ hW hΨ
  set E := rgEbar M Ψ
  set nW := normHsSq 2 W
  have hnW0 : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  have hb1 : normHsSqN 1 bΨ ≤ E := le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 Ψ)
  have hA2 : |(innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ (√Cv * √Cc) * (√nW * (√(normHsSqN 2 Ψ) * √E)) := by
    refine (Complex.abs_im_le_norm _).trans ((ne_norm_inner_le hvm hcm).trans ?_)
    have e1 : √(normL2SqN (veeAct Vee bΨ)) ≤ √Cv * √E := by
      rw [← Real.sqrt_mul hCv]
      exact Real.sqrt_le_sqrt (hvle.trans (mul_le_mul_of_nonneg_left hb1 hCv))
    have e2 : √(normL2SqN (rgComm M W Ψ)) ≤ √Cc * (√nW * √(normHsSqN 2 Ψ)) := by
      rw [← Real.sqrt_mul hnW0, ← Real.sqrt_mul hCc, ← mul_assoc]
      exact Real.sqrt_le_sqrt hcle
    calc _ ≤ (√Cv * √E) * (√Cc * (√nW * √(normHsSqN 2 Ψ))) :=
          mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have h12 : |(∑' x, G₁₂ x).im| ≤ C₁ * √nW * E :=
    (Complex.abs_im_le_norm _).trans b12
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) * ((nxA11 N M W (divCurrent Ψ) + ∑' x, G₁₂ x).im
      + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im) - N * (nxA11 N M W (divCurrent Ψ)).im
      = N * ((∑' x, G₁₂ x).im + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im) := by
    rw [Complex.add_im]; ring
  rw [key, abs_mul, abs_of_nonneg hN0]
  have hE0 : 0 ≤ E := rg_rgEbar_nonneg M Ψ
  have hsum := (abs_add_le _ _).trans (add_le_add h12 (by rw [abs_mul, abs_two]; linarith [hA2] :
    |2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ 2 * ((√Cv * √Cc) * (√nW * (√(normHsSqN 2 Ψ) * √E)))))
  calc (N : ℝ) * |(∑' x, G₁₂ x).im + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ N * (C₁ * √nW * E + 2 * ((√Cv * √Cc) * (√nW * (√(normHsSqN 2 Ψ) * √E)))) :=
        mul_le_mul_of_nonneg_left hsum hN0
    _ ≤ N * (C₁ + 2 * (√Cv * √Cc)) * √nW * (√(normHsSqN 2 Ψ) * √E + E) := by
        have : 0 ≤ (N : ℝ) * C₁ * √nW * (√(normHsSqN 2 Ψ) * √E) := by positivity
        have : 0 ≤ (N : ℝ) * (2 * (√Cv * √Cc)) * √nW * E := by positivity
        nlinarith

/-- **The dissipation** (proof of Lemma 3.7): for `W = V' - ∇·j` with `∇·j` real and
`b(q) = |q|²` on its support, `N Im A₁₁ ≤ -‖∇·j‖²_{H²} + ‖V'‖_{H²} ‖∇·j‖_{H²}`. -/
theorem nx_A11_le (M : ℝ) {V' dv : Fn D} (hV' : MemHs 2 V') (hdv : MemHs 2 dv)
    (hdvr : IsReal dv) (hsupp : ∀ q, dv q ≠ 0 → rgB M q = kSq q) :
    (N : ℝ) * (nxA11 N M (V' - dv) dv).im
      ≤ -normHsSq 2 dv + √(normHsSq 2 V') * √(normHsSq 2 dv) := by
  obtain ⟨s1, b1⟩ := rg_current_bound (N := N) M hV' hdv
  obtain ⟨s2, -⟩ := rg_current_bound (N := N) M hdv hdv
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have e : nxA11 N M (V' - dv) dv = nxA11 N M V' dv - nxA11 N M dv dv := by
    rw [nxA11, nxA11, nxA11, ← s1.of_norm.tsum_sub s2.of_norm]
    exact tsum_congr fun q => by simp only [Pi.sub_apply]; ring
  have hdd : (N : ℝ) * (nxA11 N M dv dv).im = normHsSq 2 dv := by
    rw [nxA11, Complex.im_tsum s2.of_norm, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [hdvr q]
    by_cases hq : dv q = 0
    · simp [hq]
    · rw [hsupp q hq]
      have hc : dv q * (starRingEnd ℂ) (dv q) = ((‖dv q‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (((1 + kSq q ^ 2) : ℝ) : ℂ) * dv q * (I * (starRingEnd ℂ) (dv q) / N)
          = I * ((((1 + kSq q ^ 2) * ‖dv q‖ ^ 2 / N : ℝ)) : ℂ) := by
        have hc' : ((‖dv q‖ : ℝ) : ℂ) ^ 2 = dv q * (starRingEnd ℂ) (dv q) := by
          rw [hc]; push_cast; ring
        push_cast
        rw [hc']
        ring
      rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp
      ring
  rw [e, Complex.sub_im, mul_sub, hdd]
  have h1 : (N : ℝ) * (nxA11 N M V' dv).im ≤ √(normHsSq 2 V') * √(normHsSq 2 dv) := by
    have := (Complex.im_le_norm _).trans b1
    rw [nxA11]
    calc (N : ℝ) * _ ≤ N * ((1 / N) * (√(normHsSq 2 V') * √(normHsSq 2 dv))) :=
          mul_le_mul_of_nonneg_left (by simpa using this) hN0.le
      _ = _ := by field_simp
  linarith

end DFT.Continuum.Torus.TimeDependent.Density
