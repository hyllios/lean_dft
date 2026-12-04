/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.EnergyBound

/-!
# Energy propagation with the cutoff error of Lemma 3.8

## Main results

`paper_lemma_3_8` bounds regularized energy propagation for an H² state. Its proof
separates the commutator and current terms in the derivative of the energy.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## Lemma 3.8 with the paper's error term -/

section Energy

variable [NeZero N]

/-- The commutator bound with the paper's weight (Lemma 3.8, l.957–967):
`‖[b_M(𝒫), W(x₁)] Ψ‖²₂ ≤ C ‖W‖²_{H²} ‖⟨𝒫⟩²Ψ‖²₂`, uniformly in `M`; the proof of `rg_comm_bound`
with the `H²` norm of `Ψ` replaced by the total-momentum weight it passes through. -/
theorem paper_aux_comm_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), MemHs 2 W → MemL2N Ψ →
      Summable (fun p => totWeight 2 p * ‖Ψ p‖ ^ 2) →
      MemL2N (rgComm M W Ψ) ∧
        normL2SqN (rgComm M W Ψ) ≤ C * normHsSq 2 W * ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C₁, hC₁, h1⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 0) (s₂ := 2)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := mulAbs_bound (N := N) (D := D) (s := 0) (s₁ := 2) (s₂ := 0)
    (by norm_num) (by norm_num) (by linarith)
  set c : ℝ := 1 with hc
  refine ⟨C₁ * 4 * (2 * c) + C₂ * 2 * (2 * c), by positivity,
    fun M W Ψ hW hΨ2 hT => ?_⟩
  have hW2 := hW.summable_sq
  have hTle : ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 ≤ c * ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
    rw [hc, one_mul]
  have hbΨ : MemL2N (rgMul (rgB M) Ψ) := by
    have h := rg_rgMul_weighted (g := rgB M) (G := M ^ 2)
      (fun P => by rw [abs_of_nonneg (rgB_nonneg M P)]; exact rgB_le_sq M P)
      (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (Φ := Ψ)
      (Summable.congr hΨ2 fun p => (one_mul _).symm)
    exact Summable.congr h.1 fun p => one_mul _
  -- the two majorants
  set a₁ : Mom D → ℝ := fun q => 2 * kSq q * ‖W q‖ with ha₁
  set b₂ : (Fin N → Mom D) → ℝ := fun p => kSq (totalMom p) * ‖Ψ p‖ with hb₂
  have ha₁0 : ∀ q, 0 ≤ a₁ q := fun q => by have := kSq_nonneg q; positivity
  have hb₂0 : ∀ p, 0 ≤ b₂ p := fun p => by have := kSq_nonneg (totalMom p); positivity
  have hA₁ : Summable fun q => (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    have := kSq_nonneg q
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hA₁le : ∑' q, (1 + kSq q) ^ (0 : ℝ) * a₁ q ^ 2 ≤ 4 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₁ (hW.mul_left 4)
    simp only [Real.rpow_zero, one_mul, ha₁, mul_pow]
    nlinarith [sq_nonneg ‖W q‖, sq_nonneg (kSq q)]
  have hB₁ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2 :=
    (hT.mul_left 2).congr fun p => by simp only [pow_zero]; ring
  have hB₁le : ∑' p, (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2
      ≤ 2 * c * (∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) := by
    rw [show (fun p => (1 + kSqN p ^ 0) * totWeight 2 p * ‖Ψ p‖ ^ 2)
      = fun p => 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) from funext fun p => by simp only [pow_zero]; ring,
      tsum_mul_left]
    linarith
  have hA₂ : Summable fun q => (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun q => mul_nonneg (Real.rpow_nonneg (bracket_pos q).le _)
      (sq_nonneg _)) (fun q => ?_) (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hA₂le : ∑' q, (1 + kSq q) ^ (2 : ℝ) * ‖W q‖ ^ 2 ≤ 2 * normHsSq 2 W := by
    rw [normHsSq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun q => ?_) hA₂ (hW.mul_left 2)
    rw [Real.rpow_two]
    have := rg_sq_bracket_le q
    nlinarith [sq_nonneg ‖W q‖]
  have hb₂le : ∀ p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2
      ≤ 2 * (totWeight 2 p * ‖Ψ p‖ ^ 2) := fun p => by
    simp only [pow_zero, ne_totWeight_zero, rg_totWeight_two_eq, hb₂, mul_pow]
    have := kSq_nonneg (totalMom p)
    nlinarith [sq_nonneg ‖Ψ p‖]
  have hB₂ : Summable fun p => (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2 :=
    Summable.of_nonneg_of_le (fun p => by rw [ne_totWeight_zero]; positivity) hb₂le
      (hT.mul_left 2)
  have hB₂le : ∑' p, (1 + kSqN p ^ 0) * totWeight 0 p * b₂ p ^ 2
      ≤ 2 * c * (∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) := by
    refine (Summable.tsum_le_tsum hb₂le hB₂ (hT.mul_left 2)).trans ?_
    rw [tsum_mul_left]; linarith
  obtain ⟨-, s1, le1⟩ := h1 a₁ (fun p => ‖Ψ p‖) ha₁0 (fun _ => norm_nonneg _) hA₁ hB₁
  obtain ⟨-, s2, le2⟩ := h2 (fun q => ‖W q‖) b₂ (fun _ => norm_nonneg _) hb₂0 hA₂ hB₂
  -- pointwise bound
  have hpt : ∀ p, ‖rgComm M W Ψ p‖
      ≤ mulAbs a₁ (fun p => ‖Ψ p‖) p + mulAbs (fun q => ‖W q‖) b₂ p := by
    intro p
    rw [rgComm_eq hW2 hΨ2 hbΨ p]
    have sm1 : Summable fun q => a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖ :=
      ne_slice_summable ha₁0 (fun _ => norm_nonneg _)
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun q => by
          simp [Real.rpow_zero]) hA₁) hΨ2 0 p
    have sm2 : Summable fun q => ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) :=
      ne_slice_summable (fun _ => norm_nonneg _) hb₂0 hW2
        (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => by
          have := hb₂le p; simp only [pow_zero, ne_totWeight_zero] at this
          linarith [sq_nonneg (b₂ p)])
          (hT.mul_left 2)) 0 p
    have hle : ∀ q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
        * Ψ (Function.update p 0 (p 0 - q)))‖
        ≤ a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q)) := by
      intro q
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ha₁, hb₂, rg_totalMom_update]
      have hc := rg_b_comm M (totalMom p) q
      have h0 := norm_nonneg (W q)
      have h0' := norm_nonneg (Ψ (Function.update p 0 (p 0 - q)))
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg h0 h0')
      nlinarith [this]
    calc _ ≤ ∑' q, ‖W q * (((rgB M (totalMom p) - rgB M (totalMom p - q) : ℝ) : ℂ)
          * Ψ (Function.update p 0 (p 0 - q)))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2))
      _ ≤ ∑' q, (a₁ q * ‖Ψ (Function.update p 0 (p 0 - q))‖
          + ‖W q‖ * b₂ (Function.update p 0 (p 0 - q))) :=
          Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
            (sm1.add sm2)) (sm1.add sm2)
      _ = _ := by rw [sm1.tsum_add sm2]; rfl
  have hsq : ∀ p, ‖rgComm M W Ψ p‖ ^ 2 ≤ (1 + kSqN p ^ 0) * mulAbs a₁ (fun p => ‖Ψ p‖) p ^ 2
      + (1 + kSqN p ^ 0) * mulAbs (fun q => ‖W q‖) b₂ p ^ 2 := by
    intro p
    have h := pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
    have h' := sq_nonneg (mulAbs a₁ (fun p => ‖Ψ p‖) p - mulAbs (fun q => ‖W q‖) b₂ p)
    simp only [pow_zero]
    nlinarith [h, h']
  have hs := s1.add s2
  have hmem := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq hs
  refine ⟨hmem, (Summable.tsum_le_tsum hsq hmem hs).trans ?_⟩
  rw [s1.tsum_add s2]
  have hnW : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg
    (by have := kSq_nonneg m; positivity) (sq_nonneg ‖W m‖)
  have hnΨ : 0 ≤ ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have k1 := le1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₁le hC₁) hB₁le
    (tsum_nonneg fun p => mul_nonneg (mul_nonneg (by norm_num) (ne_totWeight_nonneg 2 p))
      (sq_nonneg _)) (by positivity))
  have k2 := le2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA₂le hC₂) hB₂le
    (tsum_nonneg fun p => by rw [ne_totWeight_zero]; positivity) (by positivity))
  refine (add_le_add k1 k2).trans (le_of_eq ?_)
  ring

/-- The tagged-orbital remainder and absolute convergence of its current pairing, before exchange reduction. -/
theorem paper_aux_tagged_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ →
      Summable (fun q => (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (Complex.I * divCurrent Ψ (-q) / N)) ∧
      |rgTaggedD Vee K M W Ψ - N * (nxA11 N M W (divCurrent Ψ)).im|
        ≤ C * √(normHsSq 2 W) * (√(∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) * √(rgEbar M Ψ)
          + rgEbar M Ψ) := by
  obtain ⟨C₁, hC₁, hA⟩ := rg_A12_bound (N := N) hD hK
  obtain ⟨Cv, hCv, hv⟩ := ne_veeAct_bound (N := N) hVee
  obtain ⟨Cc, hCc, hc⟩ := paper_aux_comm_bound (N := N) hD
  refine ⟨N * (C₁ + 2 * (√Cv * √Cc)), by positivity,
    fun M W Ψ hM hWr hW hΨ => ?_⟩
  rw [rg_tagged_D_eq hD hVee K M hWr hW hΨ]
  set X := ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 with hXdef
  obtain ⟨hT, hT'⟩ := rg_T_summable hD hK M hW hΨ
  obtain ⟨s12, b12⟩ := hA M W Ψ hM hW (ne_memHsN_one hΨ).1
  simp_rw [rg_two_im_eq hWr hT hT']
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
      = (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (Complex.I * divCurrent Ψ (-q) / N) := by
    intro q
    simp only [G₁₁]
    rw [tsum_mul_left, (rg_divCurrent_eq hΨ q).2]
  let e := Equiv.prodComm (Mom D) (Fin N → Mom D)
  have s11' : Summable (G₁₁ ∘ e) := e.summable_iff.mpr s11
  refine ⟨s11'.prod.congr hrow, ?_⟩
  have hsum11 : ∑' x, G₁₁ x = nxA11 N M W (divCurrent Ψ) := by
    rw [← e.tsum_eq]
    exact s11'.tsum_prod.trans (tsum_congr fun q => hrow q)
  rw [tsum_congr hsplit, s11.tsum_add s12, hsum11]
  set bΨ := rgMul (rgB M) Ψ
  have hbΨ : MemHsN 2 bΨ := rg_memHsN_rgMul_b 2 M hΨ
  obtain ⟨hvm, hvle⟩ := hv bΨ (ne_memHsN_one hbΨ).1
  obtain ⟨hcm, hcle⟩ := hc M W Ψ hW hΨ.memL2N (ne_totWeight_two_summable hΨ).1
  set E := rgEbar M Ψ
  set nW := normHsSq 2 W
  have hnW0 : 0 ≤ nW := tsum_nonneg fun m => mul_nonneg (by have := kSq_nonneg m; positivity)
    (sq_nonneg _)
  have hb1 : normHsSqN 1 bΨ ≤ E := le_add_of_nonneg_left (ne_normHsSqN_nonneg 1 Ψ)
  have hA2 : |(innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ (√Cv * √Cc) * (√nW * (√(X) * √E)) := by
    refine (Complex.abs_im_le_norm _).trans ((ne_norm_inner_le hvm hcm).trans ?_)
    have e1 : √(normL2SqN (veeAct Vee bΨ)) ≤ √Cv * √E := by
      rw [← Real.sqrt_mul hCv]
      exact Real.sqrt_le_sqrt (hvle.trans (mul_le_mul_of_nonneg_left hb1 hCv))
    have e2 : √(normL2SqN (rgComm M W Ψ)) ≤ √Cc * (√nW * √(X)) := by
      rw [← Real.sqrt_mul hnW0, ← Real.sqrt_mul hCc, ← mul_assoc]
      exact Real.sqrt_le_sqrt hcle
    calc _ ≤ (√Cv * √E) * (√Cc * (√nW * √(X))) :=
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
      ≤ 2 * ((√Cv * √Cc) * (√nW * (√(X) * √E)))))
  calc (N : ℝ) * |(∑' x, G₁₂ x).im + 2 * (innerN (veeAct Vee bΨ) (rgComm M W Ψ)).im|
      ≤ N * (C₁ * √nW * E + 2 * ((√Cv * √Cc) * (√nW * (√(X) * √E)))) :=
        mul_le_mul_of_nonneg_left hsum hN0
    _ ≤ N * (C₁ + 2 * (√Cv * √Cc)) * √nW * (√(X) * √E + E) := by
        have : 0 ≤ (N : ℝ) * C₁ * √nW * (√(X) * √E) := by positivity
        have : 0 ≤ (N : ℝ) * (2 * (√Cv * √Cc)) * √nW * E := by positivity
        nlinarith

/-- `nx_rgD_split` with the commutator bound `paper_aux_comm_bound`:
`|D - N Im A₁₁| ≤ C ‖W‖_{H²} (‖⟨𝒫⟩²Ψ‖₂ Ē^{1/2} + Ē)`, uniformly in `M ≥ 0` (same proof). -/
theorem paper_aux_rgD_split (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ (M : ℝ) (W : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 ≤ M → IsReal W →
      MemHs 2 W → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M W Ψ - N * (nxA11 N M W (divCurrent Ψ)).im|
        ≤ C * √(normHsSq 2 W) * (√(∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2) * √(rgEbar M Ψ)
          + rgEbar M Ψ) := by
  obtain ⟨C,hC,h⟩ := paper_aux_tagged_rgD_split (N := N) hD hVee hK
  refine ⟨C,hC,fun M W Ψ fermi hM hr hw hx hs => ?_⟩
  rw [rg_D_eq hD hVee K M hr hw hx hs, ← rg_tagged_D_eq hD hVee K M hr hw hx]
  exact (h M W Ψ hM hr hw hx).2

/-- The current term of `nx_rgD_split` is the pairing `∫ V (1 + |∇|⁴_M) ∇·j` of Lemma 3.8, for
real `V` (machine-checked first in `tddft_vrep/reviews/21d_statements/check_current_term.lean`). -/
theorem paper_aux_current_eq (M : ℝ) {V : Fn D} (dv : Fn D) (hV : IsReal V) :
    (N : ℝ) * (nxA11 N M V dv).im
      = (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q).re := by
  have hb : ∀ q : Mom D, rgB M (-q) = rgB M q := fun q => by simp [rgB, kSq_neg]
  unfold nxA11
  have h1 : (∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * (Complex.I * dv (-q) / N))
      = (Complex.I / N) * ∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * dv (-q) := by
    rw [← tsum_mul_left]
    congr 1; funext q; ring
  have h2 : (∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * V q * dv (-q))
      = ∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q := by
    rw [← (Equiv.neg (Mom D)).tsum_eq]
    congr 1; funext q
    simp only [Equiv.neg_apply, neg_neg, hb, hV q]
    ring
  rw [h1, h2]
  set z := ∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * dv q
  have h3 : Complex.I / (N : ℂ) * z = ((1 / (N : ℝ) : ℝ) : ℂ) * (Complex.I * z) := by
    push_cast; field_simp
  rw [h3, Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp
  ring

/-- `⟨(H₀ + K)Φ, Y⟩ = ⟨H₀Φ, Y⟩ + K ⟨Φ, Y⟩` for `Φ ∈ H²`, `Y ∈ L²`. -/
theorem paper_aux_inner_hamK {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) {Φ Y : Wf N D}
    (hΦ : MemHsN 2 Φ) (hY : MemL2N Y) :
    innerN (hamK Vee K Φ) Y = innerN (hamK Vee 0 Φ) Y + K * innerN Φ Y := by
  obtain ⟨_, -, hH⟩ := rg_hamK_bound (N := N) hVee 0
  have h0 : hamK Vee K Φ = hamK Vee 0 Φ + (K : ℂ) • Φ := by simp [hamK]
  have hs2 : Summable fun p => conj (((K : ℂ) • Φ) p) * Y p :=
    ((ne_summable_inner hΦ.memL2N hY).mul_left (K : ℂ)).congr fun p => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring
  rw [h0, ne_inner_add_left (ne_summable_inner (hH Φ hΦ).1 hY) hs2, ne_inner_smul_left,
    Complex.conj_ofReal]

/-- `rgD` is affine in the shift `K`. -/
theorem paper_aux_rgD_affine (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K M : ℝ)
    {W : Fn D} (hW : MemHs 2 W) {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) :
    rgD Vee K M W Ψ = rgD Vee 0 M W Ψ + K * (rgD Vee 1 M W Ψ - rgD Vee 0 M W Ψ) := by
  have hY := rg_potAct_memL2N hD hW hΨ
  have hbY := rg_memL2N_rgMul_b M hY
  have hb := rg_memHsN_rgMul_b 2 M hΨ
  simp only [rgD, paper_aux_inner_hamK hVee K hΨ hY, paper_aux_inner_hamK hVee K hb hbY,
    paper_aux_inner_hamK hVee 1 hΨ hY, paper_aux_inner_hamK hVee 1 hb hbY, Complex.add_im,
    Complex.im_ofReal_mul, Complex.ofReal_one, one_mul]
  ring

omit [NeZero N] in
/-- `Ē ≤ ‖⟨|𝒫|_M⟩² Ψ‖²_{H¹}`. -/
theorem paper_aux_rgEbar_le (M : ℝ) {Ψ : Wf N D} (hΨ : MemHsN 1 Ψ) :
    rgEbar M Ψ ≤ normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ) := by
  have hb := rg_memHsN_rgMul_b 1 M hΨ
  have hbig := (rg_rgMul_weighted (g := fun P => 1 + rgB M P) (G := 1 + M ^ 2)
    (fun P => by
      rw [abs_of_nonneg (by have := rgB_nonneg M P; linarith)]
      linarith [rgB_le_sq M P])
    (fun p => by have := kSqN_nonneg p; positivity) hΨ).1
  unfold rgEbar normHsSqN
  rw [← Summable.tsum_add hΨ hb]
  refine Summable.tsum_le_tsum (fun p => ?_) (hΨ.add hb) hbig
  have hb0 := rgB_nonneg M (totalMom p)
  have hw : 0 ≤ 1 + kSqN p ^ 1 := by have := kSqN_nonneg p; positivity
  simp only [rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hb0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + rgB M (totalMom p)), mul_pow]
  nlinarith [mul_nonneg hw (mul_nonneg hb0 (sq_nonneg ‖Ψ p‖)), sq_nonneg ‖Ψ p‖]

omit [NeZero N] in
/-- `‖⟨𝒫⟩² Ψ‖²₂ = ∑ ⟨P⟩⁴ |Ψ̂|²`. -/
theorem paper_aux_bracketP_eq (Ψ : Wf N D) :
    normL2SqN (rgMul (fun P => 1 + kSq P) Ψ) = ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2 := by
  unfold normL2SqN
  refine tsum_congr fun p => ?_
  rw [rg_totWeight_two_eq, rgMul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bracket_pos _).le, mul_pow]

/-- **Lemma 3.8 (paper l.851–866), literal form for `Ψ ∈ H²`.** Let `V_ee` satisfy Assumption 2.1
and write `|p|_M = min(|p|, M)` for `M > 0`. Then, for any real-valued `V ∈ H²` and any symmetric
or antisymmetric `Ψ ∈ H²`, uniformly in `M`,
`|2 Im⟨Ψ, H₀ 𝒱Ψ⟩ + 2 Im⟨|𝒫|²_M Ψ, H₀ |𝒫|²_M 𝒱Ψ⟩ - ∫ V (1 + |∇|⁴_M) ∇·j_Ψ|
  ≤ C ‖V‖_{H²} (‖⟨|𝒫|_M⟩² Ψ‖²_{H¹} + ‖⟨𝒫⟩² Ψ‖²₂)`.

Encoding: the first two terms are `rgD Vee K M V Ψ`
`= 2 Im⟨(H₀ + K)Ψ, 𝒱Ψ⟩ + 2 Im⟨(H₀ + K) bΨ, b 𝒱Ψ⟩`, `b = |𝒫|²_M` (`rgB M`, a function of the total
momentum), with `H₀` moved to the left by symmetry (equal for `Ψ ∈ H²`, where both sides are
defined). `H₀ + K` (`hamK`) is the paper's `H₀` for the constant shift `K` that Assumption 2.1
allows ("shift `V_ee` by a constant" so that `H₀ ≥ 1`); the Lean `VeeAssumption` does not shift, so
the statement holds for every `K : ℝ` (with `C` depending on `K`), which covers the paper's shift.
The current term `∫_Λ V (1 + |∇|⁴_M) ∇·j_Ψ` is, by Parseval on `Λ = [0,1)^D`,
`∑_q conj(V̂(q)) (1 + |q|⁴_M) (∇·j_Ψ)^(q)` with `|q|⁴_M = (rgB M q)²` and `(∇·j_Ψ)^ = divCurrent Ψ`
(D29(iii)); the integral is real (`V` and `∇·j_Ψ` are real), and the sum is typed as a real number
by its real part. Error term: `⟨|𝒫|_M⟩² = 1 + |𝒫|²_M` and `⟨𝒫⟩² = 1 + |𝒫|²` are multipliers in
the total momentum (`rgMul`); the norms are the squared coefficient norms.

Differences from the paper: `Ψ ∈ H²` is assumed (the paper allows any `Ψ ∈ L²_a`, with a possibly
infinite right side): `rgD` is built from `(H₀ + K)Ψ`, a junk value for `Ψ ∉ H²`, and removing
the hypothesis is estimates item 3b (+400–550 lines, out of scope). Both statistics are allowed
(`IsSymm fermionic Ψ`; the paper's `L²_a` is a simplification, D33/Q4). (statement pending
approval) -/
theorem paper_lemma_3_8 (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) (K : ℝ) :
    ∃ C ≥ 0, ∀ (M : ℝ) (V : Fn D) (Ψ : Wf N D) (fermionic : Bool), 0 < M → IsReal V →
      MemHs 2 V → MemHsN 2 Ψ → IsSymm fermionic Ψ →
      |rgD Vee K M V Ψ
          - (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re|
        ≤ C * √(normHsSq 2 V) * (normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
          + normL2SqN (rgMul (fun P => 1 + kSq P) Ψ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := paper_aux_rgD_split (N := N) hD hVee le_rfl
  obtain ⟨C₁, hC₁, h1⟩ := paper_aux_rgD_split (N := N) hD hVee zero_le_one
  refine ⟨2 * (|1 - K| * C₀ + |K| * C₁), by positivity,
    fun M V Ψ fermionic hM hVr hV hΨ hsym => ?_⟩
  have e0 := h0 M V Ψ fermionic hM.le hVr hV hΨ hsym
  have e1 := h1 M V Ψ fermionic hM.le hVr hV hΨ hsym
  rw [paper_aux_current_eq M (divCurrent Ψ) hVr] at e0 e1
  rw [paper_aux_rgD_affine hD hVee K M hV hΨ, paper_aux_bracketP_eq]
  set J := (∑' q, conj (V q) * ((1 + rgB M q ^ 2 : ℝ) : ℂ) * divCurrent Ψ q).re
  set X := ∑' p, totWeight 2 p * ‖Ψ p‖ ^ 2
  set E := rgEbar M Ψ
  set E₁ := normHsSqN 1 (rgMul (fun P => 1 + rgB M P) Ψ)
  set w := √(normHsSq 2 V)
  have hX : 0 ≤ X := tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have hE : 0 ≤ E := rg_rgEbar_nonneg M Ψ
  have hEE : E ≤ E₁ := paper_aux_rgEbar_le M (ne_memHsN_one hΨ).1
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hamgm : √X * √E + E ≤ 2 * (X + E₁) := by
    have h := sq_nonneg (√X - √E)
    have := Real.sq_sqrt hX
    have := Real.sq_sqrt hE
    nlinarith
  have hsplit : rgD Vee 0 M V Ψ + K * (rgD Vee 1 M V Ψ - rgD Vee 0 M V Ψ) - J
      = (1 - K) * (rgD Vee 0 M V Ψ - J) + K * (rgD Vee 1 M V Ψ - J) := by ring
  rw [hsplit]
  have hq : 0 ≤ w * (√X * √E + E) := by positivity
  calc |(1 - K) * (rgD Vee 0 M V Ψ - J) + K * (rgD Vee 1 M V Ψ - J)|
      ≤ |1 - K| * (C₀ * w * (√X * √E + E)) + |K| * (C₁ * w * (√X * √E + E)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left e0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
    _ = (|1 - K| * C₀ + |K| * C₁) * (w * (√X * √E + E)) := by ring
    _ ≤ (|1 - K| * C₀ + |K| * C₁) * (w * (2 * (X + E₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hamgm hw) (by positivity)
    _ = 2 * (|1 - K| * C₀ + |K| * C₁) * w * (E₁ + X) := by ring

end Energy

end DFT.Continuum.Torus.TimeDependent.Density
