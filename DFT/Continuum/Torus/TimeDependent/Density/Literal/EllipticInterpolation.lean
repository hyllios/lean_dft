/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents
import ForMathlib.Analysis.Normed.WeightedMatrixInterpolation

/-! # The intermediate Sobolev exponents in Lemma 3.2 (TeX l.615) -/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
open scoped lp
variable {D : ℕ}

private noncomputable abbrev CoeffSpace (d : ℕ) := ℓ²(Mom d, ℂ)

private noncomputable def noConstant (f : Fn D) (m : Mom D) : ℂ :=
  if m = 0 then 0 else f m

private noncomputable def shifted (f : Fn D) (m : Mom D) : ℂ :=
  ((1 + kSq m : ℝ) : ℂ) * f m

private theorem coeff_mem (x : CoeffSpace D) : MemL2 x := by
  simpa [MemL2] using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 x.property

private noncomputable def toCoeff (f : Fn D) (hf : MemL2 f) : CoeffSpace D :=
  ⟨f, (memℓp_gen_iff (by norm_num)).2 (by simpa [MemL2] using hf)⟩

private theorem coeff_norm (x : CoeffSpace D) : √(normL2Sq x) = ‖x‖ := by
  have h : ‖x‖ ^ 2 = normL2Sq x := by
    simpa [normL2Sq] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private theorem noConstant_bound {w : Mom D → ℝ} (hw : ∀ m, 0 ≤ w m)
    {f : Fn D} (hf : Summable fun m => w m * ‖f m‖ ^ 2) :
    Summable (fun m => w m * ‖noConstant f m‖ ^ 2) ∧
      (∑' m, w m * ‖noConstant f m‖ ^ 2) ≤ ∑' m, w m * ‖f m‖ ^ 2 := by
  have hle (m) : w m * ‖noConstant f m‖ ^ 2 ≤ w m * ‖f m‖ ^ 2 := by
    by_cases hm : m = 0
    · simp [noConstant, hm, mul_nonneg (hw _) (sq_nonneg _)]
    · simp [noConstant, hm]
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m) (sq_nonneg _)) hle hf
  exact ⟨hs, hs.tsum_le_tsum hle hf⟩

private theorem noConstant_low (x : CoeffSpace D) :
    MemL2 (noConstant x) ∧ √(normL2Sq (noConstant x)) ≤ ‖x‖ := by
  have h := noConstant_bound (w := fun _ => 1) (f := x) (fun _ => zero_le_one)
    (by simpa [MemL2] using coeff_mem x)
  rw [← coeff_norm]
  exact ⟨by simpa [MemL2] using h.1, Real.sqrt_le_sqrt (by simpa [normL2Sq] using h.2)⟩

private theorem noConstant_high {f : Fn D} (hf : MemHs 2 f) :
    MemHs 2 (noConstant f) ∧ √(normHsSq 2 (noConstant f)) ≤ √(normHsSq 2 f) := by
  have h := noConstant_bound (w := fun m => 1 + kSq m ^ 2)
    (fun _ => by positivity) hf
  exact ⟨h.1,Real.sqrt_le_sqrt h.2⟩

private theorem elliptic_clm {r : Fn D} (hr : MemHs 1 r)
    (solve : ∀ f : Fn D, MemL2 f → f 0 = 0 →
      ∃! u : Fn D, MemL2 u ∧ u 0 = 0 ∧ kAct r u = shifted f)
    {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ f u : Fn D, MemL2 f → f 0 = 0 → MemL2 u → u 0 = 0 →
      kAct r u = shifted f → √(normL2Sq u) ≤ C * √(normL2Sq f)) :
    ∃ B : CoeffSpace D →L[ℂ] CoeffSpace D, ∀ x, B x 0 = 0 ∧
      kAct r (B x) = shifted (noConstant x) := by
  classical
  have sol (x : CoeffSpace D) := solve (noConstant x) (noConstant_low x).1 (by simp [noConstant])
  let U (x : CoeffSpace D) := toCoeff (sol x).choose (sol x).choose_spec.1.1
  have hu (x : CoeffSpace D) : U x 0 = 0 ∧ kAct r (U x) = shifted (noConstant x) :=
    (sol x).choose_spec.1.2
  have uniq (x y : CoeffSpace D) (hy : y 0 = 0)
      (he : kAct r y = shifted (noConstant x)) : U x = y :=
    lp.ext ((sol x).choose_spec.2 y ⟨coeff_mem _,hy,he⟩).symm
  let L : CoeffSpace D →ₗ[ℂ] CoeffSpace D :=
    { toFun := U
      map_add' := by
        intro x y
        apply uniq
        · simp [(hu x).1,(hu y).1]
        · rw [lp.coeFn_add, kAct_add_right hr (paper_aux_memHs_zero (coeff_mem _))
            (paper_aux_memHs_zero (coeff_mem _)), (hu x).2, (hu y).2]
          funext m
          by_cases h : m = 0 <;> simp [shifted,noConstant,h,mul_add]
      map_smul' := by
        intro z x
        apply uniq
        · simp [lp.coeFn_smul,(hu x).1]
        · have e : kAct r (z • U x) = z • kAct r (U x) := by
            funext m
            change (∑' q, _ * (z * U x q)) = z * ∑' q, _ * U x q
            rw [← tsum_mul_left]
            exact tsum_congr fun q => by ring
          change kAct r (z • (U x : Fn D)) = _
          rw [e,(hu x).2]
          funext m
          by_cases h : m = 0 <;> simp [shifted,noConstant,h,lp.coeFn_smul]
          ring }
  refine ⟨L.mkContinuous C ?_, hu⟩
  intro x
  change ‖U x‖ ≤ _
  rw [← coeff_norm]
  exact (bound _ _ (noConstant_low x).1 (by simp [noConstant]) (coeff_mem _) (hu x).1
    (hu x).2).trans (mul_le_mul_of_nonneg_left (noConstant_low x).2 hC)

private theorem compare_weights {w v : Mom D → ℝ} {a : ℝ} {f : Fn D}
    (hw : ∀ m, 0 ≤ w m) (hle : ∀ m, w m ≤ a * v m)
    (hf : Summable fun m => v m * ‖f m‖ ^ 2) :
    (∑' m, w m * ‖f m‖ ^ 2) ≤ a * ∑' m, v m * ‖f m‖ ^ 2 := by
  have h m : w m * ‖f m‖ ^ 2 ≤ a * (v m * ‖f m‖ ^ 2) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle m) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m) (sq_nonneg _)) h (hf.mul_left a)
  exact (hs.tsum_le_tsum h (hf.mul_left a)).trans_eq tsum_mul_left

private theorem compare_B {s : ℝ} (hs : s ∈ Icc 0 2) {f : Fn D} (hf : MemHsR s f) :
    normHsBSq s f ≤ 4 * normHsRSq s f := by
  apply compare_weights (fun m => Real.rpow_nonneg (bracket_pos m).le s) _ hf
  intro m
  apply (hsB_weight_le hs.1 m).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s))
  calc (2 : ℝ)^s ≤ 2^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2
       _ = 4 := by norm_num

private theorem compare_R {s : ℝ} (hs : 0 ≤ s) {f : Fn D} (hf : MemHsB s f) :
    normHsRSq s f ≤ 2 * normHsBSq s f :=
  compare_weights (fun m => add_nonneg zero_le_one (Real.rpow_nonneg (kSq_nonneg m) s))
    (hsR_weight_le hs) hf

private theorem interpolated_bound (B : CoeffSpace D →L[ℂ] CoeffSpace D) {C : ℝ} (hC : 0 ≤ C)
    (low : ∀ x, ‖B x‖ ≤ C * ‖x‖)
    (high : ∀ x : CoeffSpace D, MemHs 2 x → MemHs 2 (B x) ∧
      √(normHsSq 2 (B x)) ≤ C * √(normHsSq 2 x))
    {s : ℝ} (hs : s ∈ Icc 0 2) (x : CoeffSpace D) (hx : MemHsR s x) :
    MemHsR s (B x) ∧ √(normHsRSq s (B x)) ≤ 16 * C * √(normHsRSq s x) := by
  let w (m : Mom D) := 1 + kSq m
  have htwo : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, le_rfl⟩
  have highB (y : CoeffSpace D) (hy : MemHsB 2 y) :
      MemHsB 2 (B y) ∧ normHsBSq 2 (B y) ≤ (4*C)^2 * normHsBSq 2 y := by
    have hyr := (memHsR_iff_memHsB htwo.1 _).2 hy
    obtain ⟨ho,he⟩ := high y ((memHsR_natCast_iff 2 _).1 hyr)
    have hor := (memHsR_natCast_iff 2 _).2 ho
    have e := paper_aux_sq_le_of_sqrt_le (nx_normHsSq_nonneg _ _) (nx_normHsSq_nonneg _ _) he
    have hxle := compare_R htwo.1 hy
    have hyle := compare_B htwo hor
    rw [show (2 : ℝ) = ↑(2 : ℕ) by norm_num, normHsRSq_natCast] at hxle hyle
    refine ⟨(memHsR_iff_memHsB htwo.1 _).1 hor, ?_⟩
    calc normHsBSq 2 (B y) ≤ 4*(C^2*(2*normHsBSq 2 y)) :=
           hyle.trans (mul_le_mul_of_nonneg_left (e.trans
             (mul_le_mul_of_nonneg_left hxle (sq_nonneg C))) (by norm_num))
         _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (normHsBSq_nonneg (s := 2) (y : Fn D))]
  have hb := (memHsR_iff_memHsB hs.1 _).1 hx
  have hθ : s / 2 ∈ Icc 0 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have heθ : 2 * (s/2) = s := by ring
  obtain ⟨hy,he⟩ := ForMathlib.weighted_lp_interpolation B w w one_le_bracket one_le_bracket
    (C := 4*C) (by positivity)
    (fun y => (low y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun y h => by
      simpa [MemHsB,normHsBSq,w,Real.rpow_two] using
        highB y (by simpa [MemHsB,w,Real.rpow_two] using h))
    hθ x (by simpa [heθ,w,MemHsB] using hb)
  rw [heθ] at hy he
  have ho := (memHsR_iff_memHsB hs.1 _).2 hy
  change normHsBSq s (B x) ≤ (4*C)^2 * normHsBSq s x at he
  refine ⟨ho, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  rw [mul_pow,Real.sq_sqrt (normHsRSq_nonneg _)]
  calc normHsRSq s (B x) ≤ 2*((4*C)^2*(4*normHsRSq s x)) :=
         (compare_R hs.1 hy).trans (mul_le_mul_of_nonneg_left
           (he.trans (mul_le_mul_of_nonneg_left (compare_B hs hx) (sq_nonneg _))) zero_le_two)
       _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) (normHsRSq_nonneg (s := s) (x : Fn D))]

/-- Both estimates of Lemma 3.2 hold uniformly for all intermediate real exponents.
The second compares the inverses on the same mean-zero datum. -/
theorem paper_lemma_3_2_interpolation (hD : D ≤ 3) {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hρ : InD ρ ρ' ρ'' T) (hreal : ∀ t ∈ Icc 0 T, IsReal (ρ t)) (hc : 0 < c)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, c ≤ (pointValue (ρ t) x).re) :
    ∃ C ≥ 0, ∀ s ∈ Icc (0 : ℝ) 2, ∀ F : Fn D, MemHsR s F → F 0 = 0 →
      (∀ t ∈ Icc 0 T, ∃! V : Fn D, MemL2 V ∧ V 0 = 0 ∧
        kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m)) ∧
      (∀ t ∈ Icc 0 T, ∀ V : Fn D, MemL2 V → V 0 = 0 →
        kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
        MemHsR s V ∧ √(normHsRSq s V) ≤ C * √(normHsRSq s F)) ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ V V' : Fn D,
        MemL2 V → V 0 = 0 → MemL2 V' → V' 0 = 0 →
        kAct (ρ t) V = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
        kAct (ρ t') V' = (fun m => ((1 + kSq m : ℝ) : ℂ) * F m) →
        MemHsR s (V - V') ∧ √(normHsRSq s (V - V')) ≤
          C * √(normHsSq 3 (ρ t - ρ t')) * √(normHsRSq s F) := by
  classical
  obtain ⟨-,sHi,C₂,hC₂,bHi⟩ := paper_lemma_3_2_a hD hρ hreal hc hpos
  obtain ⟨-,-,sLo,C₀,hC₀,bLo⟩ := paper_lemma_3_2_b_full hD hρ hreal hc hpos
  obtain ⟨E₂,hE₂,dHi⟩ := paper_lemma_3_2_c hD hρ hreal hc hpos
  obtain ⟨E₀,hE₀,dLo⟩ := paper_lemma_3_2_c_zero_full hD hρ hreal hc hpos
  let C := C₀ + C₂ + E₀ + E₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have solve (t : Icc 0 T) (f : Fn D) (hf : MemL2 f) (hz : f 0 = 0) :
      ∃! u : Fn D, MemL2 u ∧ u 0 = 0 ∧ kAct (ρ t) u = shifted f := by
    apply sLo t t.2
    · exact hf.congr fun m => (paper_aux_oneSubLap_B f m).symm
    · simp [shifted,hz]
  have existsB (t : Icc 0 T) := elliptic_clm (memHs_mono (by norm_num : 1 ≤ 4) (hρ.1.1 _ t.2))
    (solve t) hC₀ (bLo _ t.2)
  choose B hB using existsB
  have hreg (t : Icc 0 T) (x : CoeffSpace D) (hx : MemHs 2 x) : MemHs 2 (B t x) := by
    have h := noConstant_high hx
    obtain ⟨v,hv,-⟩ := sHi t t.2 (shifted (noConstant x)) (paper_aux_oneSubLap h.1).1
      (by simp [noConstant,shifted])
    have eqv : (B t x : Fn D) = v := (solve t _ (noConstant_low x).1 (by simp [noConstant])).unique
      ⟨coeff_mem _,hB t x⟩ ⟨hv.1.memL2,hv.2⟩
    rw [eqv]
    exact hv.1
  have bound (t : Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 2) (x : CoeffSpace D) (hx : MemHsR s x) :=
    interpolated_bound (B t) hC (fun y => by
      rw [← coeff_norm]
      exact (bLo _ t.2 _ _ (noConstant_low y).1 (by simp [noConstant]) (coeff_mem _)
        (hB t y).1 (hB t y).2).trans (mul_le_mul (by dsimp [C]; linarith)
          (noConstant_low y).2 (Real.sqrt_nonneg _) hC)) (fun y hy => by
      have hg := noConstant_high hy
      have hu := hreg t y hy
      exact ⟨hu,(bHi _ t.2 _ _ hg.1 (by simp [noConstant]) hu (hB t y).1 (hB t y).2).trans
        (mul_le_mul (by dsimp [C]; linarith) hg.2 (Real.sqrt_nonneg _) hC)⟩) hs x hx
  refine ⟨16*C,by positivity,?_⟩
  intro s hs F hF hFz
  have hF₂ : MemL2 F := Summable.of_nonneg_of_le (fun m => sq_nonneg ‖F m‖)
    (fun m => le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [Real.rpow_nonneg (kSq_nonneg m) s])) hF
  let x := toCoeff F hF₂
  have hclip : noConstant x = F := by
    funext m
    by_cases hm : m = 0 <;> simp [noConstant,hm,x,toCoeff,hFz]
  have identify (t : Icc 0 T) (V : Fn D) (hV : MemL2 V) (hz : V 0 = 0)
      (he : kAct (ρ t) V = shifted F) : V = (B t x : Fn D) :=
    (solve t F hF₂ hFz).unique ⟨hV,hz,he⟩ ⟨coeff_mem _,(hB t x).1,by rw [← hclip]; exact (hB t x).2⟩
  refine ⟨fun t ht => solve ⟨t,ht⟩ F hF₂ hFz, ?_, ?_⟩
  · intro t ht V hv hz he
    rw [identify ⟨t,ht⟩ V hv hz he]
    exact bound ⟨t,ht⟩ s hs x hF
  · intro t ht t' ht' V V' hv hz hv' hz' he he'
    let i : Icc 0 T := ⟨t,ht⟩
    let j : Icc 0 T := ⟨t',ht'⟩
    let δ := √(normHsSq 3 (ρ t - ρ t'))
    have hδ : 0 ≤ δ := Real.sqrt_nonneg _
    rw [identify i V hv hz he,identify j V' hv' hz' he']
    have result := interpolated_bound (B i - B j) (mul_nonneg hC hδ) (fun y => by
      rw [← coeff_norm]
      exact (dLo _ ht _ ht' _ _ _ (noConstant_low y).1 (by simp [noConstant]) (coeff_mem _)
        (hB i y).1 (coeff_mem _) (hB j y).1 (hB i y).2 (hB j y).2).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ)
            (noConstant_low y).2 (Real.sqrt_nonneg _) (mul_nonneg hC hδ))) (fun y hy => by
      have hg := noConstant_high hy
      have hi := hreg i y hy
      have hj := hreg j y hy
      exact ⟨hi.sub hj, (dHi _ ht _ ht' _ _ _ hg.1 (by simp [noConstant]) hi (hB i y).1 hj
        (hB j y).1 (hB i y).2 (hB j y).2).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hδ) hg.2
            (Real.sqrt_nonneg _) (mul_nonneg hC hδ))⟩) hs x hF
    exact ⟨result.1, result.2.trans_eq (by dsimp [δ,x,toCoeff]; ring)⟩

end DFT.Continuum.Torus.TimeDependent.Density
