/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.EnergyComm
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Exist
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# Lemma 3.5 (3.3) at `s = 0`, weaker form: `‖V_Ψ - V_Ψ̃‖₂ ≤ C ‖Ψ - Ψ̃‖_{H¹}`

For the energy step of Lemma 3.11 of arXiv:2611.22942 the difference of the two nonlinear
potentials must be controlled in `L²` by the `H¹` norm of `δ = Ψ - Ψ̃` only. Two ingredients:

* **the dual estimate for `K_ρ`** (`ne_dual_bound`): for real `ρ` and mean-zero `u ∈ H²`,
  `‖u‖²₂ ≤ 2C ∑_k (1 + |k|²)⁻² |(K_ρ u)^(k)|²`, i.e. `‖u‖₂ ≲ ‖K_ρ u‖_{H⁻²}`. Proof by duality:
  solve `K_ρ w = u` with `‖w‖_{H²} ≤ C ‖u‖₂` (Lemma 3.2, `DensityData.invert_K_exists`) and use
  the symmetry `⟨u, K_ρ w⟩ = ⟨K_ρ u, w⟩` (`ne_kAct_sym`);
* **`Q` in `H⁻²`** (`ne_qPsi_dual`): `‖Q_a - Q_b‖_{H⁻²} ≤ C ‖a - b‖_{H¹} (‖a‖_{H¹₂} + ‖b‖_{H¹₂})`,
  from the pointwise bounds of `QPsiBound.lean` (two derivatives fall on `|k|²`, which the
  weight `(1 + |k|²)⁻¹` absorbs) and Lemma 3.3 (`rhoAbs_bound`) with all the weight `⟨𝒫⟩²` on the
  factor `a` or `b`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## The dual estimate for `K_ρ` -/

/-- **`K_ρ` is symmetric** for real `ρ` with `∑ (1 + |k|²)|ρ̂| < ∞`:
`⟨u, K_ρ w⟩ = ⟨K_ρ u, w⟩` for `u, w ∈ H¹`. -/
theorem ne_kAct_sym {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) (hreal : IsReal ρ)
    {u w : Fn D} (hu : MemHs 1 u) (hw : MemHs 1 w) :
    ∑' m, conj (u m) * kAct ρ w m = ∑' m, conj (kAct ρ u m) * w m := by
  have hρ1 : Summable fun m => ‖ρ m‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket m)) hρ
  have hu' : Summable fun m => kSq m * ‖u m‖ ^ 2 := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (by simp [pow_one]) (sq_nonneg _)) hu
  have hw' : Summable fun m => kSq m * ‖w m‖ ^ 2 := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _))
    (fun m => mul_le_mul_of_nonneg_right (by simp [pow_one]) (sq_nonneg _)) hw
  have H1 := ne_summable_conv_prod hρ1 (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)) hu'
  have H2' := ne_summable_conv_prod (ρ := fun m => ρ (-m))
    ((Equiv.neg (Mom D)).summable_iff.mpr hρ1 |>.congr fun m => rfl)
    (fun m => mul_nonneg (kSq_nonneg m) (sq_nonneg _)) hw'
  have H2 : Summable (fun x : Mom D × Mom D => ‖ρ (x.1 - x.2)‖ * (kSq x.2 * ‖w x.2‖ ^ 2)) :=
    H2'.prod_symm.congr fun x => by simp [neg_sub]
  obtain ⟨T, hTd⟩ : ∃ T : Mom D × Mom D → ℂ, ∀ x, T x =
      conj (u x.1) * ((kDot x.1 x.2 : ℂ) * ρ (x.1 - x.2) * w x.2) := ⟨_, fun _ => rfl⟩
  have hTb : ∀ x, ‖T x‖ ≤ ‖ρ (x.1 - x.2)‖ * (kSq x.1 * ‖u x.1‖ ^ 2)
      + ‖ρ (x.1 - x.2)‖ * (kSq x.2 * ‖w x.2‖ ^ 2) := fun x => by
    rw [hTd]
    simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hk := abs_kDot_le x.1 x.2
    have hs1 := Real.sq_sqrt (kSq_nonneg x.1)
    have hs2 := Real.sq_sqrt (kSq_nonneg x.2)
    have hr := norm_nonneg (ρ (x.1 - x.2))
    have hu0 := norm_nonneg (u x.1)
    have hw0 := norm_nonneg (w x.2)
    have h1 : |kDot x.1 x.2| * ‖u x.1‖ * ‖w x.2‖
        ≤ √(kSq x.1) * ‖u x.1‖ * (√(kSq x.2) * ‖w x.2‖) := by
      have := mul_le_mul_of_nonneg_right hk (mul_nonneg hu0 hw0)
      linarith [this]
    have h2 : √(kSq x.1) * ‖u x.1‖ * (√(kSq x.2) * ‖w x.2‖)
        ≤ kSq x.1 * ‖u x.1‖ ^ 2 + kSq x.2 * ‖w x.2‖ ^ 2 := by
      nlinarith [sq_nonneg (√(kSq x.1) * ‖u x.1‖ - √(kSq x.2) * ‖w x.2‖)]
    calc ‖u x.1‖ * (|kDot x.1 x.2| * ‖ρ (x.1 - x.2)‖ * ‖w x.2‖)
        = ‖ρ (x.1 - x.2)‖ * (|kDot x.1 x.2| * ‖u x.1‖ * ‖w x.2‖) := by ring
      _ ≤ ‖ρ (x.1 - x.2)‖ * (kSq x.1 * ‖u x.1‖ ^ 2 + kSq x.2 * ‖w x.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hr
      _ = _ := by ring
  have hT : Summable T := Summable.of_norm_bounded (H1.add H2) hTb
  have hT' : Summable (Function.uncurry fun m q => T (m, q)) := hT
  have hL : ∑' m, conj (u m) * kAct ρ w m = ∑' m, ∑' q, T (m, q) := by
    refine tsum_congr fun m => ?_
    simp only [kAct, hTd]
    rw [← tsum_mul_left]
  have hR : ∑' q, conj (kAct ρ u q) * w q = ∑' q, ∑' m, T (m, q) := by
    refine tsum_congr fun q => ?_
    simp only [kAct, hTd, Complex.conj_tsum, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    have hr : conj (ρ (q - m)) = ρ (m - q) := by rw [← hreal, neg_sub]
    simp only [map_mul, Complex.conj_ofReal, hr, ne_kDot_comm q m]
    ring
  rw [hL, hR, hT'.tsum_comm]

/-- **The dual estimate**: if `K_ρ w = u` with `‖w‖²_{H²} ≤ C ‖u‖²₂`, then
`‖u‖²₂ ≤ 2C ∑_k (1 + |k|²)⁻² |(K_ρ u)^(k)|²` (for real `ρ`, `u, w ∈ H²`). -/
theorem ne_dual_bound {ρ : Fn D} (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖)
    (hreal : IsReal ρ) {u w : Fn D} (hu : MemHs 2 u) (hw : MemHs 2 w) (hK : kAct ρ w = u)
    {C : ℝ} (hC0 : 0 ≤ C) (hwb : normHsSq 2 w ≤ C * normL2Sq u) :
    Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2) ∧
      normL2Sq u ≤ 2 * C * ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2 := by
  have hKu := (ke_kAct_bound hρ hu).1
  have hW : ∀ m : Mom D, 0 < ((1 + kSq m) ^ 2)⁻¹ := fun m => by
    have := bracket_pos m; positivity
  have hs1 : Summable fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hW m).le (sq_nonneg _))
      (fun m => ?_) hKu
    have h1 : ((1 + kSq m) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have := one_le_bracket m; nlinarith)
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hwle : ∀ m, ((1 + kSq m) ^ 2)⁻¹⁻¹ * ‖w m‖ ^ 2 ≤ 2 * ((1 + kSq m ^ 2) * ‖w m‖ ^ 2) :=
    fun m => by
      rw [inv_inv]
      have := sq_nonneg (kSq m - 1)
      have := sq_nonneg ‖w m‖
      nlinarith
  have hs2 : Summable fun m => ((1 + kSq m) ^ 2)⁻¹⁻¹ * ‖w m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (inv_nonneg.mpr (hW m).le) (sq_nonneg _))
      hwle (hw.mul_left 2)
  obtain ⟨-, hcs⟩ := vo_cs hW hs1 hs2
  have hsym := ne_kAct_sym hρ hreal (memHs_mono (by norm_num) hu) (memHs_mono (by norm_num) hw)
  rw [hK] at hsym
  have hnorm : ‖∑' m, conj (u m) * u m‖ = normL2Sq u := by
    have : ∑' m, conj (u m) * u m = ((normL2Sq u : ℝ) : ℂ) := by
      simp only [normL2Sq, Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      rw [Complex.conj_mul']
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
  rw [← hsym, hnorm] at hcs
  have hX0 : 0 ≤ ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2 :=
    tsum_nonneg fun m => mul_nonneg (hW m).le (sq_nonneg _)
  have hw2 : ∑' m, ((1 + kSq m) ^ 2)⁻¹⁻¹ * ‖w m‖ ^ 2 ≤ 2 * C * normL2Sq u := by
    refine (Summable.tsum_le_tsum hwle hs2 (hw.mul_left 2)).trans ?_
    rw [tsum_mul_left]
    have : ∑' m, (1 + kSq m ^ 2) * ‖w m‖ ^ 2 = normHsSq 2 w := rfl
    rw [this]
    linarith
  refine ⟨hs1, vo_le_of_sq_le (tsum_nonneg fun _ => sq_nonneg _) (by positivity) hX0 ?_⟩
  calc normL2Sq u ^ 2 ≤ (∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2)
        * ∑' m, ((1 + kSq m) ^ 2)⁻¹⁻¹ * ‖w m‖ ^ 2 := hcs
    _ ≤ (∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2) * (2 * C * normL2Sq u) :=
        mul_le_mul_of_nonneg_left hw2 hX0
    _ = 2 * C * normL2Sq u * ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct ρ u m‖ ^ 2 := by ring

/-! ## `Q` in `H⁻²` -/

section Vee

variable [NeZero N] (h01 : (1 : Fin N) ≠ 0) {V : Fn D} (hreal : ∀ q, conj (V q) = V q)
  (heven : ∀ q, V (-q) = V q) (hV : MemL2 V) {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hCf : VoFormBound V Cf)
include h01 hreal heven hV hCf0 hCf

/-- The pointwise bound for the interaction part `Q_ee(a,b)(k)` (the formula in the proof of
`qVee_bound`, stated for later use with other weights). -/
theorem ne_qVee_pt (hD : D ≤ 3) {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) (m : Mom D) :
    Summable (fun pv => conj (a pv) * qbJ V b m pv) ∧
      ‖qVee V a b m‖ ≤ kSq m * rhoAbs (fun pv => ‖a pv‖) (fun pv => ‖vonOp V b pv‖) m
        + √(kSq m) * rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖) (fun pv => ‖vonOp V b pv‖) m
        + √(kSq m) * rhoAbs (fun pv => ‖vonOp V a pv‖) (fun pv => √(kSq (pv 0)) * ‖b pv‖) m := by
  obtain ⟨Cb, hCb, hrb⟩ := qb_rho_bound (N := N) hD
  obtain ⟨sa1, na1, sa2, na2, sa3, la⟩ := qb_summable_parts ha
  obtain ⟨sb1, nb1, sb2, nb2, sb3, lb⟩ := qb_summable_parts hb
  obtain ⟨sVa, nVa⟩ := qb_vonOp_weight h01 hreal heven hV hCf0 hCf ha
  obtain ⟨sVb, nVb⟩ := qb_vonOp_weight h01 hreal heven hV hCf0 hCf hb
  set α1 : (Fin N → Mom D) → ℝ := fun pv => ‖a pv‖ with hα1
  set α2 : (Fin N → Mom D) → ℝ := fun pv => √(kSq (pv 0)) * ‖a pv‖ with hα2
  set αV : (Fin N → Mom D) → ℝ := fun pv => ‖vonOp V a pv‖ with hαV
  set β2 : (Fin N → Mom D) → ℝ := fun pv => √(kSq (pv 0)) * ‖b pv‖ with hβ2
  set βV : (Fin N → Mom D) → ℝ := fun pv => ‖vonOp V b pv‖ with hβV
  obtain ⟨p1, r1, l1⟩ := hrb α1 βV (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) sa1 sVb
  obtain ⟨p2, r2, l2⟩ := hrb α2 βV (fun _ => by positivity) (fun _ => norm_nonneg _) sa2 sVb
  obtain ⟨p3, r3, l3⟩ := hrb αV β2 (fun _ => norm_nonneg _) (fun _ => by positivity) sVa sb2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  -- the formula and the pointwise bound
  have key : ∀ m, Summable (fun pv => conj (a pv) * qbJ V b m pv) ∧
      ‖qVee V a b m‖ ≤ kSq m * rhoAbs α1 βV m + √(kSq m) * rhoAbs α2 βV m
        + √(kSq m) * rhoAbs αV β2 m := by
    intro m
    set c : Wf N D := fun r => qbDm m b (Function.update r 0 (r 0 + m)) with hc
    have hDb := qb_memL2N_qbDm m sb3
    have hcL : MemL2N c := ((shiftFirst m).summable_iff (f := fun r => ‖qbDm m b r‖ ^ 2)).mpr hDb
    obtain ⟨sy1, sy2, hsym⟩ := von_sym h01 hreal heven hV hCf0 hCf sa3 hcL
    set X : (Fin N → Mom D) → ℂ := fun pv =>
      conj (a pv) * ((kDot m (pv 0 + m) : ℂ) * vonOp V b (Function.update pv 0 (pv 0 + m)))
      with hX
    set Y : (Fin N → Mom D) → ℂ := fun pv => conj (a pv) * vonOp V c pv with hY
    have hXb : ∀ pv, ‖X pv‖ ≤ √(kSq m) * (α2 pv * βV (Function.update pv 0 (pv 0 + m)))
        + kSq m * (α1 pv * βV (Function.update pv 0 (pv 0 + m))) := by
      intro pv
      simp only [hX, hα1, hα2, hβV, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs]
      have hk : |kDot m (pv 0 + m)| ≤ √(kSq m) * (√(kSq (pv 0)) + √(kSq m)) :=
        (abs_kDot_le m _).trans (mul_le_mul_of_nonneg_left (sqrt_kSq_add_le _ _)
          (Real.sqrt_nonneg _))
      have hm := Real.mul_self_sqrt (kSq_nonneg m)
      have h0 : 0 ≤ ‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖ := by positivity
      calc ‖a pv‖ * (|kDot m (pv 0 + m)| * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖)
          = |kDot m (pv 0 + m)| * (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) := by
            ring
        _ ≤ √(kSq m) * (√(kSq (pv 0)) + √(kSq m)) *
              (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) :=
            mul_le_mul_of_nonneg_right hk h0
        _ = √(kSq m) * (√(kSq (pv 0)) * ‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖)
            + (√(kSq m) * √(kSq m)) * (‖a pv‖ * ‖vonOp V b (Function.update pv 0 (pv 0 + m))‖) := by
            ring
        _ = _ := by rw [hm]
    have hRs : Summable fun pv => √(kSq m) * (α2 pv * βV (Function.update pv 0 (pv 0 + m)))
        + kSq m * (α1 pv * βV (Function.update pv 0 (pv 0 + m))) :=
      ((p2 m).mul_left _).add ((p1 m).mul_left _)
    have hXs : Summable fun pv => ‖X pv‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hXb hRs
    have hYs : Summable fun pv => ‖Y pv‖ := sy1
    have hJ : ∀ pv, conj (a pv) * qbJ V b m pv = X pv - Y pv := fun pv => by
      have e : vonOp V (qbDm m b) (Function.update pv 0 (pv 0 + m)) = vonOp V c pv :=
        qb_vonOp_shift h01 V (qbDm m b) m pv
      rw [(qb_J_eq h01 hV lb hDb pv).2, hX, hY, e]
      ring
    have hsum : Summable fun pv => conj (a pv) * qbJ V b m pv :=
      ((Summable.of_norm hXs).sub (Summable.of_norm hYs)).congr fun pv => (hJ pv).symm
    refine ⟨hsum, ?_⟩
    rw [qVee_eq_qbJ, tsum_congr hJ, (Summable.of_norm hXs).tsum_sub (Summable.of_norm hYs), hY,
      hsym]
    -- the two remaining sums
    have hT1 : ‖∑' pv, X pv‖ ≤ kSq m * rhoAbs α1 βV m + √(kSq m) * rhoAbs α2 βV m := by
      refine (norm_tsum_le_tsum_norm hXs).trans ((Summable.tsum_le_tsum hXb hXs hRs).trans ?_)
      rw [((p2 m).mul_left _).tsum_add ((p1 m).mul_left _), tsum_mul_left, tsum_mul_left]
      have e1 : ∑' pv, α1 pv * βV (Function.update pv 0 (pv 0 + m)) = rhoAbs α1 βV m / N := by
        rw [rhoAbs]; field_simp
      have e2 : ∑' pv, α2 pv * βV (Function.update pv 0 (pv 0 + m)) = rhoAbs α2 βV m / N := by
        rw [rhoAbs]; field_simp
      have hR1 : 0 ≤ rhoAbs α1 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      have hR2 : 0 ≤ rhoAbs α2 βV m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      rw [e1, e2]
      have := div_le_self hR1 hN1
      have := div_le_self hR2 hN1
      have := kSq_nonneg m
      have := Real.sqrt_nonneg (kSq m)
      nlinarith
    have hT2 : ‖∑' pv, conj (vonOp V a pv) * c pv‖ ≤ √(kSq m) * rhoAbs αV β2 m := by
      have hb2 : ∀ pv, ‖conj (vonOp V a pv) * c pv‖ ≤
          √(kSq m) * (αV pv * β2 (Function.update pv 0 (pv 0 + m))) := by
        intro pv
        simp only [hc, qbDm, hαV, hβ2, Function.update_self, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs]
        have hk := abs_kDot_le m (pv 0 + m)
        have h0 : 0 ≤ ‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖ := by positivity
        calc ‖vonOp V a pv‖ * (|kDot m (pv 0 + m)| * ‖b (Function.update pv 0 (pv 0 + m))‖)
            = |kDot m (pv 0 + m)| * (‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖) := by
              ring
          _ ≤ √(kSq m) * √(kSq (pv 0 + m)) *
                (‖vonOp V a pv‖ * ‖b (Function.update pv 0 (pv 0 + m))‖) :=
              mul_le_mul_of_nonneg_right hk h0
          _ = _ := by ring
      have h := qb_norm_tsum_le (F := fun pv => conj (vonOp V a pv) * c pv) (α := αV) (β := β2)
        (p3 m) hb2
      have hR3 : 0 ≤ rhoAbs αV β2 m := mul_nonneg hN0.le (tsum_nonneg fun pv => by positivity)
      exact h.2.trans (mul_le_mul_of_nonneg_left (div_le_self hR3 hN1) (Real.sqrt_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith)
  exact key m

end Vee

section QDual

variable [NeZero N]

/-- `rhoAbs_bound` at `s = 0`, in the form `‖R‖²₂ ≤ C ‖⟨𝒫⟩^{s₁} α‖² ‖⟨𝒫⟩^{s₂} β‖²`. -/
theorem ne_rho_sq {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (hsum : (D : ℝ) / 2 < s₁ + s₂) :
    ∃ C ≥ 0, ∀ α β : (Fin N → Mom D) → ℝ, (∀ p, 0 ≤ α p) → (∀ p, 0 ≤ β p) →
      Summable (fun p => totWeight s₁ p * α p ^ 2) →
      Summable (fun p => totWeight s₂ p * β p ^ 2) →
      (∀ m, Summable fun p => α p * β (Function.update p 0 (p 0 + m))) ∧
      Summable (fun m => rhoAbs α β m ^ 2) ∧
      ∑' m, rhoAbs α β m ^ 2 ≤ C * totNormSq s₁ α * totNormSq s₂ β := by
  obtain ⟨C, hC, hr⟩ := rhoAbs_bound (N := N) (D := D) (s := 0) (by simpa using h₁)
    (by simpa using h₂) (by simpa using hsum)
  refine ⟨C, hC, fun α β hα hβ hA hB => ?_⟩
  obtain ⟨hpt, hsm, hle⟩ := hr α β hα hβ hA hB
  have e : ∀ m : Mom D, (1 + kSq m ^ 0) * rhoAbs α β m ^ 2 = 2 * rhoAbs α β m ^ 2 :=
    fun m => by norm_num
  have hs : Summable fun m => rhoAbs α β m ^ 2 :=
    (hsm.div_const 2).congr fun m => by rw [e]; ring
  refine ⟨hpt, hs, ?_⟩
  rw [tsum_congr e, tsum_mul_left] at hle
  have : 0 ≤ ∑' m, rhoAbs α β m ^ 2 := tsum_nonneg fun m => sq_nonneg _
  linarith

theorem ne_rhoAbs_nonneg {α β : (Fin N → Mom D) → ℝ} (hα : ∀ p, 0 ≤ α p) (hβ : ∀ p, 0 ≤ β p)
    (m : Mom D) : 0 ≤ rhoAbs α β m :=
  mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun p => mul_nonneg (hα p) (hβ _))

/-- The weightless norms of `δ ∈ H¹`: `‖δ‖²`, `‖|p₁| δ‖²` are `≤ ‖δ‖²_{H¹}`. -/
theorem ne_parts_H1 {δ : Wf N D} (hδ : MemHsN 1 δ) :
    Summable (fun p => totWeight 0 p * ‖δ p‖ ^ 2) ∧ totNormSq 0 (fun p => ‖δ p‖) ≤ normHsSqN 1 δ
      ∧ Summable (fun p => totWeight 0 p * (√(kSq (p 0)) * ‖δ p‖) ^ 2) ∧
      totNormSq 0 (fun p => √(kSq (p 0)) * ‖δ p‖) ≤ normHsSqN 1 δ := by
  have l1 : ∀ p, totWeight 0 p * ‖δ p‖ ^ 2 ≤ (1 + kSqN p ^ 1) * ‖δ p‖ ^ 2 := fun p => by
    rw [ne_totWeight_zero, one_mul, pow_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [kSqN_nonneg p])
  have l2 : ∀ p, totWeight 0 p * (√(kSq (p 0)) * ‖δ p‖) ^ 2 ≤ (1 + kSqN p ^ 1) * ‖δ p‖ ^ 2 :=
    fun p => by
      rw [ne_totWeight_zero, one_mul, pow_one, mul_pow, Real.sq_sqrt (kSq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN p 0]) (sq_nonneg _)
  have s1 := Summable.of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
    (sq_nonneg _)) l1 hδ
  have s2 := Summable.of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg 0 p)
    (sq_nonneg _)) l2 hδ
  exact ⟨s1, Summable.tsum_le_tsum l1 s1 hδ, s2, Summable.tsum_le_tsum l2 s2 hδ⟩

/-- `‖Q_kin(a,b)(k)‖ ≤ |k|² rhoAbs(|p₁| |a|, |p₁| |b|)(k)`. -/
theorem ne_qKin_pt (hD : D ≤ 3) {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) (m : Mom D) :
    ‖qKin a b m‖ ≤ (1 + kSq m) * rhoAbs (fun p => √(kSq (p 0)) * ‖a p‖)
      (fun p => √(kSq (p 0)) * ‖b p‖) m := by
  obtain ⟨C, -, hrb⟩ := qb_rho_bound (N := N) hD
  obtain ⟨-, -, sa, -, -, -⟩ := qb_summable_parts ha
  obtain ⟨-, -, sb, -, -, -⟩ := qb_summable_parts hb
  obtain ⟨hpt, -, -⟩ := hrb (fun p => √(kSq (p 0)) * ‖a p‖) (fun p => √(kSq (p 0)) * ‖b p‖)
    (fun _ => by positivity) (fun _ => by positivity) sa sb
  have h : ‖qKin a b m‖ ≤ kSq m * (rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖)
      (fun pv => √(kSq (pv 0)) * ‖b pv‖) m / N) :=
    (qb_norm_tsum_le (F := fun pv => ((kDot m (pv 0) * kDot m (pv 0 + m) : ℝ) : ℂ)
        * (conj (a pv) * b (Function.update pv 0 (pv 0 + m))))
      (α := fun pv => √(kSq (pv 0)) * ‖a pv‖) (β := fun pv => √(kSq (pv 0)) * ‖b pv‖)
      (hpt m) (qb_norm_qKin_term a b m)).2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hR : 0 ≤ rhoAbs (fun pv => √(kSq (pv 0)) * ‖a pv‖) (fun pv => √(kSq (pv 0)) * ‖b pv‖) m :=
    ne_rhoAbs_nonneg (fun p => by positivity) (fun p => by positivity) m
  have h2 := div_le_self hR hN1
  have hk := kSq_nonneg m
  refine h.trans ?_
  nlinarith

end QDual

section QDualMain

variable [NeZero N]

omit [NeZero N] in
theorem ne_memHsN_one_of_H12 {Ψ : Wf N D} (h : MemH12 Ψ) :
    MemHsN 1 Ψ ∧ normHsSqN 1 Ψ ≤ normH12Sq Ψ := by
  have hle : ∀ p, (1 + kSqN p ^ 1) * ‖Ψ p‖ ^ 2
      ≤ (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ p‖ ^ 2 := fun p => by
    rw [pow_one]
    have h1 : 0 ≤ (1 + kSqN p) * ‖Ψ p‖ ^ 2 :=
      mul_nonneg (by linarith [kSqN_nonneg p]) (sq_nonneg _)
    have h2 := sq_nonneg (kSq (totalMom p))
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun p => mul_nonneg (by
    have := pow_nonneg (kSqN_nonneg p) 1; linarith) (sq_nonneg _)) hle h
  exact ⟨hs, Summable.tsum_le_tsum hle hs h⟩

/-- The kinetic part of `Q_a - Q_b` in `H⁻²`. -/
theorem ne_qKin_dual (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qKin a a m - qKin b b m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qKin a a m - qKin b b m‖ ^ 2
        ≤ C * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C02, hC02, h02⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl
    (by norm_num) (by linarith)
  obtain ⟨C20, hC20, h20⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  obtain ⟨Ck, -, hKb⟩ := qKin_bound (N := N) hD
  refine ⟨4 * (C02 + C20), by positivity, fun a b ha hb => ?_⟩
  have hd := ha.sub hb
  have hA := normH12Sq_nonneg' ha
  have hB := normH12Sq_nonneg' hb
  obtain ⟨hd1, -⟩ := ne_memHsN_one_of_H12 hd
  have he := ne_normHsSqN_nonneg 1 (a - b)
  obtain ⟨-, -, sδ, nδ⟩ := ne_parts_H1 hd1
  obtain ⟨-, -, sa, na, -, -⟩ := qb_summable_parts ha
  obtain ⟨-, -, sb, nb, -, -⟩ := qb_summable_parts hb
  obtain ⟨R1, hR1⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖(a - b) p‖)
      (fun p => √(kSq (p 0)) * ‖a p‖) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖b p‖)
      (fun p => √(kSq (p 0)) * ‖(a - b) p‖) := ⟨_, rfl⟩
  obtain ⟨-, r1s, r1b⟩ := h02 (fun p => √(kSq (p 0)) * ‖(a - b) p‖)
    (fun p => √(kSq (p 0)) * ‖a p‖) (fun _ => by positivity) (fun _ => by positivity) sδ sa
  obtain ⟨-, r2s, r2b⟩ := h20 (fun p => √(kSq (p 0)) * ‖b p‖)
    (fun p => √(kSq (p 0)) * ‖(a - b) p‖) (fun _ => by positivity) (fun _ => by positivity) sb sδ
  rw [← hR1] at r1s r1b
  rw [← hR2] at r2s r2b
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖qKin a a m - qKin b b m‖ ^ 2
      ≤ 2 * R1 m ^ 2 + 2 * R2 m ^ 2 := by
    intro m
    have e1 := qKin_sub_left m ((hKb a a ha ha).1 m) ((hKb b a hb ha).1 m)
    have e2 := qKin_sub_right m ((hKb b a hb ha).1 m) ((hKb b b hb hb).1 m)
    have hsplit : qKin a a m - qKin b b m = qKin (a - b) a m + qKin b (a - b) m := by
      rw [e1, e2]; ring
    have k1 := ne_qKin_pt hD hd ha m
    have k2 := ne_qKin_pt hD hb hd m
    rw [← hR1] at k1
    rw [← hR2] at k2
    have h := ne_dual_le_sq (X := fun m => qKin a a m - qKin b b m) (S := fun m => R1 m + R2 m) m
      (by
        show ‖qKin a a m - qKin b b m‖ ≤ (1 + kSq m) * (R1 m + R2 m)
        rw [hsplit, mul_add]
        exact (norm_add_le _ _).trans (add_le_add k1 k2))
    refine h.trans ?_
    nlinarith [sq_nonneg (R1 m - R2 m)]
  have hG : Summable fun m => 2 * R1 m ^ 2 + 2 * R2 m ^ 2 := (r1s.mul_left 2).add (r2s.mul_left 2)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (sq_nonneg _)) hpt hG
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hG).trans ?_⟩
  rw [(r1s.mul_left 2).tsum_add (r2s.mul_left 2), tsum_mul_left, tsum_mul_left]
  have t1 : 0 ≤ totNormSq 2 (fun p => √(kSq (p 0)) * ‖a p‖) :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  have t2 : 0 ≤ totNormSq 0 (fun p => √(kSq (p 0)) * ‖(a - b) p‖) :=
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p) (sq_nonneg _)
  have b1 : C02 * totNormSq 0 (fun p => √(kSq (p 0)) * ‖(a - b) p‖)
      * totNormSq 2 (fun p => √(kSq (p 0)) * ‖a p‖)
      ≤ C02 * normHsSqN 1 (a - b) * (2 * normH12Sq a) :=
    mul_le_mul (mul_le_mul_of_nonneg_left nδ hC02) na t1 (by positivity)
  have b2 : C20 * totNormSq 2 (fun p => √(kSq (p 0)) * ‖b p‖)
      * totNormSq 0 (fun p => √(kSq (p 0)) * ‖(a - b) p‖)
      ≤ C20 * (2 * normH12Sq b) * normHsSqN 1 (a - b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left nb hC20) nδ t2 (by positivity)
  nlinarith [mul_nonneg hC02 (mul_nonneg he hB), mul_nonneg hC20 (mul_nonneg he hA)]

/-- The interaction part of `Q_a - Q_b` in `H⁻²` (`N ≥ 2`). -/
theorem ne_qVee_dual (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    (h01 : (1 : Fin N) ≠ 0) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2
        ≤ C * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
  have hDr : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨C02, hC02, h02⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 0) (s₂ := 2) le_rfl
    (by norm_num) (by linarith)
  obtain ⟨C20, hC20, h20⟩ := ne_rho_sq (N := N) (D := D) (s₁ := 2) (s₂ := 0) (by norm_num)
    le_rfl (by linarith)
  obtain ⟨Cf, hCf0, hCf⟩ := hVee.voFormBound
  have hVL : MemL2 Vee := hVee.summable_sq
  have hre : ∀ q, conj (Vee q) = Vee q := hVee.real
  refine ⟨72 * Cf * (C02 + C20), by positivity, fun a b ha hb => ?_⟩
  have hd := ha.sub hb
  have hA := normH12Sq_nonneg' ha
  have hB := normH12Sq_nonneg' hb
  obtain ⟨hd1, -⟩ := ne_memHsN_one_of_H12 hd
  set e := normHsSqN 1 (a - b) with he_def
  have he : 0 ≤ e := ne_normHsSqN_nonneg 1 (a - b)
  obtain ⟨s1δ, n1δ, s2δ, n2δ⟩ := ne_parts_H1 hd1
  -- the interaction applied to `δ`, weightless
  have hcδ : Summable fun r => (1 : ℝ) * ((1 + kSq (r 0)) * ‖(a - b) r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun r => by
      rw [one_mul]; exact mul_nonneg (bracket_pos _).le (sq_nonneg _)) (fun r => ?_) hd1
    rw [one_mul, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN r 0]) (sq_nonneg _)
  obtain ⟨sVδ', nVδ'⟩ := von_bound h01 hre hVee.even hVL hCf0 hCf (W := fun _ => (1 : ℝ))
    (fun _ => one_pos) (fun _ _ => rfl) hcδ
  have sVδ : Summable fun p => totWeight 0 p * ‖vonOp Vee (a - b) p‖ ^ 2 :=
    sVδ'.congr fun p => by rw [ne_totWeight_zero]
  have nVδ : totNormSq 0 (fun p => ‖vonOp Vee (a - b) p‖) ≤ Cf * e := by
    have e1 : totNormSq 0 (fun p => ‖vonOp Vee (a - b) p‖)
        = ∑' r, (1 : ℝ) * ‖vonOp Vee (a - b) r‖ ^ 2 :=
      tsum_congr fun p => by rw [ne_totWeight_zero]
    rw [e1]
    refine nVδ'.trans (mul_le_mul_of_nonneg_left ?_ hCf0)
    refine Summable.tsum_le_tsum (fun r => ?_) hcδ hd1
    rw [one_mul, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [kSq_le_kSqN r 0]) (sq_nonneg _)
  obtain ⟨s1a, n1a, s2a, n2a, -, -⟩ := qb_summable_parts ha
  obtain ⟨s1b, n1b, s2b, n2b, -, -⟩ := qb_summable_parts hb
  obtain ⟨sVa, nVa⟩ := qb_vonOp_weight h01 hre hVee.even hVL hCf0 hCf ha
  obtain ⟨sVb, nVb⟩ := qb_vonOp_weight h01 hre hVee.even hVL hCf0 hCf hb
  have pz : ∀ p, (0 : ℝ) ≤ ‖(a - b) p‖ := fun _ => norm_nonneg _
  obtain ⟨-, r1s, r1b⟩ := h02 _ _ pz (fun _ => norm_nonneg _) s1δ sVa
  obtain ⟨-, r2s, r2b⟩ := h02 _ _ (fun _ => by positivity) (fun _ => norm_nonneg _) s2δ sVa
  obtain ⟨-, r3s, r3b⟩ := h02 _ _ (fun _ => norm_nonneg _) (fun _ => by positivity) sVδ s2a
  obtain ⟨-, r4s, r4b⟩ := h20 _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) s1b sVδ
  obtain ⟨-, r5s, r5b⟩ := h20 _ _ (fun _ => by positivity) (fun _ => norm_nonneg _) s2b sVδ
  obtain ⟨-, r6s, r6b⟩ := h20 _ _ (fun _ => norm_nonneg _) (fun _ => by positivity) sVb s2δ
  obtain ⟨R1, hR1⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖(a - b) p‖)
      (fun p => ‖vonOp Vee a p‖) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖(a - b) p‖)
      (fun p => ‖vonOp Vee a p‖) := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖vonOp Vee (a - b) p‖)
      (fun p => √(kSq (p 0)) * ‖a p‖) := ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖b p‖)
      (fun p => ‖vonOp Vee (a - b) p‖) := ⟨_, rfl⟩
  obtain ⟨R5, hR5⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => √(kSq (p 0)) * ‖b p‖)
      (fun p => ‖vonOp Vee (a - b) p‖) := ⟨_, rfl⟩
  obtain ⟨R6, hR6⟩ : ∃ R : Mom D → ℝ, R = rhoAbs (fun p => ‖vonOp Vee b p‖)
      (fun p => √(kSq (p 0)) * ‖(a - b) p‖) := ⟨_, rfl⟩
  rw [← hR1] at r1s r1b
  rw [← hR2] at r2s r2b
  rw [← hR3] at r3s r3b
  rw [← hR4] at r4s r4b
  rw [← hR5] at r5s r5b
  rw [← hR6] at r6s r6b
  have hRn : ∀ m, 0 ≤ R1 m ∧ 0 ≤ R2 m ∧ 0 ≤ R3 m ∧ 0 ≤ R4 m ∧ 0 ≤ R5 m ∧ 0 ≤ R6 m := by
    intro m
    rw [hR1, hR2, hR3, hR4, hR5, hR6]
    exact ⟨ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => by positivity) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => by positivity) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => by positivity) (fun _ => norm_nonneg _) m,
      ne_rhoAbs_nonneg (fun _ => norm_nonneg _) (fun _ => by positivity) m⟩
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2
      ≤ 6 * (R1 m ^ 2 + R2 m ^ 2 + R3 m ^ 2 + R4 m ^ 2 + R5 m ^ 2 + R6 m ^ 2) := by
    intro m
    obtain ⟨y1, k1⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hd ha m
    obtain ⟨y2, k2⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hb hd m
    obtain ⟨y3, -⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD ha ha m
    obtain ⟨y4, -⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hb ha m
    obtain ⟨y5, -⟩ := ne_qVee_pt h01 hre hVee.even hVL hCf0 hCf hD hb hb m
    rw [← hR1, ← hR2, ← hR3] at k1
    rw [← hR4, ← hR5, ← hR6] at k2
    have e1 := qVee_sub_left Vee m y3 y4
    have e2 := qVee_sub_right h01 hVL m ha hb y4 y5
    have hsplit : qVee Vee a a m - qVee Vee b b m
        = qVee Vee (a - b) a m + qVee Vee b (a - b) m := by
      rw [e1, e2]; ring
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hRn m
    have hk := kSq_nonneg m
    have hsq := ne_sqrt_le_one_add hk
    have hs0 := Real.sqrt_nonneg (kSq m)
    have h := ne_dual_le_sq (X := fun m => qVee Vee a a m - qVee Vee b b m)
      (S := fun m => R1 m + R2 m + R3 m + R4 m + R5 m + R6 m) m (by
        show ‖qVee Vee a a m - qVee Vee b b m‖
          ≤ (1 + kSq m) * (R1 m + R2 m + R3 m + R4 m + R5 m + R6 m)
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        have a1 : kSq m * R1 m ≤ (1 + kSq m) * R1 m :=
          mul_le_mul_of_nonneg_right (by linarith) n1
        have a2 : √(kSq m) * R2 m ≤ (1 + kSq m) * R2 m := mul_le_mul_of_nonneg_right hsq n2
        have a3 : √(kSq m) * R3 m ≤ (1 + kSq m) * R3 m := mul_le_mul_of_nonneg_right hsq n3
        have a4 : kSq m * R4 m ≤ (1 + kSq m) * R4 m :=
          mul_le_mul_of_nonneg_right (by linarith) n4
        have a5 : √(kSq m) * R5 m ≤ (1 + kSq m) * R5 m := mul_le_mul_of_nonneg_right hsq n5
        have a6 : √(kSq m) * R6 m ≤ (1 + kSq m) * R6 m := mul_le_mul_of_nonneg_right hsq n6
        have ex : (1 + kSq m) * (R1 m + R2 m + R3 m + R4 m + R5 m + R6 m)
            = (1 + kSq m) * R1 m + (1 + kSq m) * R2 m + (1 + kSq m) * R3 m
              + (1 + kSq m) * R4 m + (1 + kSq m) * R5 m + (1 + kSq m) * R6 m := by ring
        rw [ex]
        linarith)
    exact h.trans (ne_sq_sum6 _ _ _ _ _ _)
  have hG : Summable fun m =>
      6 * (R1 m ^ 2 + R2 m ^ 2 + R3 m ^ 2 + R4 m ^ 2 + R5 m ^ 2 + R6 m ^ 2) :=
    (((((r1s.add r2s).add r3s).add r4s).add r5s).add r6s).mul_left 6
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (sq_nonneg _)) hpt hG
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hG).trans ?_⟩
  rw [tsum_mul_left, (((((r1s.add r2s).add r3s).add r4s).add r5s)).tsum_add r6s,
    ((((r1s.add r2s).add r3s).add r4s)).tsum_add r5s, (((r1s.add r2s).add r3s)).tsum_add r4s,
    ((r1s.add r2s)).tsum_add r3s, r1s.tsum_add r2s]
  have t0 : ∀ g : (Fin N → Mom D) → ℝ, 0 ≤ totNormSq 0 g := fun g =>
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 0 p) (sq_nonneg _)
  have t2 : ∀ g : (Fin N → Mom D) → ℝ, 0 ≤ totNormSq 2 g := fun g =>
    tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg 2 p) (sq_nonneg _)
  set X := normH12Sq a + normH12Sq b with hX
  have key : ∀ C Y : ℝ, 0 ≤ C → C ≤ C02 + C20 → 0 ≤ Y → Y ≤ X →
      2 * Cf * C * e * Y ≤ 2 * Cf * (C02 + C20) * e * X := by
    intro C Y hC hC' hY hY'
    have h1 : 2 * Cf * C * e ≤ 2 * Cf * (C02 + C20) * e := by gcongr
    exact mul_le_mul h1 hY' hY (by positivity)
  have b1 : ∑' m, R1 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n1δ hC02) nVa (t2 _) (by positivity)
    refine r1b.trans (this.trans ?_)
    calc C02 * e * (2 * Cf * normH12Sq a) = 2 * Cf * C02 * e * normH12Sq a := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b2 : ∑' m, R2 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n2δ hC02) nVa (t2 _) (by positivity)
    refine r2b.trans (this.trans ?_)
    calc C02 * e * (2 * Cf * normH12Sq a) = 2 * Cf * C02 * e * normH12Sq a := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b3 : ∑' m, R3 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left nVδ hC02) n2a (t2 _) (by positivity)
    refine r3b.trans (this.trans ?_)
    calc C02 * (Cf * e) * (2 * normH12Sq a) = 2 * Cf * C02 * e * normH12Sq a := by ring
      _ ≤ _ := key _ _ hC02 (by linarith) hA (by linarith)
  have b4 : ∑' m, R4 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n1b hC20) nVδ (t0 _) (by positivity)
    refine r4b.trans (this.trans ?_)
    calc C20 * (2 * normH12Sq b) * (Cf * e) = 2 * Cf * C20 * e * normH12Sq b := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have b5 : ∑' m, R5 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left n2b hC20) nVδ (t0 _) (by positivity)
    refine r5b.trans (this.trans ?_)
    calc C20 * (2 * normH12Sq b) * (Cf * e) = 2 * Cf * C20 * e * normH12Sq b := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have b6 : ∑' m, R6 m ^ 2 ≤ 2 * Cf * (C02 + C20) * e * X := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left nVb hC20) n2δ (t0 _) (by positivity)
    refine r6b.trans (this.trans ?_)
    calc C20 * (2 * Cf * normH12Sq b) * e = 2 * Cf * C20 * e * normH12Sq b := by ring
      _ ≤ _ := key _ _ hC20 (by linarith) hB (by linarith)
  have hfin : 72 * Cf * (C02 + C20) * e * X = 6 * (6 * (2 * Cf * (C02 + C20) * e * X)) := by
    ring
  rw [hfin]
  linarith

/-- **`Q` in `H⁻²`**: `‖Q_a - Q_b‖²_{H⁻²} ≤ C ‖a - b‖²_{H¹} (‖a‖²_{H¹₂} + ‖b‖²_{H¹₂})`. -/
theorem ne_qPsi_dual (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ C ≥ 0, ∀ a b : Wf N D, MemH12 a → MemH12 b →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi Vee a m - qPsi Vee b m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi Vee a m - qPsi Vee b m‖ ^ 2
        ≤ C * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
  obtain ⟨CK, hCK, hK⟩ := ne_qKin_dual (N := N) hD
  obtain ⟨CV, hCV, hV⟩ : ∃ CV ≥ 0, (1 : Fin N) ≠ 0 → ∀ a b : Wf N D, MemH12 a → MemH12 b →
      Summable (fun m => ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2) ∧
      ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2
        ≤ CV * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
    by_cases h01 : (1 : Fin N) = 0
    · exact ⟨0, le_rfl, fun h => absurd h01 h⟩
    · obtain ⟨CV, hCV, hb⟩ := ne_qVee_dual hD hVee h01
      exact ⟨CV, hCV, fun _ => hb⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℂ, c = -4 * (N : ℂ) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℂ, c = -2 * (N : ℂ) * ((N : ℂ) - 1) := ⟨_, rfl⟩
  refine ⟨2 * ‖c1‖ ^ 2 * CK + 2 * ‖c2‖ ^ 2 * CV, by positivity, fun a b ha hb => ?_⟩
  set e := normHsSqN 1 (a - b)
  set X := normH12Sq a + normH12Sq b
  have he : 0 ≤ e := ne_normHsSqN_nonneg 1 (a - b)
  have hX : 0 ≤ X := add_nonneg (normH12Sq_nonneg' ha) (normH12Sq_nonneg' hb)
  obtain ⟨sK, bK⟩ := hK a b ha hb
  have hWpart : Summable (fun m => ‖c2‖ ^ 2
        * (((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2)) ∧
      ∑' m, ‖c2‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2)
        ≤ ‖c2‖ ^ 2 * (CV * e * X) := by
    by_cases h01 : (1 : Fin N) = 0
    · have h0 : c2 = 0 := by
        rw [hc2, qb_eq_one_of_one_eq_zero h01]
        simp
      simp [h0]
    · obtain ⟨sW, bW⟩ := hV h01 a b ha hb
      exact ⟨sW.mul_left _, by
        rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left bW (sq_nonneg _)⟩
  have hpt : ∀ m, ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi Vee a m - qPsi Vee b m‖ ^ 2
      ≤ 2 * (‖c1‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖qKin a a m - qKin b b m‖ ^ 2))
        + 2 * (‖c2‖ ^ 2 * (((1 + kSq m) ^ 2)⁻¹ * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2)) := by
    intro m
    have hsplit : qPsi Vee a m - qPsi Vee b m
        = c1 * (qKin a a m - qKin b b m) + c2 * (qVee Vee a a m - qVee Vee b b m) := by
      rw [qPsi_eq_qKin_qVee, qPsi_eq_qKin_qVee]
      rw [hc1, hc2]
      ring
    have h := norm_add_sq_le (c1 * (qKin a a m - qKin b b m))
      (c2 * (qVee Vee a a m - qVee Vee b b m))
    rw [norm_mul, norm_mul, mul_pow, mul_pow] at h
    rw [hsplit]
    have hw : 0 ≤ ((1 + kSq m) ^ 2)⁻¹ := by have := bracket_pos m; positivity
    calc ((1 + kSq m) ^ 2)⁻¹ * ‖c1 * (qKin a a m - qKin b b m)
          + c2 * (qVee Vee a a m - qVee Vee b b m)‖ ^ 2
        ≤ ((1 + kSq m) ^ 2)⁻¹ * (2 * (‖c1‖ ^ 2 * ‖qKin a a m - qKin b b m‖ ^ 2)
          + 2 * (‖c2‖ ^ 2 * ‖qVee Vee a a m - qVee Vee b b m‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h hw
      _ = _ := by ring
  have hG := ((sK.mul_left (‖c1‖ ^ 2)).mul_left 2).add (hWpart.1.mul_left 2)
  have hs := Summable.of_nonneg_of_le (fun m => mul_nonneg (by
    have := bracket_pos m; positivity) (sq_nonneg _)) hpt hG
  refine ⟨hs, (Summable.tsum_le_tsum hpt hs hG).trans ?_⟩
  rw [((sK.mul_left (‖c1‖ ^ 2)).mul_left 2).tsum_add (hWpart.1.mul_left 2), tsum_mul_left,
    tsum_mul_left, tsum_mul_left]
  have h1 := mul_le_mul_of_nonneg_left bK (sq_nonneg ‖c1‖)
  have h2 := hWpart.2
  have : 2 * (‖c1‖ ^ 2 * (CK * e * X)) + 2 * (‖c2‖ ^ 2 * (CV * e * X))
      = (2 * ‖c1‖ ^ 2 * CK + 2 * ‖c2‖ ^ 2 * CV) * e * X := by ring
  linarith

end QDualMain

/-! ## The Lipschitz bound -/

section Lip

variable [NeZero N]

theorem ne_kAct_sub_right {ρ f g : Fn D} (hρ : MemHs 1 ρ) (hf : MemHs 0 f) (hg : MemHs 0 g) :
    kAct ρ (f - g) = kAct ρ f - kAct ρ g := by
  funext m
  simp only [kAct, Pi.sub_apply]
  rw [← (summable_kAct hρ hf m).tsum_sub (summable_kAct hρ hg m)]
  exact tsum_congr fun q => by ring

/-- **Lemma 3.5 (3.3) at `s = 0`**, in a weaker form sufficient for Lemma 3.11: for the data of
Theorem 2.6, two nonlinear potentials at the same time satisfy
`‖V_a - V_b‖²₂ ≤ C ‖a - b‖²_{H¹} (‖a‖²_{H¹₂} + ‖b‖²_{H¹₂})`, uniformly in `t ∈ [0,T]`. -/
theorem DensityData.ne_vpsi_lip (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {fermionic : Bool} {Ψ₀ : Wf N D} {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ (a b : Wf N D) (V V' : Fn D), MemH12 a → MemH12 b →
      IsVPsi Vee ρ ρ'' t a V → IsVPsi Vee ρ ρ'' t b V' →
      normL2Sq (V - V') ≤ C * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
  obtain ⟨Ci, hCi, hinv⟩ := hdata.invert_K_exists hD
  obtain ⟨CQ, hCQ, hQ⟩ := ne_qPsi_dual (N := N) hD hVee
  obtain ⟨C4, -, hl1⟩ := ke_l1_le_H4 (D := D) hD
  refine ⟨Ci * CQ, by positivity, fun t ht a b V V' ha hb hV hV' => ?_⟩
  have hρ4 : MemHs 4 (ρ t) := hdata.mem_D.1.1 t ht
  have hρ1 : MemHs 1 (ρ t) := memHs_mono (by norm_num) hρ4
  have hρs := (hl1 _ hρ4).1
  have hreal := hdata.real t ht
  have hu : MemHs 2 (V - V') := hV.1.sub hV'.1
  have hu0 : (V - V') 0 = 0 := by simp [hV.2.1, hV'.2.1]
  have hKu : ∀ m, kAct (ρ t) (V - V') m = (qPsi Vee a m - qPsi Vee b m) / 2 := by
    intro m
    rw [ne_kAct_sub_right hρ1 (memHs_mono (Nat.zero_le _) hV.1)
      (memHs_mono (Nat.zero_le _) hV'.1)]
    have h1 := hV.2.2 m
    have h2 := hV'.2.2 m
    simp only [Pi.sub_apply]
    linear_combination (h1 - h2) / 2
  obtain ⟨w, hw2, -, hKw, hwb, -⟩ := hinv t ht (V - V') hu.memL2 hu0
  obtain ⟨-, hdual⟩ := ne_dual_bound hρs hreal hu hw2 hKw hCi hwb
  obtain ⟨-, hQb⟩ := hQ a b ha hb
  have heq : ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖kAct (ρ t) (V - V') m‖ ^ 2
      = 1 / 4 * ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi Vee a m - qPsi Vee b m‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [hKu, norm_div, div_pow]
    norm_num
    ring
  rw [heq] at hdual
  have hX0 : 0 ≤ CQ * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) :=
    mul_nonneg (mul_nonneg hCQ (ne_normHsSqN_nonneg 1 _))
      (add_nonneg (normH12Sq_nonneg' ha) (normH12Sq_nonneg' hb))
  calc normL2Sq (V - V')
      ≤ 2 * Ci * (1 / 4 * ∑' m, ((1 + kSq m) ^ 2)⁻¹ * ‖qPsi Vee a m - qPsi Vee b m‖ ^ 2) :=
        hdual
    _ ≤ 2 * Ci * (1 / 4 * (CQ * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b))) := by
        gcongr
    _ ≤ Ci * CQ * normHsSqN 1 (a - b) * (normH12Sq a + normH12Sq b) := by
        nlinarith [mul_nonneg hCi hX0]

end Lip

end DFT.Continuum.Torus.TimeDependent.Density
