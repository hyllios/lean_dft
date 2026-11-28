/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.Core.Chamber
import DFT.Continuum.Line.H1.WeakNec

/-!
# Marginals on the cube

The one-particle marginal `mF F t = ∫ F(t, y) dy` and the pair marginal
`hQ F j t u = ∫ F(t, (u in slot j, z)) dz` of a function on the cube, shared by the measure-potential
and the Neumann developments.

## Main results

* `mF`, `integrable_mF`, `continuous_mF`, `mF_add`, `mF_mul_coord0`;
* `hQ`, `continuous_hQ`, `continuous_hQ_left`, `abs_hQ_le` (bound on the closed cube),
  `abs_hQ_le_of_forall` (global bound);
* `mF_mulG`: `∫ F(t, y) Σ_j g(y_j) dy = Σ_j ∫ g(u) hQ F j t u du`;
* `integral_abs_hQ_sub_le`: `∫ |hQ F j t · - hQ F' j t ·| ≤ ∫ |F - F'|(t, y) dy`;
* `integral_abs_mul_le` (Cauchy–Schwarz on the cube), `mF_abs_sq_sub_le`;
* `fP`: a continuous function as an element of `C([0, 1])`.
-/

namespace DFT.Continuum.Line

open MeasureTheory Set Box SturmLiouville Real Filter Topology

variable {n m : ℕ}

instance isFiniteMeasure_cube' : IsFiniteMeasure (volume.restrict (Cube' m)) :=
  isFiniteMeasure_restrict.2 (by rw [volume_cube']; exact ENNReal.one_ne_top)

/-! ### Continuous functions on `[0, 1]` -/

/-- `f` as a continuous function on `[0, 1]`. -/
noncomputable def fP {f : ℝ → ℝ} (hf : Continuous f) : C01 :=
  ⟨fun t => f t, hf.comp continuous_subtype_val⟩

lemma ext_fP {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iccExt (fP hf) t = f t := by
  simp [SturmLiouville.iccExt, fP, projIcc_of_mem _ ht]

lemma fP_ext (h : C01) : fP (continuous_iccExt h) = h := by
  ext t; simp [fP, SturmLiouville.iccExt]

/-! ### Compactness bounds -/

lemma exists_bound_cubeC {F : Cfg n → ℝ} (hF : Continuous F) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ CubeC n, |F x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ => isCompact_Icc :
    IsCompact (CubeC n)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

lemma mem_cubeC_cons_ins {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    {z : Fin m → ℝ} (hz : z ∈ Cube' m) (j : Fin (m + 1)) :
    (Fin.cons t (Fin.insertNth j u z) : Cfg (m + 1)) ∈ CubeC (m + 1) := by
  intro i _
  refine Fin.cases ?_ (fun i' => ?_) i
  · simpa using ht
  · simp only [Fin.cons_succ]
    rcases Fin.eq_self_or_eq_succAbove j i' with rfl | ⟨l, rfl⟩
    · simpa using hu
    · simp only [Fin.insertNth_apply_succAbove]
      exact Ioo_subset_Icc_self (hz l trivial)

lemma mem_cubeC_cons {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ Cube' (n + 1)) : (Fin.cons t y : Cfg (n + 1)) ∈ CubeC (n + 1) := by
  intro i _
  refine Fin.cases ?_ (fun i' => ?_) i
  · simpa using ht
  · simpa using Ioo_subset_Icc_self (hy i' trivial)

/-! ### The one-particle marginal -/

/-- The marginal `∫ F(t, y) dy`. -/
noncomputable def mF (F : Cfg n → ℝ) (t : ℝ) : ℝ := ∫ y in Cube' n, F (Fin.cons t y)

lemma integrable_mF {F : Cfg n → ℝ} (hF : Integrable F (μN n)) : Integrable (mF F) vol01 :=
  (integrable_cons_prod hF).integral_prod_left

lemma continuous_mF {F : Cfg n → ℝ} (hF : Continuous F) : Continuous (mF F) :=
  continuous_integral_cube' (hF.comp continuous_cons_pair)

lemma integrable_mF_cont {F : Cfg n → ℝ} (hF : Continuous F) (t : ℝ) :
    IntegrableOn (fun y : Fin n → ℝ => F (Fin.cons t y)) (Cube' n) :=
  integrableOn_cube' (by fun_prop)

lemma mF_add {F G : Cfg n → ℝ} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    mF (fun x => F x + G x) t = mF F t + mF G t :=
  integral_add (integrable_mF_cont hF t) (integrable_mF_cont hG t)

lemma mF_mul_coord0 (F : Cfg n → ℝ) (a : ℝ → ℝ) (t : ℝ) :
    mF (fun x => F x * a (x 0)) t = a t * mF F t := by
  simp only [mF, Fin.cons_zero]
  rw [integral_mul_const, mul_comm]

/-! ### The pair marginal -/

/-- `hQ F j t u = ∫ F(t, (u in slot j, z)) dz`. -/
noncomputable def hQ (F : Cfg (m + 1) → ℝ) (j : Fin (m + 1)) (t u : ℝ) : ℝ :=
  ∫ z in Cube' m, F (Fin.cons t (Fin.insertNth j u z))

lemma continuous_hQ {F : Cfg (m + 1) → ℝ} (hF : Continuous F) (j : Fin (m + 1)) :
    Continuous fun p : ℝ × ℝ => hQ F j p.1 p.2 := by
  have hae : Cube' m =ᵐ[volume] Icc (0 : Fin m → ℝ) 1 :=
    Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin m => (volume : Measure ℝ)) (f := 0) (g := 1)
  have e : ∀ p : ℝ × ℝ, hQ F j p.1 p.2 =
      ∫ z in Icc (0 : Fin m → ℝ) 1, F (Fin.cons p.1 (Fin.insertNth j p.2 z)) :=
    fun p => setIntegral_congr_set hae
  simp only [e]
  exact continuous_parametric_integral_of_continuous
    (f := fun (p : ℝ × ℝ) (z : Fin m → ℝ) => F (Fin.cons p.1 (Fin.insertNth j p.2 z)))
    (by fun_prop) isCompact_Icc

lemma continuous_hQ_left {F : Cfg (m + 1) → ℝ} (hF : Continuous F) (j : Fin (m + 1)) (u : ℝ) :
    Continuous fun t => hQ F j t u :=
  (continuous_hQ hF j).comp (Continuous.prodMk continuous_id continuous_const)

lemma abs_hQ_le {F : Cfg (m + 1) → ℝ} {C : ℝ} (hC : ∀ x ∈ CubeC (m + 1), |F x| ≤ C)
    (j : Fin (m + 1)) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |hQ F j t u| ≤ C := by
  rw [hQ, ← Real.norm_eq_abs]
  calc ‖∫ z in Cube' m, F (Fin.cons t (Fin.insertNth j u z))‖
      ≤ C * (volume.restrict (Cube' m)).real univ :=
        norm_integral_le_of_norm_le_const ((ae_restrict_mem (MeasurableSet.univ_pi
          fun _ => measurableSet_Ioo)).mono fun z hz => by
            rw [Real.norm_eq_abs]; exact hC _ (mem_cubeC_cons_ins ht hu hz j))
    _ = C := by simp [measureReal_def, volume_cube']

lemma abs_hQ_le_of_forall {F : Cfg (m + 1) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (j : Fin (m + 1)) (t u : ℝ) : |hQ F j t u| ≤ C := by
  rw [hQ, ← Real.norm_eq_abs]
  calc ‖∫ z in Cube' m, F (Fin.cons t (Fin.insertNth j u z))‖
      ≤ C * (volume.restrict (Cube' m)).real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hC _)
    _ = C := by simp [measureReal_def, volume_cube']

/-- Continuous functions are integrable on `Cube' m × (0, 1)`. -/
lemma integrable_cube'_Ioo {F : (Fin m → ℝ) × ℝ → ℝ} (hF : Continuous F) :
    Integrable F ((volume.restrict (Cube' m)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact ((isCompact_univ_pi fun _ => isCompact_Icc).prod
    isCompact_Icc)).mono_set (prod_mono (pi_mono fun _ _ => Ioo_subset_Icc_self)
      Ioo_subset_Icc_self)

/-- **The pair term in coordinates**: `∫ F(t, y) Σ_j g(y_j) dy = Σ_j ∫ g(u) hQ F j t u du`. -/
lemma mF_mulG {F : Cfg (m + 1) → ℝ} (hF : Continuous F) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) : mF (fun x => F x * ∑ j : Fin (m + 1), g (x j.succ)) t =
      ∑ j : Fin (m + 1), ∫ u, g u * hQ F j t u ∂vol01 := by
  rw [mF]
  simp only [Fin.cons_succ]
  have hint : ∀ j : Fin (m + 1), IntegrableOn (fun y : Fin (m + 1) → ℝ =>
      F (Fin.cons t y) * g (y j)) (Cube' (m + 1)) := fun j =>
    integrableOn_cube' (by fun_prop)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : Continuous fun y : Cfg m => F (Fin.cons t y) * g (y j) := by fun_prop
  change ∫ y, F (Fin.cons t y) * g (y j) ∂μN m = _
  rw [integral_cube_insertNth hc j]
  simp only [Fin.insertNth_apply_same]
  have hFi := integrable_cube'_Ioo (m := m) (F := Function.uncurry fun (z : Fin m → ℝ) (u : ℝ) =>
    F (Fin.cons t (Fin.insertNth j u z)) * g u) (by fun_prop)
  rw [integral_integral_swap hFi]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [hQ, ← integral_const_mul]
  congr 1; funext z; ring

/-- `∫ |hQ F j t · - hQ F' j t ·| ≤ ∫ |F - F'|(t, y) dy`. -/
lemma integral_abs_hQ_sub_le {F F' : Cfg (m + 1) → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (j : Fin (m + 1)) (t : ℝ) :
    ∫ u, |hQ F j t u - hQ F' j t u| ∂vol01 ≤
      ∫ y in Cube' (m + 1), |F (Fin.cons t y) - F' (Fin.cons t y)| := by
  have hpt : ∀ u, |hQ F j t u - hQ F' j t u| ≤
      ∫ z in Cube' m, |F (Fin.cons t (Fin.insertNth j u z)) -
        F' (Fin.cons t (Fin.insertNth j u z))| := fun u => by
    rw [hQ, hQ, ← integral_sub (integrableOn_cube' (by fun_prop))
      (integrableOn_cube' (by fun_prop))]
    exact abs_integral_le_integral_abs
  have hc : Continuous fun y : Cfg m => |F (Fin.cons t y) - F' (Fin.cons t y)| := by fun_prop
  have hFi := integrable_cube'_Ioo (m := m) (F := Function.uncurry fun (z : Fin m → ℝ) (u : ℝ) =>
    |F (Fin.cons t (Fin.insertNth j u z)) - F' (Fin.cons t (Fin.insertNth j u z))|) (by fun_prop)
  have hR : ∫ y in Cube' (m + 1), |F (Fin.cons t y) - F' (Fin.cons t y)| =
      ∫ u in Ioo (0 : ℝ) 1, ∫ z in Cube' m, |F (Fin.cons t (Fin.insertNth j u z)) -
        F' (Fin.cons t (Fin.insertNth j u z))| := by
    change ∫ y, |F (Fin.cons t y) - F' (Fin.cons t y)| ∂μN m = _
    rw [integral_cube_insertNth hc j, integral_integral_swap hFi]
  rw [hR]
  have hi1 : Integrable (fun u => |hQ F j t u - hQ F' j t u|) vol01 :=
    SturmLiouville.integrable_of_continuous (((continuous_hQ hF j).comp
      (Continuous.prodMk continuous_const continuous_id)).sub ((continuous_hQ hF' j).comp
        (Continuous.prodMk continuous_const continuous_id))).abs
  exact integral_mono hi1 hFi.integral_prod_right hpt

/-! ### Cauchy–Schwarz on the cube -/

/-- If `K ≤ ε A + B / ε` for all `ε > 0` (`A, B ≥ 0`), then `K ≤ 2 √(A B)`. -/
lemma le_two_sqrt_of_forall {K A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε > 0, K ≤ ε * A + B / ε) : K ≤ 2 * √(A * B) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · -- `A = 0`: `K ≤ B / ε` for all `ε`
    rw [← hA0, zero_mul, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have := h ((B + 1) / δ) (by positivity)
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div] at this
    have hlt : B * δ / (B + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · rw [← hB0, mul_zero, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have := h (δ / (A + 1)) (by positivity)
    rw [← hB0, zero_div, add_zero] at this
    have hlt : δ / (A + 1) * A < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · set ε := √(B / A)
    have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
    have h1 := h ε hε
    have e1 : ε * A = √(A * B) := by
      simp only [ε]
      rw [← Real.sqrt_sq hApos.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hApos.le]
      congr 1; field_simp
    have e2 : B / ε = √(A * B) := by
      rw [div_eq_iff hε.ne', ← e1]
      simp only [ε]
      rw [mul_comm (√(B / A)) A, mul_assoc, Real.mul_self_sqrt (by positivity)]
      field_simp
    linarith

/-- **Cauchy–Schwarz on the cube of the other particles.** -/
lemma integral_abs_mul_le {a b : (Fin n → ℝ) → ℝ} (ha : Continuous a) (hb : Continuous b) :
    ∫ y in Cube' n, |a y * b y| ≤ √((∫ y in Cube' n, a y ^ 2) * ∫ y in Cube' n, b y ^ 2) := by
  have hA : 0 ≤ ∫ y in Cube' n, a y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ y in Cube' n, b y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := le_two_sqrt_of_forall (K := 2 * ∫ y in Cube' n, |a y * b y|) hA hB fun ε hε => by
    have i1 : IntegrableOn (fun y => |a y * b y|) (Cube' n) := integrableOn_cube' (by fun_prop)
    have i2 : IntegrableOn (fun y => a y ^ 2) (Cube' n) := integrableOn_cube' (by fun_prop)
    have i3 : IntegrableOn (fun y => b y ^ 2) (Cube' n) := integrableOn_cube' (by fun_prop)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add (i2.const_mul ε) (i3.div_const ε)]
    refine integral_mono (i1.const_mul 2) ((i2.const_mul ε).add (i3.div_const ε)) fun y => ?_
    have h := sq_nonneg (ε * |a y| - |b y|)
    rw [abs_mul]
    have e : ε * a y ^ 2 + b y ^ 2 / ε - 2 * (|a y| * |b y|) =
        (ε * |a y| - |b y|) ^ 2 / ε := by
      field_simp; rw [← sq_abs (a y), ← sq_abs (b y)]; ring
    have : 0 ≤ (ε * |a y| - |b y|) ^ 2 / ε := by positivity
    linarith
  linarith

/-- `∫ |X² - Y²|(t, y) dy ≤ √(mF (X - Y)² · mF (X + Y)²)`. -/
lemma mF_abs_sq_sub_le {X Y : Cfg (m + 1) → ℝ} (hX : Continuous X) (hY : Continuous Y) (t : ℝ) :
    mF (fun x => |X x * X x - Y x * Y x|) t ≤
      √(mF (fun x => (X x - Y x) * (X x - Y x)) t * mF (fun x => (X x + Y x) * (X x + Y x)) t) := by
  have h := integral_abs_mul_le (n := m + 1) (a := fun y => X (Fin.cons t y) - Y (Fin.cons t y))
    (b := fun y => X (Fin.cons t y) + Y (Fin.cons t y)) (by fun_prop) (by fun_prop)
  calc mF (fun x => |X x * X x - Y x * Y x|) t
      = ∫ y in Cube' (m + 1), |(X (Fin.cons t y) - Y (Fin.cons t y)) *
          (X (Fin.cons t y) + Y (Fin.cons t y))| := by
        simp only [mF]; congr 1; funext y; ring_nf
    _ ≤ _ := h
    _ = _ := by
        simp only [mF]
        congr 2
        · congr 1; funext y; ring
        · congr 1; funext y; ring

end DFT.Continuum.Line
