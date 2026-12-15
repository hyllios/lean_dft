/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.General.SpinGradient
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Countably many spin orbitals

## Main results

* `seriesGradient` controls the square root of the spin matrix for countably many
  H¹ orbitals with summable mass and kinetic energy.

Roadmap P1 approved by Miguel on 2026-12-15.
-/

noncomputable section

namespace DFT.Continuum.General.Spin

open MeasureTheory Filter
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

local notation "μd" => (volume : Measure (Fin d → ℝ))

/-- The orbital index is countable. -/
abbrev Orbitals := lp (fun _ : ℕ => ℂ) 2

/-- Scalar wavefunctions in dimension d. -/
abbrev Orbital (d : ℕ) := Lp ℂ 2 (volume : Measure (Fin d → ℝ))

private def row (u : ℕ → Orbital d) (x : Fin d → ℝ) : Orbitals :=
  ∑' n, lp.single 2 n (u n x)

private lemma row_meas (u : ℕ → Orbital d) : AEStronglyMeasurable (row u) := by
  apply AEStronglyMeasurable.tsum
  intro n
  exact (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n).continuous.comp_aestronglyMeasurable
    (Lp.stronglyMeasurable (u n)).aestronglyMeasurable

private lemma norm_integral (u : Orbital d) : (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x := u), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma row_ae (u : ℕ → Orbital d) (hu : Summable fun n => ‖u n‖ ^ 2) :
    ∀ᵐ x ∂volume, ∀ n, row u x n = u n x := by
  let f (n : ℕ) (x : Fin d → ℝ) := ‖u n x‖ ^ 2
  have hi (n) : Integrable (f n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u n))).1 (Lp.memLp _)
  have he (n) : eLpNorm (f n) 1 volume = ENNReal.ofReal (‖u n‖ ^ 2) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hi n).1, ← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp [f, Real.norm_of_nonneg (sq_nonneg _), norm_integral]
  have hs : ∑' n, eLpNorm (f n) 1 volume ≠ ⊤ := by
    simp_rw [he]
    exact hu.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hs] with x hx
  have hm : Memℓp (fun n => u n x) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    simpa [f, Real.norm_of_nonneg (sq_nonneg _)] using hx
  let v : Orbitals := ⟨_, hm⟩
  have heq : row u x = v := (lp.hasSum_single (by norm_num) v).tsum_eq
  rw [heq]
  exact fun _ => rfl

private lemma orbitals_norm (v : Orbitals) : ‖v‖ ^ 2 = ∑' n, ‖v n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v

private lemma sum_norm (u : ℕ → Orbital d) (hu : Summable fun n => ‖u n‖ ^ 2) :
    (∫ x, ∑' n, ‖u n x‖ ^ 2) = ∑' n, ‖u n‖ ^ 2 := by
  rw [← integral_tsum_of_summable_integral_norm (F := fun n x => ‖u n x‖ ^ 2)]
  · simp_rw [norm_integral]
  · intro n
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u n))).1 (Lp.memLp _)
  · simpa [Real.norm_of_nonneg (sq_nonneg _), norm_integral] using hu

private lemma row_energy (u : ℕ → Orbital d) (hu : Summable fun n => ‖u n‖ ^ 2)
    (F : (Fin d → ℝ) → Orbitals) (hF : ∀ᵐ x ∂volume, ∀ n, F x n = u n x) :
    Integrable (fun x => ‖F x‖ ^ 2) ∧ (∫ x, ‖F x‖ ^ 2) = ∑' n, ‖u n‖ ^ 2 := by
  have he : (∫ x, ‖F x‖ ^ 2) = ∑' n, ‖u n‖ ^ 2 := by
    refine (integral_congr_ae ?_).trans (sum_norm u hu)
    filter_upwards [hF] with x hx
    rw [orbitals_norm]
    exact tsum_congr fun n => by rw [hx]
  refine ⟨?_, he⟩
  by_cases hz : ∀ n, u n = 0
  · have h : (fun x => ‖F x‖ ^ 2) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
      filter_upwards [hF] with x hx
      have hh : F x = 0 := by
        ext n
        simp [hx, hz]
      simp [hh]
    exact (integrable_congr h).2 (integrable_zero _ _ _)
  · push Not at hz
    obtain ⟨n, hn⟩ := hz
    exact Integrable.of_integral_ne_zero
      (he ▸ (hu.tsum_pos (fun _ => sq_nonneg _) n
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).ne')

private def assemble (u : Fin 2 → ℕ → Orbital d) (x : Fin d → ℝ) : Spinor Orbitals :=
  WithLp.toLp 2 fun i => row (u i) x

private lemma assemble_mem (u : Fin 2 → ℕ → Orbital d)
    (hu : ∀ i, Summable fun n => ‖u i n‖ ^ 2) : MemLp (assemble u) 2 := by
  have hm : AEStronglyMeasurable (assemble u) := by
    let pair (z : Orbitals × Orbitals) : Spinor Orbitals := WithLp.toLp 2 ![z.1, z.2]
    have hc : Continuous pair := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have he : assemble u = fun x => pair (row (u 0) x, row (u 1) x) := by
      funext x
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    rw [he]
    exact hc.comp_aestronglyMeasurable ((row_meas _).prodMk (row_meas _))
  apply (memLp_two_iff_integrable_sq_norm hm).2
  simp_rw [PiLp.norm_sq_eq_of_L2]
  exact integrable_finsetSum _ fun i _ => (row_energy _ (hu i) _ (row_ae _ (hu i))).1

private lemma row_shift (u v : ℕ → Orbital d) (hu : Summable fun n => ‖u n‖ ^ 2)
    (hv : Summable fun n => ‖v n‖ ^ 2) {a : Fin d → ℝ}
    (hd : ∀ n, HasL2DirectionalDerivative a (u n) (v n)) (t : ℝ) :
    Integrable (fun x => ‖row u (x + t • a) - row u x‖ ^ 2) ∧
    (∫ x, ‖row u (x + t • a) - row u x‖ ^ 2) ≤ t ^ 2 * ∑' n, ‖v n‖ ^ 2 := by
  let w (n : ℕ) := Lp.translateL2 (u n) (t • a) - u n
  have hw (n) : ‖w n‖ ^ 2 ≤ t ^ 2 * ‖v n‖ ^ 2 := by
    simpa only [w, mul_pow, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) ((hd n).norm_translate_sub_le t) 2
  have hs : Summable fun n => ‖w n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hw (hv.mul_left _)
  have he : ∀ᵐ x ∂volume, ∀ n, (row u (x + t • a) - row u x) n = w n x := by
    rw [ae_all_iff]
    intro n
    have hm := measurePreserving_add_right μd (t • a)
    filter_upwards [row_ae u hu, hm.quasiMeasurePreserving.ae (row_ae u hu),
      Lp.coeFn_sub (Lp.translateL2 (u n) (t • a)) (u n),
      Lp.coeFn_compMeasurePreserving (u n) hm] with x hx hy hz ht
    change ∀ n, row u (x + t • a) n = u n (x + t • a) at hy
    change (Lp.translateL2 (u n) (t • a)) x = u n (x + t • a) at ht
    change row u (x + t • a) n - row u x n = _
    unfold w
    rw [hy, hx, hz, Pi.sub_apply, ht]
  obtain ⟨hi, hi'⟩ := row_energy w hs (fun x => row u (x + t • a) - row u x) he
  refine ⟨hi, hi'.trans_le ?_⟩
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum hw (hv.mul_left _)

private lemma shift_bound (u v : Fin 2 → ℕ → Orbital d)
    (hu : ∀ i, Summable fun n => ‖u i n‖ ^ 2)
    (hv : ∀ i, Summable fun n => ‖v i n‖ ^ 2) {a : Fin d → ℝ}
    (hd : ∀ i n, HasL2DirectionalDerivative a (u i n) (v i n)) (t : ℝ) :
    let U := (assemble_mem u hu).toLp _
    ‖Lp.translateL2 U (t • a) - U‖ ^ 2 ≤ t ^ 2 * ∑ i, ∑' n, ‖v i n‖ ^ 2 := by
  intro U
  rw [Lp.norm_translate_sub_sq U (MemLp.coeFn_toLp _)]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  have h (i) := row_shift _ _ (hu i) (hv i) (hd i) t
  change (∫ x, ∑ i, ‖row (u i) (x + t • a) - row (u i) x‖ ^ 2) ≤ _
  rw [integral_finsetSum _ (fun i _ => (h i).1), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).2

/-- Spin matrix obtained directly from the occupied orbitals. -/
def seriesMatrix (u : Fin 2 → ℕ → Orbital d) (x : Fin d → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑' n, u i n x * star (u j n x)

private lemma density_series (u : Fin 2 → ℕ → Orbital d)
    (hu : ∀ i, Summable fun n => ‖u i n‖ ^ 2) :
    ∀ᵐ x ∂volume, density (assemble u x) = seriesMatrix u x ∧
      ∀ i j, Summable (fun n => u i n x * star (u j n x)) := by
  filter_upwards [ae_all_iff.2 (fun i => row_ae _ (hu i))] with x hx
  have he (i j : Fin 2) : HasSum (fun n => u i n x * star (u j n x))
      (density (assemble u x) i j) := by
    change HasSum _ (inner ℂ (row (u j) x) (row (u i) x))
    simpa only [RCLike.inner_apply, hx, starRingEnd_apply] using
      lp.hasSum_inner (𝕜 := ℂ) (row (u j) x) (row (u i) x)
  exact ⟨Matrix.ext fun i j => (he i j).tsum_eq.symm, fun i j => (he i j).summable⟩

/-- Countable ensembles from separate orbitals, with occupation weights absorbed into
each amplitude. All sums entering the density and energy are convergent. -/
theorem seriesGradient (u : Fin 2 → ℕ → Orbital d) (v : Fin d → Fin 2 → ℕ → Orbital d)
    (hu : ∀ i, Summable fun n => ‖u i n‖ ^ 2)
    (hv : ∀ j i, Summable fun n => ‖v j i n‖ ^ 2)
    (hd : ∀ j i n, HasL2DirectionalDerivative (Pi.single j 1) (u i n) (v j i n)) :
    ∃ (g : Lp HS 2 μd) (D : Fin d → Lp HS 2 μd),
      (∀ᵐ x ∂volume, (∀ i k, Summable fun n => u i n x * star (u k n x)) ∧
        (seriesMatrix u x).PosSemidef ∧
        ∀ i k, g x (i, k) = CFC.sqrt (seriesMatrix u x) i k) ∧
      (∀ j, HasL2DirectionalDerivative (Pi.single j 1) g (D j)) ∧
      ∀ j, ‖D j‖ ^ 2 ≤ 2 * ∑ i, ∑' n, ‖v j i n‖ ^ 2 := by
  let U := (assemble_mem u hu).toLp _
  let g := root_lipschitz.compLp root_zero U
  let K (j : Fin d) := 2 * ∑ i, ∑' n, ‖v j i n‖ ^ 2
  have hp (j) : 0 ≤ K j := by unfold K; positivity
  have h (j : Fin d) (t : ℝ) :
      ‖Lp.translateL2 g (t • Pi.single j 1) - g‖ ≤ |t| * √(K j) := by
    let a : Fin d → ℝ := t • Pi.single j 1
    refine (Lp.norm_translate_compLp_sub_le U a root_lipschitz root_zero).trans ?_
    change √2 * ‖Lp.translateL2 U a - U‖ ≤ _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hp j),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold K
    rw [mul_left_comm (t ^ 2)]
    exact mul_le_mul_of_nonneg_left (shift_bound u (v j) hu (hv j) (hd j) t) (by norm_num)
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  choose D hD hn using fun j =>
    exists_hasL2DirectionalDerivative_of_translate_le g (Pi.single j 1) (√(K j)) (h j)
  refine ⟨g, D, ?_, hD, fun j => ?_⟩
  · have hU : U =ᵐ[volume] assemble u := MemLp.coeFn_toLp _
    filter_upwards [density_series u hu, root_lipschitz.coeFn_compLp root_zero U,
      hU] with x hx hg hu'
    rw [hg, Function.comp_apply, hu', ← hx.1]
    exact ⟨hx.2, density_posSemidef _, fun _ _ => rfl⟩
  · simpa only [Real.sq_sqrt (hp j)] using pow_le_pow_left₀ (norm_nonneg _) (hn j) 2

end DFT.Continuum.General.Spin
