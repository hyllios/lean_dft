/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.RealH12
import DFT.Continuum.Torus.TDDFT.Regularity
import ForMathlib.Analysis.InnerProductSpace.CompactResolvent
import ForMathlib.Analysis.Normed.WeightedCompact

/-!
# The square root on the full many-body Hilbert space

## Main results

* `full_spectral_sqrt_domain` and `full_spectral_sqrt_norm_sq` identify
  the maximal physical square-root graph and interacting form before
  imposing any exchange restriction.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter Topology
open scoped lp
variable {N D : ℕ} [NeZero N] {Vee : Fn D}
local notation "X" => ℓ²(Fin N → Mom D, ℂ)
variable {ι : Type} (b : HilbertBasis ι ℂ (ℓ²(Fin N → Mom D, ℂ))) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i) ∧ hamAct Vee 0 (b i) = (E i : ℂ) • (b i : Wf N D))
variable (hv : VeeAssumption Vee)

/-- The interacting spectral square root on arbitrary many-body vectors. -/
def HasFullHamiltonianSqrt (K : ℝ) (x y : X) : Prop :=
  ∀ i, b.repr y i = (√(E i + K) : ℂ) * b.repr x i

omit [NeZero N] in
private theorem mem_lp {f : Wf N D} (h : MemL2N f) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [MemL2N] using h

omit [NeZero N] in
private theorem parseval (x : X) : ‖x‖ ^ 2 = ∑' i, ‖b.repr x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)

omit [NeZero N] in
private theorem kernel_inner (x y : X) : inner ℂ x y = innerN x y := by
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

include he hv in
private theorem smooth_form (K : ℝ) (x : X) (hx : MemHsN 2 x) :
    HasSum (fun i => (E i + K) * ‖b.repr x i‖ ^ 2) (rgQf Vee K x) := by
  obtain ⟨_, _, hH⟩ := rg_hamK_bound (N := N) hv K
  let z : X := ⟨hamK Vee K x, mem_lp (hH x hx).1⟩
  have hc i : b.repr z i = ((E i + K : ℝ) : ℂ) * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply, kernel_inner, kernel_inner]
    change innerN (b i) (hamK Vee K x) = _
    rw [rg_hamK_sym hv K (he i).1 hx, hamK, (he i).2, ← add_smul, ← ofReal_add,
      ne_inner_smul_left, Complex.conj_ofReal]
  have hp i : (inner ℂ (b.repr x i) (b.repr z i)).re = (E i + K) * ‖b.repr x i‖ ^ 2 := by
    rw [hc]
    change (inner ℂ (b.repr x i) (((E i + K : ℝ) : ℂ) • b.repr x i)).re = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, re_ofReal_mul]
    norm_cast
  have hi : HasSum (fun i => inner ℂ (b.repr x i) (b.repr z i)) (inner ℂ x z) := by
    rw [← b.repr.inner_map_map x z, lp.inner_eq_tsum]
    exact (lp.summable_inner (b.repr x) (b.repr z)).hasSum
  change HasSum _ (rgQf Vee K x)
  rw [← rg_Q_eq hv K hx, show hamK Vee K x = (z : Wf N D) from rfl, ← kernel_inner]
  exact (hi.mapL Complex.reCLM).congr_fun (fun i => (hp i).symm)

include he hv in
private theorem energy_nonneg (K : ℝ)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (i : ι) :
    0 ≤ E i + K := by
  classical
  have h := (smooth_form b E he hv K (b i) (he i).1).tsum_eq
  have heq : rgQf Vee K (b i) = E i + K := by
    rw [← h]
    rw [tsum_eq_single i]
    · simp [b.repr_self, lp.single_apply]
    · intro j hj
      simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hj]
  rw [← heq]
  exact (ne_normL2SqN_nonneg _).trans (hfloor _ (ne_memHsN_one (he i).1).1)

omit [NeZero N] in
private theorem sqrt_terms {K : ℝ} (hp : ∀ i, 0 ≤ E i + K) {x y : X}
    (hy : HasFullHamiltonianSqrt b E K x y) (i : ι) :
    ‖b.repr y i‖ ^ 2 = (E i + K) * ‖b.repr x i‖ ^ 2 := by
  rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp i)]

omit [NeZero N] in
private theorem projected_coeff (L : ℝ) (x : X) (i : ι) :
    b.repr (b.energyProjection E hf L x) i = if E i ≤ L then b.repr x i else 0 := by
  classical
  rw [b.energyProjection_apply E hf, b.repr_apply_apply]
  by_cases hi : E i ≤ L
  · simp only [hi, ite_true]
    exact b.orthonormal.inner_right_sum _ ((hf L).mem_toFinset.mpr hi)
  · have hm : i ∉ (hf L).toFinset := fun h => hi ((hf L).mem_toFinset.mp h)
    simp [hi, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hm]

omit [NeZero N] in
private theorem cutoff_h2 (L : ℝ) (x : X) (hh : ∀ i, MemHsN 2 (b i)) :
    MemHsN 2 (b.energyProjection E hf L x) := by
  classical
  rw [b.energyProjection_apply E hf]
  have hm {y : X} (hy : MemHsN 2 y) (c : ℂ) : MemHsN 2 (c • y : X) := by
    exact (hy.mul_left (‖c‖ ^ 2)).congr fun p => by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      ring
  generalize (hf L).toFinset = S
  induction S using Finset.induction_on with
  | empty => simp [MemHsN]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact summable_weighted_add (w := fun p => 1 + kSqN p ^ 2) (fun _ => by positivity)
      (hm (hh i) (b.repr x i)) ih

include he hv in
private theorem cutoff_sqrt_norm {K : ℝ} (hp : ∀ i, 0 ≤ E i + K) {x y : X}
    (hy : HasFullHamiltonianSqrt b E K x y) (L : ℝ) :
    rgQf Vee K (b.energyProjection E hf L x) = ‖b.energyProjection E hf L y‖ ^ 2 := by
  let P := b.energyProjection E hf L
  have hP : HasFullHamiltonianSqrt b E K (P x) (P y) := by
    intro i
    simp only [P, projected_coeff]
    split_ifs
    · exact hy i
    · simp
  rw [← (smooth_form b E he hv K (P x) (cutoff_h2 b E hf L x (fun i => (he i).1))).tsum_eq,
    parseval b (P y)]
  exact tsum_congr fun i => (sqrt_terms b E hp hP i).symm

include he hv in
private theorem sqrt_exists (K : ℝ) (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u)
    (x : X) (hx : MemHsN 1 x) : ∃ y : X, HasFullHamiltonianSqrt b E K x y := by
  have hz n : MemHsN 2 (truncN n x) := memHsN_of_finite_support (finite_support_truncN n x) 2
  let z (n : ℕ) : X := ⟨truncN n x, mem_lp (hz n).memL2N⟩
  have hzlim : Tendsto z atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hl : Tendsto (fun n => normL2SqN ((z n - x : X) : Wf N D)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => ne_normL2SqN_nonneg _) (fun n =>
        normL2SqN_le_normHsSqN_one (ne_memHsN_sub (ne_memHsN_one (hz n)).1 hx))
        (tendsto_normHsSqN_truncN_sub hx)
    have hn (u : X) : ‖u‖ ^ 2 = normL2SqN u := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
    simpa only [← hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt
  have hlim i : Tendsto (fun n => b.repr (z n) i) atTop (𝓝 (b.repr x i)) :=
    (((lp.evalCLM ℂ _ 2 i).continuous.comp b.repr.continuous).tendsto x).comp hzlim
  have hq := tendsto_rgQf_truncN hv K hx
  have hw := energy_nonneg b E he hv K hfloor
  have hbd := hq.eventually_le_const (by linarith : rgQf Vee K x < rgQf Vee K x + 1)
  obtain ⟨hm, _⟩ := ForMathlib.summable_and_tsum_le_of_tendsto hw hlim
    (hbd.mono fun n hn => let h := smooth_form b E he hv K (z n) (hz n)
                          And.intro h.summable (h.tsum_eq.le.trans hn))
  let a (i : ι) := (√(E i + K) : ℂ) * b.repr x i
  have ha : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [a, norm_mul, mul_pow, Real.sq_sqrt (hw _)] using hm
  exact ⟨b.repr.symm ⟨a, ha⟩, fun i => by simp [a]⟩

include hf he hv in
private theorem sqrt_bound (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) :
    ∃ C ≥ (0 : ℝ), ∀ (x y : X), HasFullHamiltonianSqrt b E K x y →
      MemHsN 1 x ∧ normHsSqN 1 x ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨K₀, hK₀, hco⟩ := rg_Qf_bounds (N := N) hv
  let C := 2 * (1 + K₀)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have coercive (u : Wf N D) (hu : MemHsN 1 u) : normHsSqN 1 u ≤ C * rgQf Vee K u := by
    have hc := (hco (K + K₀) (by linarith) u hu).1
    rw [rgQf_shift hu (K + K₀) K] at hc
    dsimp only [C]
    nlinarith [mul_le_mul_of_nonneg_left (hfloor u hu) hK₀]
  refine ⟨C, hC, fun x y hy => ?_⟩
  let P := b.energyProjection E hf
  have hp := energy_nonneg b E he hv K hfloor
  have hl p : Tendsto (fun L => P L x p) atTop (𝓝 (x p)) :=
    ((lp.evalCLM ℂ _ 2 p).continuous.tendsto x).comp (b.tendsto_energyProjection E hf x)
  apply ForMathlib.summable_and_tsum_le_of_tendsto (fun p => (by positivity [kSqN_nonneg p])) hl
  refine Eventually.of_forall fun L => ?_
  have hh := (ne_memHsN_one (cutoff_h2 b E hf L x (fun i => (he i).1))).1
  refine ⟨hh, (coercive _ hh).trans ?_⟩
  rw [cutoff_sqrt_norm b E hf he hv hp hy L]
  let := b.finiteDimensional_energySubspace E L (hf L)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((b.energySubspace E L).norm_starProjection_apply_le y) 2) hC

include hf he hv in
/-- The maximal square-root graph domain is precisely the ambient H¹ form domain. -/
theorem full_spectral_sqrt_domain (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (x : X) :
    (∃ y : X, HasFullHamiltonianSqrt b E K x y) ↔ MemHsN 1 x := by
  obtain ⟨C, _, h⟩ := sqrt_bound b E hf he hv K hK hfloor
  exact ⟨fun ⟨y, hy⟩ => (h x y hy).1, sqrt_exists b E he hv K hfloor x⟩

include hf he hv in
/-- The norm of the spectral square root equals the exact quadratic form. -/
theorem full_spectral_sqrt_norm_sq (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (x y : X)
    (hy : HasFullHamiltonianSqrt b E K x y) : ‖y‖ ^ 2 = rgQf Vee K x := by
  obtain ⟨C, _, h⟩ := sqrt_bound b E hf he hv K hK hfloor
  let P := b.energyProjection E hf
  have hP (L : ℝ) : HasFullHamiltonianSqrt b E K (P L x - x) (P L y - y) := by
    intro i
    simp only [P, map_sub, lp.coeFn_sub, Pi.sub_apply, projected_coeff]
    split_ifs
    · simp
    · simp [hy i]
  have lim := b.tendsto_energyProjection E hf y
  have hnorm : Tendsto (fun L => C * ‖P L y - y‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp lim).pow 2).const_mul C
  have heq := rg_Qf_tendsto hv hK
    (Eventually.of_forall fun L => (ne_memHsN_one (cutoff_h2 b E hf L x (fun i => (he i).1))).1)
    (h x y hy).1 (squeeze_zero (fun _ => ne_normHsSqN_nonneg _ _)
      (fun L => (h _ _ (hP L)).2) hnorm)
  exact tendsto_nhds_unique (lim.norm.pow 2) (heq.congr fun L =>
    cutoff_sqrt_norm b E hf he hv (energy_nonneg b E he hv K hfloor) hy L)

end DFT.Continuum.Torus.TDDFT
