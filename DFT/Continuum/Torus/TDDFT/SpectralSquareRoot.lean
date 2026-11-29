/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpectralEnergyDeriv
import DFT.Continuum.Torus.TDDFT.SpectralHamiltonianGraph

/-!
# The physical square root of the interacting sector Hamiltonian

## Main results

* `spectral_sqrt_domain` and `spectral_sqrt_norm_sq` identify the spectral
  square-root domain with H¹ and the squared norm with the Hamiltonian form.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Set Filter Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
local notation3 "S" => ↥(exchangeSector N D fermionic)
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

/-- The spectral graph acts on every coefficient in the interacting Hamiltonian basis. -/
def HasHamiltonianSqrt (K : ℝ) (x y : S) : Prop :=
  ∀ i, b.repr y i = (√(E i + K) : ℂ) * b.repr x i

omit [NeZero N] in
private theorem parseval (x : S) : ‖x‖ ^ 2 = ∑' i, ‖b.repr x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)

omit [NeZero N] in
private theorem kernel_inner (x y : S) : inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

include he hv in
private theorem smooth_form (K : ℝ) (x : S) (hx : MemHsN 2 x.val) :
    HasSum (fun i => (E i + K) * ‖b.repr x i‖ ^ 2) (rgQf Vee K x.val) := by
  obtain ⟨y, hy⟩ := spectral_hamiltonian_image hv x hx
  let z := y + (K : ℂ) • x
  have hz : hamK Vee K x.val = (z.val : Wf N D) := by rw [hamK, hy]; rfl
  have hc i : b.repr z i = ((E i + K : ℝ) : ℂ) * b.repr x i := by
    have h := (spectral_hamiltonian_graph_iff b E he hv x y).1 ⟨hx, hy⟩ i
    simp only [z, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ofReal_add, add_mul, h]
  have hp i : (inner ℂ (b.repr x i) (b.repr z i)).re = (E i + K) * ‖b.repr x i‖ ^ 2 := by
    rw [hc]
    change (inner ℂ (b.repr x i) (((E i + K : ℝ) : ℂ) • b.repr x i)).re = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, re_ofReal_mul]
    norm_cast
  have hi : HasSum (fun i => inner ℂ (b.repr x i) (b.repr z i)) (inner ℂ x z) := by
    rw [← b.repr.inner_map_map x z, lp.inner_eq_tsum]
    exact (lp.summable_inner (b.repr x) (b.repr z)).hasSum
  rw [← rg_Q_eq hv K hx, hz, ← kernel_inner]
  exact (hi.mapL Complex.reCLM).congr_fun (fun i => (hp i).symm)

include he hv in
private theorem energy_nonneg (K : ℝ)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (i : ι) :
    0 ≤ E i + K := by
  classical
  have h := (smooth_form b E he hv K (b i) (he i).1).tsum_eq
  have heq : rgQf Vee K (b i).val = E i + K := by
    rw [← h]
    rw [tsum_eq_single i]
    · simp [b.repr_self, lp.single_apply]
    · intro j hj
      simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hj]
  rw [← heq]
  exact (ne_normL2SqN_nonneg _).trans (hfloor _ (ne_memHsN_one (he i).1).1)

omit [NeZero N] in
private theorem sqrt_terms {K : ℝ} (hp : ∀ i, 0 ≤ E i + K) {x y : S}
    (hy : HasHamiltonianSqrt b E K x y) (i : ι) :
    ‖b.repr y i‖ ^ 2 = (E i + K) * ‖b.repr x i‖ ^ 2 := by
  rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp i)]

omit [NeZero N] in
private theorem projected_coeff (L : ℝ) (x : S) (i : ι) :
    b.repr (b.energyProjection E hf L x) i = if E i ≤ L then b.repr x i else 0 := by
  classical
  rw [b.energyProjection_apply E hf, b.repr_apply_apply]
  by_cases hi : E i ≤ L
  · simp only [hi, ite_true]
    exact b.orthonormal.inner_right_sum _ ((hf L).mem_toFinset.mpr hi)
  · have hm : i ∉ (hf L).toFinset := fun h => hi ((hf L).mem_toFinset.mp h)
    simp [hi, inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hm]

include he hv in
private theorem cutoff_sqrt_norm {K : ℝ} (hp : ∀ i, 0 ≤ E i + K) {x y : S}
    (hy : HasHamiltonianSqrt b E K x y) (L : ℝ) :
    rgQf Vee K (b.energyProjection E hf L x).val = ‖b.energyProjection E hf L y‖ ^ 2 := by
  let P := b.energyProjection E hf L
  have hP : HasHamiltonianSqrt b E K (P x) (P y) := by
    intro i
    simp only [P, projected_coeff]
    split_ifs
    · exact hy i
    · simp
  rw [← (smooth_form b E he hv K (P x) ((spectralCutoff_graph b E hf he hv L).1 x)).tsum_eq,
    parseval b (P y)]
  exact tsum_congr fun i => (sqrt_terms b E hp hP i).symm

include hf he hv in
private theorem sqrt_exists (K : ℝ) (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u)
    (x : S) (hx : MemHsN 1 x.val) : ∃ y : S, HasHamiltonianSqrt b E K x y := by
  let P := b.energyProjection E hf
  have hlim i : Tendsto (fun L => b.repr (P L x) i) atTop (𝓝 (b.repr x i)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (E i)).mono (fun L hL =>
      (by simp [P, projected_coeff, hL])))
  have hl L := (smooth_form b E he hv K (P L x) ((spectralCutoff_graph b E hf he hv L).1 x))
  have hle L := spectral_form_le b E hf L he hv K
    (fun u h => (ne_normL2SqN_nonneg _).trans (hfloor u h)) x hx
  have hw := energy_nonneg b E he hv K hfloor
  obtain ⟨hm, _⟩ := ForMathlib.summable_and_tsum_le_of_tendsto hw hlim (Eventually.of_forall
    (fun L => And.intro (hl L).summable ((hl L).tsum_eq.le.trans (hle L))))
  let a (i : ι) := (√(E i + K) : ℂ) * b.repr x i
  have ha : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [a, norm_mul, mul_pow, Real.sq_sqrt (hw _)] using hm
  exact ⟨b.repr.symm ⟨a, ha⟩, fun i => by simp [a]⟩

include hf he hv in
private theorem sqrt_bound (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) :
    ∃ C ≥ (0 : ℝ), ∀ (x y : S), HasHamiltonianSqrt b E K x y →
      MemHsN 1 x.val ∧ normHsSqN 1 x.val ≤ C * ‖y‖ ^ 2 := by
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
  have hl p : Tendsto (fun L => (P L x).val p) atTop (𝓝 (x.val p)) :=
    (((lp.evalCLM ℂ _ 2 p).continuous.comp continuous_subtype_val).tendsto x).comp
      ((spectralCutoff_projection b E hf).2 x)
  apply ForMathlib.summable_and_tsum_le_of_tendsto (fun p => (by positivity [kSqN_nonneg p])) hl
  refine Eventually.of_forall fun L => ?_
  have hh := (ne_memHsN_one ((spectralCutoff_graph b E hf he hv L).1 x)).1
  refine ⟨hh, (coercive _ hh).trans ?_⟩
  rw [cutoff_sqrt_norm b E hf he hv hp hy L]
  let := b.finiteDimensional_energySubspace E L (hf L)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((b.energySubspace E L).norm_starProjection_apply_le y) 2) hC

include hf he hv in
/-- The maximal square-root graph domain is precisely the H¹ sector form domain. -/
theorem spectral_sqrt_domain (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (x : S) :
    (∃ y : S, HasHamiltonianSqrt b E K x y) ↔ MemHsN 1 x.val := by
  obtain ⟨C, _, h⟩ := sqrt_bound b E hf he hv K hK hfloor
  exact ⟨fun ⟨y, hy⟩ => (h x y hy).1, sqrt_exists b E hf he hv K hfloor x⟩

include hf he hv in
/-- The norm of the spectral square root equals the exact quadratic form. -/
theorem spectral_sqrt_norm_sq (K : ℝ) (hK : 0 ≤ K)
    (hfloor : ∀ u : Wf N D, MemHsN 1 u → normL2SqN u ≤ rgQf Vee K u) (x y : S)
    (hy : HasHamiltonianSqrt b E K x y) : ‖y‖ ^ 2 = rgQf Vee K x.val := by
  obtain ⟨C, _, h⟩ := sqrt_bound b E hf he hv K hK hfloor
  let P := b.energyProjection E hf
  have hP (L : ℝ) : HasHamiltonianSqrt b E K (P L x - x) (P L y - y) := by
    intro i
    simp only [P, map_sub, lp.coeFn_sub, Pi.sub_apply, projected_coeff]
    split_ifs
    · simp
    · simp [hy i]
  have lim := (spectralCutoff_projection b E hf).2 y
  have hnorm : Tendsto (fun L => C * ‖P L y - y‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp lim).pow 2).const_mul C
  have heq := rg_Qf_tendsto hv hK
    (Eventually.of_forall fun L => (ne_memHsN_one ((spectralCutoff_graph b E hf he hv L).1 x)).1)
    (h x y hy).1 (squeeze_zero (fun _ => ne_normHsSqN_nonneg _ _)
      (fun L => (h _ _ (hP L)).2) hnorm)
  exact tendsto_nhds_unique (lim.norm.pow 2) (heq.congr fun L =>
    cutoff_sqrt_norm b E hf he hv (energy_nonneg b E he hv K hfloor) hy L)

end DFT.Continuum.Torus.TDDFT
