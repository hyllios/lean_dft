/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Energy
import QM.Schrodinger.HVZ.Split
import QM.Schrodinger.Kato.Regularity

/-!
# The quadratic form on Schwartz functions and the IMS localisation formula (H2)

Stage H2 of `docs/proposals/hvz-ground-state-2026-12.md`. For a Coulomb-sum potential in atomic
units, every Schwartz `f` is in the domain of the Hamiltonian, and
`Re⟨f, H f⟩ = ½ Σ_b ∫ |∂_b f|² + ∫ V |f|²` (`form_schwartz`). For a finite smooth partition
`Σ_a J_a² = 1` with temperate growth, the **IMS localisation formula**
`Σ_a q(J_a f) = q(f) + ½ Σ_a ∫ |∇J_a|² |f|²` holds (`ims_formula`).

## Main results

* `schwartzDom`, `form_schwartz`.
* `ims_formula`.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace Laplacian LineDeriv

variable {d : ℕ} (Q : SpaceDQuantumSystem d) {τ : Type*} [Fintype τ] (T : τ → CoulombTerm d)

/-- Every Schwartz function is in the domain of the Hamiltonian with a Coulomb-sum potential. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.mem_hamiltonian_domain_schwartz (hQ : Q.potential = coulombSum T) (f : 𝓢(Space d, ℂ)) :
    schwartzIncl volume f ∈ Q.hamiltonianOperator.domain := by
  have hT : schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain := by
    rw [kineticOperator_domain]; exact ⟨_, rfl⟩
  exact ⟨hT, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ hT⟩

/-- A Schwartz function as an element of the domain of the Hamiltonian. -/
noncomputable def _root_.QuantumMechanics.SpaceDQuantumSystem.schwartzDom (hQ : Q.potential = coulombSum T) (f : 𝓢(Space d, ℂ)) :
    Q.hamiltonianOperator.domain :=
  ⟨schwartzIncl volume f, Q.mem_hamiltonian_domain_schwartz T hQ f⟩

/-- The partial derivative `∂_b f` of a Schwartz function along the basis vector `b`. -/
noncomputable def dB (b : Fin d) (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  LineDeriv.lineDerivOp (Space.basis b) f

lemma dB_apply (b : Fin d) (f : 𝓢(Space d, ℂ)) (x : Space d) :
    dB b f x = fderiv ℝ (⇑f) x (Space.basis b) :=
  lineDerivOp_apply_eq_fderiv _ _ _

/-- The kinetic form `½ Σ_b ∫ |∂_b f|²`. -/
noncomputable def kinForm (f : 𝓢(Space d, ℂ)) : ℝ :=
  (1 / 2) * ∑ b, ∫ x, ‖dB b f x‖ ^ 2

/-- The potential form `∫ V |f|²`. -/
noncomputable def potForm (V : Space d → ℝ) (f : 𝓢(Space d, ℂ)) : ℝ :=
  ∫ x, V x * ‖f x‖ ^ 2

lemma inner_schwartzIncl_eq (f : 𝓢(Space d, ℂ)) (g : SpaceDHilbertSpace d) :
    inner ℂ (schwartzIncl volume f) g = ∫ x, (starRingEnd ℂ) (f x) * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [schwartzIncl_coe_ae f] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]

lemma re_conj_mul (a b : ℂ) : ((starRingEnd ℂ) a * b).re = inner ℝ a b := by
  rw [Complex.inner, mul_comm]

lemma laplacian_schwartz_eq_sum (f : 𝓢(Space d, ℂ)) (x : Space d) :
    (Δ (⇑f : Space d → ℂ)) x = ∑ b, dB b (dB b f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ Space.basis]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (⇑(dB b f) : Space d → ℂ) = fun y => fderiv ℝ (⇑f) y (Space.basis b) :=
    funext fun y => dB_apply _ _ _
  rw [iteratedFDeriv_two_apply, dB_apply, h1, fderiv_fderiv_apply_schwartz]
  rfl

lemma integrable_inner_schwartz (f g : 𝓢(Space d, ℂ)) :
    Integrable fun x => inner ℝ (f x) (g x) :=
  (bilinLeftCLM (innerSL ℝ (E := ℂ)) g.hasTemperateGrowth f).integrable.congr
    (Eventually.of_forall fun x => by simp only [bilinLeftCLM_apply]; rfl)

/-- `Re ∫ conj f · T f = ½ Σ_b ∫ |∂_b f|²` for Schwartz `f`, in atomic units. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.re_integral_conj_mul_kinetic (hm : Q.m = (ℏ : ℝ) ^ 2) (f : 𝓢(Space d, ℂ)) :
    (∫ x, (starRingEnd ℂ) (f x) * Q.kineticCLM f x).re = kinForm f := by
  have hpt : ∀ x, ((starRingEnd ℂ) (f x) * Q.kineticCLM f x).re =
      -(1 / 2) * ∑ b, inner ℝ (f x) (dB b (dB b f) x) := by
    intro x
    rw [re_conj_mul, Q.kineticCLM_apply_eq_laplacian hm, laplacian_schwartz_eq_sum,
      ← inner_sum, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.real_smul, inner_smul_right]
  have hint : Integrable fun x => (starRingEnd ℂ) (f x) * Q.kineticCLM f x := by
    refine Integrable.congr (f := fun x => ((starRingEnd ℂ) (f x) * Q.kineticCLM f x)) ?_
      (Eventually.of_forall fun _ => rfl)
    exact (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (Q.kineticCLM f).hasTemperateGrowth
      (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f)).integrable.congr
      (Eventually.of_forall fun x => by simp [bilinLeftCLM_apply])
  change RCLike.re (∫ x, (starRingEnd ℂ) (f x) * Q.kineticCLM f x) = _
  rw [← integral_re hint]
  change ∫ x, ((starRingEnd ℂ) (f x) * Q.kineticCLM f x).re = _
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun b _ => integrable_inner_schwartz _ _, kinForm,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hibp := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f
    (dB b f) (innerSL ℝ (E := ℂ)) (Space.basis b)
  have e1 : ∫ x, inner ℝ (f x) (dB b (dB b f) x) = -∫ x, ‖dB b f x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    exact hibp
  rw [e1]
  ring

/-- **The quadratic form on Schwartz functions**: `Re⟨f, H f⟩ = ½ Σ_b ∫ |∂_b f|² + ∫ V |f|²` for a
Coulomb-sum potential, in atomic units. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.form_schwartz (hm : Q.m = (ℏ : ℝ) ^ 2) (hQ : Q.potential = coulombSum T)
    (f : 𝓢(Space d, ℂ)) :
    (inner ℂ (schwartzIncl volume f) (Q.hamiltonianOperator (Q.schwartzDom T hQ f))).re =
      kinForm f + potForm Q.potential f := by
  have hη := Q.mem_hamiltonian_domain_schwartz T hQ f
  have hT : schwartzIncl volume f ∈ (kineticOperator (Q := Q)).domain := hη.1
  have hV : schwartzIncl volume f ∈ Q.potentialOperator.domain := hη.2
  have hsplit : Q.hamiltonianOperator (Q.schwartzDom T hQ f) =
      kineticOperator (Q := Q) ⟨schwartzIncl volume f, hT⟩ +
        Q.potentialOperator ⟨schwartzIncl volume f, hV⟩ := rfl
  rw [hsplit, Q.kineticOperator_schwartz f hT, Q.potentialOperator_schwartz_sum T hQ f hV,
    inner_add_right, Complex.add_re, inner_schwartzIncl_eq, inner_schwartzIncl_eq]
  congr 1
  · rw [← Q.re_integral_conj_mul_kinetic hm f]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [schwartzIncl_coe_ae (Q.kineticCLM f)] with x hx
    rw [hx]
  · have hae : (fun x => (starRingEnd ℂ) (f x) *
        (SpaceDHilbertSpace.mk (memHS_coulombSum_smul T f) : Space d → ℂ) x) =ᵐ[volume]
        fun x => ((Q.potential x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [SpaceDHilbertSpace.coeFn_mk (memHS_coulombSum_smul T f),
        schwartzIncl_coe_ae f] with x h1 h2
      rw [h1, Pi.smul_apply', h2, hQ, Function.comp_apply, smul_eq_mul, ← mul_assoc,
        mul_comm _ (coulombSum T x : ℂ), mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast
      ring
    rw [integral_congr_ae hae, integral_complex_ofReal]
    rfl

/-! ### The IMS localisation formula (H2) -/

lemma integrable_norm_sq_schwartz (g : 𝓢(Space d, ℂ)) : Integrable fun x => ‖g x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (g.memLp 2).aestronglyMeasurable).mp (g.memLp 2)

/-- `V |f|²` is integrable for a Coulomb-sum potential and Schwartz `f`. -/
lemma _root_.QuantumMechanics.SpaceDQuantumSystem.integrable_potential_mul_sq (hQ : Q.potential = coulombSum T) (f : 𝓢(Space d, ℂ)) :
    Integrable fun x => Q.potential x * ‖f x‖ ^ 2 := by
  have hV : MemLp ((Complex.ofReal ∘ coulombSum T) • ⇑(schwartzIncl volume f)) 2 volume :=
    memHS_coulombSum_smul T f
  have hprod := (hV.integrable_mul (schwartzIncl volume f).2).norm
  have hVm : Measurable Q.potential := by rw [hQ]; exact measurable_coulombSum T
  refine hprod.mono' ((hVm.mul ((f.continuous.norm.pow 2).measurable))).aestronglyMeasurable ?_
  filter_upwards [schwartzIncl_coe_ae f] with x hx
  change _ ≤ ‖((coulombSum T x : ℂ) * (schwartzIncl volume f : Space d → ℂ) x) *
    (schwartzIncl volume f : Space d → ℂ) x‖
  rw [hx, hQ, norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_norm, sq,
    mul_assoc]

omit Q in
/-- `V |f|²` is integrable for every Coulomb sum `V` and Schwartz `f`. -/
lemma integrable_coulombSum_mul_sq (f : 𝓢(Space d, ℂ)) :
    Integrable fun x => coulombSum T x * ‖f x‖ ^ 2 :=
  integrable_potential_mul_sq (⟨1, one_pos, coulombSum T⟩ : SpaceDQuantumSystem d) T rfl f

variable {ι : Type*} [Fintype ι]

/-- `J • f` for a smooth function `J` of temperate growth. -/
noncomputable def cutMul (J : Space d → ℝ) (f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ) :=
  smulLeftCLM ℂ J f

lemma cutMul_apply {J : Space d → ℝ} (hJ : J.HasTemperateGrowth) (f : 𝓢(Space d, ℂ))
    (x : Space d) : cutMul J f x = (J x : ℂ) * f x := by
  rw [cutMul, smulLeftCLM_apply_apply hJ, Complex.real_smul]

lemma cutMul_apply' {J : Space d → ℝ} (hJ : J.HasTemperateGrowth) (f : 𝓢(Space d, ℂ))
    (x : Space d) : cutMul J f x = J x • f x := by
  rw [cutMul, smulLeftCLM_apply_apply hJ]

lemma dB_cutMul {J : Space d → ℝ} (hJ : J.HasTemperateGrowth) (f : 𝓢(Space d, ℂ)) (b : Fin d)
    (x : Space d) :
    dB b (cutMul J f) x = J x • dB b f x + fderiv ℝ J x (Space.basis b) • f x := by
  have hfun : (⇑(cutMul J f) : Space d → ℂ) = fun y => J y • f y :=
    funext fun y => cutMul_apply' hJ f y
  have hJd : DifferentiableAt ℝ J x := (hJ.1.differentiable (by simp)) x
  have h : HasFDerivAt (fun y => J y • f y)
      (J x • fderiv ℝ (⇑f) x + (fderiv ℝ J x).smulRight (f x)) x :=
    hJd.hasFDerivAt.smul (f.differentiableAt (x := x)).hasFDerivAt
  rw [dB_apply, hfun, h.fderiv, dB_apply]
  simp

lemma sum_mul_fderiv_eq_zero (J : ι → Space d → ℝ) (hJ : ∀ a, (J a).HasTemperateGrowth)
    (hsum : ∀ x, ∑ a, J a x ^ 2 = 1) (x v : Space d) :
    ∑ a, J a x * fderiv ℝ (J a) x v = 0 := by
  have hd : ∀ a, DifferentiableAt ℝ (J a) x := fun a => (hJ a).1.differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => ∑ a, J a y ^ 2)
      (∑ a, ((2 : ℕ) * J a x ^ (2 - 1)) • fderiv ℝ (J a) x) x :=
    HasFDerivAt.fun_sum fun a _ => by
      simpa using ((hd a).hasFDerivAt.pow 2)
  have hconst : (fun y => ∑ a, J a y ^ 2) = fun _ => (1 : ℝ) := funext hsum
  rw [hconst] at h1
  have h0 := h1.unique (hasFDerivAt_const (1 : ℝ) x)
  have := congrArg (fun L : Space d →L[ℝ] ℝ => L v) h0
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, _root_.zero_apply] at this
  have h2 : ∑ a, J a x * fderiv ℝ (J a) x v = (1 / 2) * ∑ a, (2 : ℕ) * J a x ^ (2 - 1) *
      fderiv ℝ (J a) x v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring
  rw [h2, this, mul_zero]

/-- The pointwise IMS identity for one direction. -/
lemma sum_norm_dB_cutMul_sq (J : ι → Space d → ℝ) (hJ : ∀ a, (J a).HasTemperateGrowth)
    (hsum : ∀ x, ∑ a, J a x ^ 2 = 1) (f : 𝓢(Space d, ℂ)) (b : Fin d) (x : Space d) :
    ∑ a, ‖dB b (cutMul (J a) f) x‖ ^ 2 =
      ‖dB b f x‖ ^ 2 + (∑ a, (fderiv ℝ (J a) x (Space.basis b)) ^ 2) * ‖f x‖ ^ 2 := by
  simp_rw [dB_cutMul (hJ _), norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  have h0 := sum_mul_fderiv_eq_zero J hJ hsum x (Space.basis b)
  have e : ∀ a, J a x ^ 2 * ‖dB b f x‖ ^ 2 +
      2 * (J a x * (fderiv ℝ (J a) x (Space.basis b) * inner ℝ (dB b f x) (f x))) +
      fderiv ℝ (J a) x (Space.basis b) ^ 2 * ‖f x‖ ^ 2 =
      J a x ^ 2 * ‖dB b f x‖ ^ 2 +
      2 * inner ℝ (dB b f x) (f x) * (J a x * fderiv ℝ (J a) x (Space.basis b)) +
      fderiv ℝ (J a) x (Space.basis b) ^ 2 * ‖f x‖ ^ 2 := fun a => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h0, hsum]
  ring

/-- The IMS localisation error `½ Σ_b ∫ (Σ_a (∂_b J_a)²) |f|²`. -/
noncomputable def imsError (J : ι → Space d → ℝ) (f : 𝓢(Space d, ℂ)) : ℝ :=
  (1 / 2) * ∑ b, ∫ x, (∑ a, (fderiv ℝ (J a) x (Space.basis b)) ^ 2) * ‖f x‖ ^ 2

/-- **The IMS localisation formula** (H2): for `Σ_a J_a² = 1` with temperate growth,
`Σ_a q(J_a f) = q(f) + ½ Σ_a ∫ |∇J_a|² |f|²` on Schwartz functions. -/
theorem _root_.QuantumMechanics.SpaceDQuantumSystem.ims_formula (hQ : Q.potential = coulombSum T) (J : ι → Space d → ℝ)
    (hJ : ∀ a, (J a).HasTemperateGrowth) (hsum : ∀ x, ∑ a, J a x ^ 2 = 1) (f : 𝓢(Space d, ℂ)) :
    ∑ a, (kinForm (cutMul (J a) f) + potForm Q.potential (cutMul (J a) f)) =
      kinForm f + potForm Q.potential f + imsError J f := by
  rw [Finset.sum_add_distrib]
  have hpot : ∑ a, potForm Q.potential (cutMul (J a) f) = potForm Q.potential f := by
    unfold potForm
    rw [← integral_finsetSum _ fun a _ => Q.integrable_potential_mul_sq T hQ _]
    congr 1
    funext x
    simp_rw [cutMul_apply' (hJ _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have hkin : ∑ a, kinForm (cutMul (J a) f) = kinForm f + imsError J f := by
    unfold kinForm imsError
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_finsetSum _ fun a _ => integrable_norm_sq_schwartz _]
    have hG : Integrable fun x => (∑ a, (fderiv ℝ (J a) x (Space.basis b)) ^ 2) * ‖f x‖ ^ 2 := by
      refine ((integrable_finsetSum Finset.univ fun a _ =>
        integrable_norm_sq_schwartz (dB b (cutMul (J a) f))).sub
          (integrable_norm_sq_schwartz (dB b f))).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      rw [sum_norm_dB_cutMul_sq J hJ hsum f b x]
      ring
    rw [← integral_add (integrable_norm_sq_schwartz _) hG]
    congr 1
    funext x
    exact sum_norm_dB_cutMul_sq J hJ hsum f b x
  rw [hpot, hkin]
  ring

end QM.Schrodinger.HVZ
