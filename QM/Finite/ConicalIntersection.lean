/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Conical intersections and repeated eigenvalues

## Main results

* `twoLevel_spectrum` and `twoLevel_crossing_iff` locate the two energies and their crossing.
* `circleEigenvector_spec` gives a continuous real unit upper eigenvector along the circular path.
* `twoLevel_eigenvector_sign` proves that every such choice returns with the opposite sign.
* `twoLevel_transverse_sign` pulls the sign change back to a general transverse crossing.
* `isolated_degeneracy` gives isolation at all energies if each repeated level is transverse.
* `localized_crossing_equations` keeps an eigenvector in a prescribed neighbourhood.
* `isClosed_repeated_eigenvalue` proves closedness of the repeated-eigenvalue locus
  for finite-dimensional real symmetric and complex Hermitian operators.
* `double_eigenvalue_equations` reduces a real double eigenvalue to two analytic equations.
* `isolated_double_eigenvalue` gives isolation for two independent perturbations.
* `double_eigenvalue_graph` solves for two controls in terms of all remaining parameters.
* `hermitian_double_eigenvalue_equations` gives one real and one complex equation.
* `isolated_hermitian_double_eigenvalue` gives isolation for three independent perturbations.
* `hermitian_double_eigenvalue_graph` gives the local graph of codimension three.
-/

namespace QM.Finite

open Matrix Real Set

/-- A real symmetric two-level Hamiltonian in mean, splitting, and coupling coordinates. -/
def twoLevel (a x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a + x, y; y, a - x]

/-- The mean and half-difference of the diagonal entries give these coordinates
for every real symmetric two-level Hamiltonian. -/
theorem eq_twoLevel_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    H = twoLevel ((H 0 0 + H 1 1) / 2) ((H 0 0 - H 1 1) / 2) (H 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoLevel, hH.apply 0 1] <;> ring

/-- The two energies are the mean diagonal entry plus or minus the cone radius. -/
theorem twoLevel_spectrum (a x y E : ℝ) :
    E ∈ spectrum ℝ (twoLevel a x y) ↔ E = a - √(x ^ 2 + y ^ 2) ∨ E = a + √(x ^ 2 + y ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [Matrix.det_fin_two]
  change (E - (a + x)) * (E - (a - x)) - (0 - y) * (0 - y) = 0 ↔ _
  have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  constructor
  · intro h
    have hz : (E - (a - √(x ^ 2 + y ^ 2))) * (E - (a + √(x ^ 2 + y ^ 2))) = 0 := by
      nlinarith only [h, hs]
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | rfl) <;> nlinarith only [hs]

/-- Two independent real coordinates must vanish for the energy levels to coincide. -/
theorem twoLevel_crossing_iff (a x y : ℝ) :
    a - √(x ^ 2 + y ^ 2) = a + √(x ^ 2 + y ^ 2) ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hz : √(x ^ 2 + y ^ 2) = 0 := by linarith
    have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
    rw [hz] at hs
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl, rfl⟩
    simp

/-- The upper eigenvector follows the half-angle along the circular path. -/
noncomputable def circleEigenvector (t : ℝ) : Fin 2 → ℝ := ![cos (t / 2), sin (t / 2)]

private lemma circle_unit (t : ℝ) : circleEigenvector t ⬝ᵥ circleEigenvector t = 1 := by
  simp [circleEigenvector, ← sq]

/-- On the circle the Hamiltonian is twice the upper eigenline projector minus the identity. -/
private lemma circle_mulVec (t : ℝ) (v : Fin 2 → ℝ) :
    twoLevel 0 (cos t) (sin t) *ᵥ v =
      (2 * (circleEigenvector t ⬝ᵥ v)) • circleEigenvector t - v := by
  have ht : 2 * (t / 2) = t := by ring
  have hc := Real.cos_two_mul (t / 2)
  have hc' := Real.cos_two_mul_eq_one_sub (t / 2)
  have hs := Real.sin_two_mul (t / 2)
  rw [ht] at hc hc' hs
  funext i
  simp only [Matrix.mulVec, vec2_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · change (0 + cos t) * v 0 + sin t * v 1 =
      2 * (cos (t / 2) * v 0 + sin (t / 2) * v 1) * cos (t / 2) - v 0
    rw [hc, hs]
    ring
  · change sin t * v 0 + (0 - cos t) * v 1 =
      2 * (cos (t / 2) * v 0 + sin (t / 2) * v 1) * sin (t / 2) - v 1
    rw [hc', hs]
    ring

/-- The half-angle formula supplies a continuous normalized eigenvector of eigenvalue +1. -/
theorem circleEigenvector_spec : Continuous circleEigenvector ∧ ∀ t : ℝ,
    circleEigenvector t ⬝ᵥ circleEigenvector t = 1 ∧
    twoLevel 0 (cos t) (sin t) *ᵥ circleEigenvector t = circleEigenvector t := by
  constructor
  · apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_id.div_const 2)
    · exact Real.continuous_sin.comp (continuous_id.div_const 2)
  · intro t
    refine ⟨circle_unit t, ?_⟩
    rw [circle_mulVec, circle_unit, mul_one, two_smul, add_sub_cancel_right]

/-- Every continuous real unit upper eigenvector on a full turn reverses sign. -/
theorem twoLevel_eigenvector_sign (u : ℝ → Fin 2 → ℝ) (hu : ContinuousOn u (Icc 0 (2 * π)))
    (hunit : ∀ t ∈ Icc 0 (2 * π), u t ⬝ᵥ u t = 1)
    (heig : ∀ t ∈ Icc 0 (2 * π), twoLevel 0 (cos t) (sin t) *ᵥ u t = u t) :
    u (2 * π) = -u 0 := by
  let s (t : ℝ) := circleEigenvector t ⬝ᵥ u t
  have repr (t : ℝ) (ht : t ∈ Icc 0 (2 * π)) : u t = s t • circleEigenvector t := by
    have he := heig t ht
    rw [circle_mulVec] at he
    funext i
    have hi := congrFun he i
    change (2 * s t) * circleEigenvector t i - u t i = u t i at hi
    change u t i = s t * circleEigenvector t i
    linarith
  have signs : MapsTo s (Icc 0 (2 * π)) ({-1, 1} : Set ℝ) := by
    intro t ht
    have hn := hunit t ht
    rw [repr t ht, smul_dotProduct, dotProduct_smul, circle_unit] at hn
    change s t * (s t * 1) = 1 at hn
    have hz : (s t + 1) * (s t - 1) = 0 := by nlinarith only [hn]
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; exact sub_eq_zero.mp h
  have sc : ContinuousOn s (Icc 0 (2 * π)) := by
    change ContinuousOn (fun t => circleEigenvector t ⬝ᵥ u t) _
    simp only [vec2_dotProduct]
    have hv (i : Fin 2) := (continuous_apply i).comp circleEigenvector_spec.1
    have hw (i : Fin 2) := (continuous_apply i).comp_continuousOn hu
    exact ((hv 0).continuousOn.mul (hw 0)).add ((hv 1).continuousOn.mul (hw 1))
  have hp : (0 : ℝ) ≤ 2 * π := by positivity
  have h0 := left_mem_Icc.mpr hp
  have hπ := right_mem_Icc.mpr hp
  have same := isPreconnected_Icc.constant_of_mapsTo (Set.toFinite _).isDiscrete sc signs hπ h0
  rw [repr _ hπ, repr _ h0, same]
  funext i
  fin_cases i <;> simp [circleEigenvector]

/-! ### Closedness in arbitrary finite dimension -/

open Filter Topology
open scoped ContDiff

/-- Around a transverse crossing of a real two-level family, pull small
circles back through the local splitting coordinates. Every continuous
unit upper eigenvector along these loops returns with opposite sign. -/
theorem twoLevel_transverse_sign {F : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (m : ℝ × ℝ → ℝ) (ha : AnalyticAt ℝ F x) (hx : F x = 0)
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, AnalyticAt ℝ G 0 ∧ G 0 = x ∧
      (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        let γ := fun t => G (r * cos t, r * sin t)
        Continuous γ ∧ γ (2 * π) = γ 0 ∧ (∀ t, F (γ t) = (r * cos t, r * sin t)) ∧
        ∀ u : ℝ → Fin 2 → ℝ, ContinuousOn u (Icc 0 (2 * π)) →
          (∀ t ∈ Icc 0 (2 * π), u t ⬝ᵥ u t = 1) →
          (∀ t ∈ Icc 0 (2 * π),
            twoLevel (m (γ t)) (F (γ t)).1 (F (γ t)).2 *ᵥ u t = (m (γ t) + r) • u t) →
          u (2 * π) = -u 0 := by
  let L := (fderiv ℝ F x).toLinearMap
  let iso := LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  have df : HasFDerivAt F iso.toContinuousLinearEquiv.toContinuousLinearMap x :=
    ha.differentiableAt.hasFDerivAt
  have cf : ContDiffAt ℝ ω F x := ha.contDiffAt
  let G := cf.localInverse df (by decide)
  have ag : AnalyticAt ℝ G 0 := hx ▸ (cf.to_localInverse df (by decide)).analyticAt
  have gx : G 0 = x := by rw [← hx]; exact cf.localInverse_apply_image df (by decide)
  have inv := cf.hasStrictFDerivAt df (by decide)
  have right : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), F (G z) = z := hx ▸ inv.eventually_right_inverse
  refine ⟨G, ag, gx, inv.eventually_left_inverse, ?_⟩
  obtain ⟨δ, hd, ball⟩ := Metric.mem_nhds_iff.mp (right.and ag.eventually_analyticAt)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with r hr hδ
  have pos : 0 < r := hr
  let c := fun t => (r * cos t, r * sin t)
  have on (t) : F (G (c t)) = c t ∧ AnalyticAt ℝ G (c t) := by
    apply ball
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ hδ
    simp only [c, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos pos, max_le_iff]
    exact ⟨mul_le_of_le_one_right pos.le (abs_cos_le_one _),
      mul_le_of_le_one_right pos.le (abs_sin_le_one _)⟩
  refine ⟨continuous_iff_continuousAt.mpr (fun t =>
    (on t).2.continuousAt.comp (show ContinuousAt c t by unfold c; fun_prop)),
    by simp, fun t => (on t).1, ?_⟩
  intro u hc hu he
  apply twoLevel_eigenvector_sign u hc hu
  intro t ht
  have eq := he t ht
  change twoLevel (m (G (c t))) (F (G (c t))).1 (F (G (c t))).2 *ᵥ u t = _ at eq
  rw [(on t).1] at eq
  funext i
  have h := congrFun eq i
  fin_cases i
  · suffices cos t * u t 0 + sin t * u t 1 = u t 0 by
      simpa [twoLevel, mulVec, dotProduct, Fin.sum_univ_two] using this
    simp [twoLevel, c, mulVec, dotProduct, Fin.sum_univ_two] at h
    apply mul_left_cancel₀ pos.ne'
    linear_combination (norm := ring) h
  · suffices sin t * u t 0 + -(cos t * u t 1) = u t 1 by
      simpa [twoLevel, mulVec, dotProduct, Fin.sum_univ_two] using this
    simp [twoLevel, c, mulVec, dotProduct, Fin.sum_univ_two] at h
    apply mul_left_cancel₀ pos.ne'
    linear_combination (norm := ring) h

section Multiplicity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [FiniteDimensional 𝕜 E]

-- A repeated eigenvalue has an eigenvector orthogonal to any prescribed w.
omit [FiniteDimensional 𝕜 E] in
private lemma exists_perp {T : E →L[𝕜] E} {r : 𝕜} (w : E)
    (hr : 1 < Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap r)) :
    ∃ b, b ≠ 0 ∧ T b = r • b ∧ inner 𝕜 w b = 0 := by
  let S := Module.End.eigenspace T.toLinearMap r
  let L : S →ₗ[𝕜] 𝕜 := (innerSL 𝕜 w).toLinearMap.comp S.subtype
  have hn : ¬ Function.Injective L := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_self] at this
    exact hr.not_ge this
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨b, hb, hne⟩ := hn
  exact ⟨b, fun h => hne (Subtype.ext h), Module.End.mem_eigenspace_iff.mp b.property, hb⟩

private lemma repeated_of_vectors {u w : E} {T : E →L[𝕜] E} {r : 𝕜} {a b : E}
    (ea : T a = r • a) (eb : T b = r • b)
    (ha : inner 𝕜 u a = 1) (hb : inner 𝕜 u b = 0) (hn : inner 𝕜 w b = 1) :
    1 < Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap r) := by
  let S := Module.End.eigenspace T.toLinearMap r
  by_contra! h
  obtain ⟨c, hc⟩ := finrank_le_one_iff.mp h
  obtain ⟨s, hs⟩ := hc (⟨a, Module.End.mem_eigenspace_iff.mpr ea⟩ : S)
  obtain ⟨t, ht⟩ := hc (⟨b, Module.End.mem_eigenspace_iff.mpr eb⟩ : S)
  have he : s • (c : E) = a := congrArg Subtype.val hs
  have hf : t • (c : E) = b := congrArg Subtype.val ht
  rw [← he, inner_smul_right] at ha
  rw [← hf, inner_smul_right] at hb hn
  rcases mul_eq_zero.mp hb with hz | hz
  · simp [hz] at hn
  · simp [hz] at ha

omit [FiniteDimensional 𝕜 E] in
/-- A repeated eigenvalue admits a unit eigenvector perpendicular to any given vector. -/
lemma exists_unit_eigenvector_perp {T : E →L[𝕜] E} {r : 𝕜} (w : E)
    (hr : 1 < Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap r)) :
    ∃ b, ‖b‖ = 1 ∧ T b = r • b ∧ inner 𝕜 w b = 0 := by
  obtain ⟨a, hn, ha, ho⟩ := exists_perp w hr
  let c := ((‖a‖⁻¹ : ℝ) : 𝕜)
  refine ⟨c • a, ?_, ?_, by rw [inner_smul_right, ho, mul_zero]⟩
  · simp [c, norm_smul, norm_ne_zero_iff.mpr hn]
  · rw [map_smul, ha, smul_comm]

/-- The locus of operators with an eigenspace of dimension at least two
is closed, over either the real or the complex numbers. -/
theorem isClosed_repeated_eigenvalue :
    IsClosed {T : E →L[𝕜] E | ∃ r : 𝕜,
      1 < Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap r)} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0 : E) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let a := fun p : (E →L[𝕜] E) × S × S => (p.2.1 : E)
  let b := fun p : (E →L[𝕜] E) × S × S => (p.2.2 : E)
  let val := fun p : (E →L[𝕜] E) × S × S => inner 𝕜 (a p) (p.1 (a p))
  let C := {p : (E →L[𝕜] E) × S × S | inner 𝕜 (a p) (b p) = 0 ∧
    p.1 (a p) = val p • a p ∧ p.1 (b p) = val p • b p}
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have cv : Continuous val := by unfold val; fun_prop
  have hc : IsClosed C :=
    (isClosed_eq (ca.inner (𝕜 := 𝕜) cb) continuous_const).inter
      ((isClosed_eq (continuous_fst.clm_apply ca) (cv.smul ca)).inter
        (isClosed_eq (continuous_fst.clm_apply cb) (cv.smul cb)))
  have he : {T : E →L[𝕜] E | ∃ r : 𝕜,
      1 < Module.finrank 𝕜 (Module.End.eigenspace T.toLinearMap r)} = Prod.fst '' C := by
    ext T
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨u, hu, eu, _⟩ := exists_unit_eigenvector_perp 0 hr
      obtain ⟨w, hw, ew, ho⟩ := exists_unit_eigenvector_perp u hr
      have us : u ∈ S := by simpa [S, Metric.mem_sphere] using hu
      have ws : w ∈ S := by simpa [S, Metric.mem_sphere] using hw
      refine ⟨(T, ⟨u, us⟩, ⟨w, ws⟩), ⟨ho, ?_, ?_⟩, rfl⟩ <;>
        simp only [val, a, b, eu, ew, inner_smul_right,
          inner_self_eq_one_of_norm_eq_one hu, mul_one]
    · rintro ⟨p, ⟨ho, ea, eb⟩, rfl⟩
      have ha : ‖a p‖ = 1 := by simp [a, S]
      have hb : ‖b p‖ = 1 := by simp [b, S]
      exact ⟨val p, repeated_of_vectors ea eb (inner_self_eq_one_of_norm_eq_one ha) ho
        (inner_self_eq_one_of_norm_eq_one hb)⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

end Multiplicity

/-! ### Crossing equations at a double eigenvalue -/

section Crossing

open scoped ComplexConjugate

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : X → E →L[𝕜] E} {x : X} {e : 𝕜} {u w : E}

-- Both fields use a real parameter space. During inversion, the trial energy
-- and coupling range over the full scalar field. Symmetry later forces the
-- constrained energy to be real.
-- The overlap with u fixes the scale. Removing the w component makes
-- the remaining eigenvalue simple, with c measuring the discarded residual.
private noncomputable def crossingSystem (H : X → E →L[𝕜] E) (u w : E)
    (p : X × 𝕜 × 𝕜 × E) : X × 𝕜 × 𝕜 × E :=
  (p.1, inner 𝕜 u p.2.2.2, inner 𝕜 w p.2.2.2,
    H p.1 p.2.2.2 - (p.2.1 • p.2.2.2 + p.2.2.1 • w))

private lemma crossing_deriv (ha : AnalyticAt ℝ H x) (r c : 𝕜) (b : E)
    (v : X) (s d : 𝕜) (q : E) :
    fderiv ℝ (crossingSystem H u w) (x, r, c, b) (v, s, d, q) =
      (v, inner 𝕜 u q, inner 𝕜 w q,
        (H x q + fderiv ℝ H x v b) - ((r • q + s • b) + d • w)) := by
  let p := (x, r, c, b)
  let t := ContinuousLinearMap.fst ℝ X (𝕜 × 𝕜 × E)
  let m := ContinuousLinearMap.snd ℝ X (𝕜 × 𝕜 × E)
  let a := (ContinuousLinearMap.fst ℝ 𝕜 (𝕜 × E)).comp m
  let n := (ContinuousLinearMap.snd ℝ 𝕜 (𝕜 × E)).comp m
  let k := (ContinuousLinearMap.fst ℝ 𝕜 E).comp n
  let z := (ContinuousLinearMap.snd ℝ 𝕜 E).comp n
  let l := ((innerSL 𝕜 u).restrictScalars ℝ).comp z
  let j := ((innerSL 𝕜 w).restrictScalars ℝ).comp z
  have dh := ha.differentiableAt.hasFDerivAt.comp p t.hasFDerivAt
  have dr := (ContinuousLinearMap.restrictScalarsL 𝕜 E E ℝ ℝ).hasFDerivAt.comp p dh
  have res := (dr.clm_apply z.hasFDerivAt).sub ((a.hasFDerivAt.smul z.hasFDerivAt).add
    (k.hasFDerivAt.smul (hasFDerivAt_const (𝕜 := ℝ) w p)))
  have hd := t.hasFDerivAt.prodMk (l.hasFDerivAt.prodMk (j.hasFDerivAt.prodMk res))
  simp only [smul_zero, zero_add] at hd
  exact DFunLike.congr_fun hd.fderiv (v, s, d, q)

private lemma crossing_injective (ha : AnalyticAt ℝ H x)
    (hs : (H x).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0) :
    Function.Injective (fderiv ℝ (crossingSystem H u w) (x, e, 0, u)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v, s, d, q⟩ h
  rw [crossing_deriv ha] at h
  change (_, _, _, _) = (0, 0, 0, 0) at h
  simp only [Prod.mk.injEq, sub_eq_zero] at h
  obtain ⟨rfl, hq, hk, hr⟩ := h
  simp only [map_zero, zero_apply, add_zero] at hr
  have h₁ : inner 𝕜 (H x u) q = inner 𝕜 u (H x q) := hs u q
  have h₂ : inner 𝕜 (H x w) q = inner 𝕜 w (H x q) := hs w q
  have ho' : inner 𝕜 w u = 0 := inner_eq_zero_symm.mp ho
  simp only [eu, ew, hr, inner_add_right, inner_smul_left, inner_smul_right,
    hq, hk, hu, hw, ho, ho', mul_zero, mul_one, zero_add, add_zero] at h₁ h₂
  subst s d
  simp only [zero_smul, add_zero] at hr
  simp [double q hr hq hk]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
private lemma crossing_analytic (ha : AnalyticAt ℝ H x) :
    ContDiffAt ℝ ω (crossingSystem H u w) (x, e, 0, u) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let p := (x, e, (0 : 𝕜), u)
  have ht : ContDiffAt ℝ ω (@Prod.fst X (𝕜 × 𝕜 × E)) p := by fun_prop
  have hH := (ContinuousLinearMap.restrictScalarsL 𝕜 E E ℝ ℝ).contDiff.contDiffAt.comp p
    (ha.contDiffAt.comp p ht)
  have h₁ : ContDiffAt ℝ ω (fun q : X × 𝕜 × 𝕜 × E => q.2.1) p := by fun_prop
  have h₂ : ContDiffAt ℝ ω (fun q : X × 𝕜 × 𝕜 × E => q.2.2.1) p := by fun_prop
  have hz : ContDiffAt ℝ ω (fun q : X × 𝕜 × 𝕜 × E => q.2.2.2) p := by fun_prop
  exact ht.prodMk (((contDiffAt_const (c := u)).inner 𝕜 hz).prodMk
    (((contDiffAt_const (c := w)).inner 𝕜 hz).prodMk ((hH.clm_apply hz).sub
      ((h₁.smul hz).add (h₂.smul contDiffAt_const)))))

private lemma constrained_solution (ha : AnalyticAt ℝ H x)
    (hs : (H x).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0) :
    ∃ (r c : X → 𝕜) (b : X → E), r x = e ∧ c x = 0 ∧ b x = u ∧
      AnalyticAt ℝ r x ∧ AnalyticAt ℝ c x ∧ AnalyticAt ℝ b x ∧
      ∀ᶠ y in 𝓝 x, inner 𝕜 u (b y) = 1 ∧ inner 𝕜 w (b y) = 0 ∧
        H y (b y) = r y • b y + c y • w := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let p := (x, e, (0 : 𝕜), u)
  let F := crossingSystem H u w
  let L := (fderiv ℝ F p).toLinearMap
  have hi : Function.Injective L := crossing_injective ha hs hu hw ho eu ew double
  let iso := LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let T := iso.toContinuousLinearEquiv
  have cf : ContDiffAt ℝ ω F p := crossing_analytic ha
  have df : HasFDerivAt F T.toContinuousLinearMap p := cf.analyticAt.differentiableAt.hasFDerivAt
  let G := cf.localInverse df (by decide)
  let path := fun y : X => (y, (1 : 𝕜), (0 : 𝕜), (0 : E))
  have cp : ContDiffAt ℝ ω path x := by unfold path; fun_prop
  have fp : F p = path x := by
    have hw' : inner 𝕜 w u = 0 := inner_eq_zero_symm.mp ho
    simp only [F, crossingSystem, p, path, eu, hu, hw', zero_smul, add_zero, sub_self]
  have cg : ContDiffAt ℝ ω G (path x) := fp ▸ cf.to_localInverse df (by decide)
  have gp : G (path x) = p := by rw [← fp]; exact cf.localInverse_apply_image df (by decide)
  have right : ∀ᶠ q in 𝓝 (path x), F (G q) = q :=
    fp ▸ (cf.hasStrictFDerivAt df (by decide)).eventually_right_inverse
  let r := fun y => (G (path y)).2.1
  let c := fun y => (G (path y)).2.2.1
  let b := fun y => (G (path y)).2.2.2
  have cb := (cg.comp x cp).snd
  refine ⟨r, c, b, by simp [r, gp, p], by simp [c, gp, p], by simp [b, gp, p],
    cb.fst.analyticAt, cb.snd.fst.analyticAt, cb.snd.snd.analyticAt, ?_⟩
  filter_upwards [cp.continuousAt.eventually right] with y hy
  change ((G (path y)).1, inner 𝕜 u (b y), inner 𝕜 w (b y),
    H (G (path y)).1 (b y) - (r y • b y + c y • w)) = (y, 1, 0, 0) at hy
  simp only [Prod.mk.injEq, sub_eq_zero] at hy
  obtain ⟨ht, hb, hwb, he⟩ := hy
  rw [ht] at he
  exact ⟨hb, hwb, he⟩

-- The augmented derivative stays invertible when the trial energy varies.
private lemma constrained_branch (ha : AnalyticAt ℝ H x)
    (hs : (H x).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0) :
    ∃ (r c : X → 𝕜) (b : X → E), r x = e ∧ c x = 0 ∧ b x = u ∧
      AnalyticAt ℝ r x ∧ AnalyticAt ℝ c x ∧ AnalyticAt ℝ b x ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, inner 𝕜 u (b y) = 1 ∧ inner 𝕜 w (b y) = 0 ∧
        H y (b y) = r y • b y + c y • w ∧
        ∀ t : 𝕜, ‖t - e‖ < g → 1 < Module.finrank 𝕜 (Module.End.eigenspace (H y).toLinearMap t) →
          t = r y ∧ c y = 0 := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r, c, b, hr, hc, hb₀, ar, ac, ab, sol⟩ := constrained_solution ha hs hu hw ho eu ew double
  let p := (x, e, (0 : 𝕜), u)
  let F := crossingSystem H u w
  have hi : Function.Injective (fderiv ℝ F p) := crossing_injective ha hs hu hw ho eu ew double
  have cf : ContDiffAt ℝ ω F p := crossing_analytic ha
  let j := fun z : X × 𝕜 => (z.1, z.2, c z.1, b z.1)
  have cj : ContinuousAt j (x, e) := continuousAt_fst.prodMk (continuousAt_snd.prodMk
    ((ac.continuousAt.comp (x := (x, e)) continuousAt_fst).prodMk
      (ab.continuousAt.comp (x := (x, e)) continuousAt_fst)))
  have hj : j (x, e) = p := by simp [j, hc, hb₀, p]
  have hn : ∀ᶠ z in 𝓝 (x, e), Function.Injective (fderiv ℝ F (j z)) :=
    (cf.analyticAt.fderiv.continuousAt.tendsto.comp
      (show Tendsto j (𝓝 (x, e)) (𝓝 p) by rw [← hj]; exact cj)).eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨g, hg, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, c, b, hr, hc, hb₀, ar, ac, ab, g, hg, ?_⟩
  filter_upwards [sol, hU, ha.eventually_analyticAt] with y hy hyU ay
  obtain ⟨hb, hwb, he⟩ := hy
  refine ⟨hb, hwb, he, ?_⟩
  intro t hnear hm
  obtain ⟨q, hq, eq, hperp⟩ := exists_perp w hm
  have hinj : Function.Injective (fderiv ℝ (crossingSystem H u w) (y, t, c y, b y)) :=
    hUV (a := (y, t)) ⟨hyU, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnear)⟩
  let a := inner 𝕜 u q
  have ident : ((0 : X), (0 : 𝕜), (0 : 𝕜), q) =
      (0, a * (r y - t), a * c y, a • b y) := by
    apply hinj
    rw [crossing_deriv ay, crossing_deriv ay]
    simp only [map_zero, zero_apply, add_zero, zero_smul, eq, sub_self, hperp,
      inner_smul_right, hb, hwb, mul_one, mul_zero, map_smul, he, smul_add, smul_smul,
      ← add_smul, show t * a + a * (r y - t) = a * r y by ring]
    rfl
  simp only [Prod.mk.injEq] at ident
  obtain ⟨_, h₁, h₂, h₃⟩ := ident
  have hnz : a ≠ 0 := fun h => hq (h₃.trans (by rw [h, zero_smul]))
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left hnz)).symm,
    (mul_eq_zero.mp h₂.symm).resolve_left hnz⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
private lemma constrained_derivative {r c : X → 𝕜} {b : X → E}
    (ha : AnalyticAt ℝ H x) (hs : (H x).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (he₀ : conj e = e) (hr : r x = e) (hb : b x = u) (ar : AnalyticAt ℝ r x)
    (ac : AnalyticAt ℝ c x) (ab : AnalyticAt ℝ b x)
    (he : ∀ᶠ y in 𝓝 x, H y (b y) = r y • b y + c y • w) (v : X) :
    fderiv ℝ r x v = inner 𝕜 u (fderiv ℝ H x v u) ∧
    fderiv ℝ c x v = inner 𝕜 w (fderiv ℝ H x v u) := by
  have db := ab.differentiableAt.hasFDerivAt
  have dH := (ContinuousLinearMap.restrictScalarsL 𝕜 E E ℝ ℝ).hasFDerivAt.comp x
    ha.differentiableAt.hasFDerivAt
  have dl := dH.clm_apply db
  have dr := (ar.differentiableAt.hasFDerivAt.smul db).add
    (ac.differentiableAt.hasFDerivAt.smul (hasFDerivAt_const (𝕜 := ℝ) w x))
  have hd := DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq he)) v
  change H x (fderiv ℝ b x v) + fderiv ℝ H x v (b x) =
    (r x • fderiv ℝ b x v + fderiv ℝ r x v • b x) +
      (c x • (0 : E) + fderiv ℝ c x v • w) at hd
  rw [hr, hb, smul_zero, zero_add] at hd
  have ho' : inner 𝕜 w u = 0 := inner_eq_zero_symm.mp ho
  have sym (z : E) : inner 𝕜 z (H x (fderiv ℝ b x v)) =
      inner 𝕜 (H x z) (fderiv ℝ b x v) := (hs z _).symm
  have h₁ := congrArg (inner 𝕜 u) hd
  have h₂ := congrArg (inner 𝕜 w) hd
  simp only [inner_add_right, sym, eu, ew, inner_smul_left, inner_smul_right,
    he₀, hu, hw, ho, ho', mul_one, mul_zero, add_zero, add_right_inj] at h₁ h₂
  exact ⟨h₁.symm, h₂.symm⟩

-- The correction along w is orthogonal to the constrained vector, so its
-- Rayleigh quotient is r even when the off-diagonal coupling is nonzero.
omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [FiniteDimensional ℝ E] in
private lemma constrained_real {T : E →L[𝕜] E} {r c : 𝕜} {a : E}
    (hs : T.toLinearMap.IsSymmetric) (hu : inner 𝕜 u a = 1)
    (hw : inner 𝕜 w a = 0) (ha : T a = r • a + c • w) :
    (RCLike.re r : 𝕜) = r := by
  have hn : a ≠ 0 := by
    rintro rfl
    simp at hu
  have eq : inner 𝕜 (T a) a = inner 𝕜 a (T a) := hs _ _
  rw [ha, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, hw, inner_eq_zero_symm.mp hw,
    mul_zero, mul_zero, add_zero, add_zero] at eq
  exact RCLike.conj_eq_iff_re.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr hn) eq)

/-- Local crossing equations with an eigenvector in a prescribed neighbourhood of u. -/
theorem localized_crossing_equations {e : ℝ} [FiniteDimensional 𝕜 E]
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = (e : 𝕜) • u) (ew : H x w = (e : 𝕜) • w)
    (double : ∀ b, H x b = (e : 𝕜) • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0)
    {U : Set E} (hU : U ∈ 𝓝 u) :
    ∃ f : X → ℝ × 𝕜, AnalyticAt ℝ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℝ f x v =
        (RCLike.re (inner 𝕜 u (fderiv ℝ H x v u)) - RCLike.re (inner 𝕜 w (fderiv ℝ H x v w)),
          inner 𝕜 w (fderiv ℝ H x v u))) ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y = 0 ↔
        ∃ t : ℝ, |t - e| < g ∧
          1 < Module.finrank 𝕜 (Module.End.eigenspace (H y).toLinearMap (t : 𝕜)) ∧
          ∃ a ∈ U, H y a = (t : 𝕜) • a := by
  have ho' : inner 𝕜 w u = 0 := inner_eq_zero_symm.mp ho
  have sym := hs.self_of_nhds
  obtain ⟨r, c, a, hr, hc, hax, ar, ac, aa, g, hg, ha'⟩ :=
    constrained_branch ha sym hu hw ho eu ew double
  obtain ⟨s, d, b, ht, hd, hbx, ats, ad, ab, l, hl, hb'⟩ :=
    constrained_branch ha sym hw hu ho' ew eu (fun q h h₁ h₂ => double q h h₂ h₁)
  let re : 𝕜 →L[ℝ] ℝ := RCLike.reCLM
  let f := fun y => (re (r y) - re (s y), c y)
  have are := (re.analyticAt _).comp ar
  have ase := (re.analyticAt _).comp ats
  have hpos := lt_min hg hl
  refine ⟨f, (are.sub ase).prod ac, by simp [f, hr, ht, hc], ?_, min g l, hpos, ?_⟩
  · intro v
    have du := constrained_derivative ha sym hu hw ho eu ew (RCLike.conj_ofReal e) hr hax ar ac aa
      (ha'.mono fun _ h => h.2.2.1) v
    have dw := constrained_derivative ha sym hw hu ho' ew eu (RCLike.conj_ofReal e) ht hbx ats ad ab
      (hb'.mono fun _ h => h.2.2.1) v
    have dr := re.hasFDerivAt.comp x ar.differentiableAt.hasFDerivAt
    have ds := re.hasFDerivAt.comp x ats.differentiableAt.hasFDerivAt
    have df := (dr.sub ds).prodMk ac.differentiableAt.hasFDerivAt
    rw [show fderiv ℝ f x = _ from df.fderiv]
    change (re (fderiv ℝ r x v) - re (fderiv ℝ s x v), fderiv ℝ c x v) = _
    rw [du.1, du.2, dw.1]
    rfl
  · have near : ∀ᶠ y in 𝓝 x, |re (r y) - e| < min g l :=
      (are.continuousAt.sub continuousAt_const).abs.eventually
        (gt_mem_nhds (by simpa [Function.comp_def, re, hr, RCLike.reCLM_apply] using hpos))
    have mem : ∀ᶠ y in 𝓝 x, a y ∈ U := aa.continuousAt.eventually (by rwa [hax] :
      ∀ᶠ z in 𝓝 (a x), z ∈ U)
    filter_upwards [near, hs, ha', hb', mem] with y hy hyS hay hby hmem
    obtain ⟨hua, hwa, ea, ra⟩ := hay
    obtain ⟨hwb, hub, eb, rb⟩ := hby
    constructor
    · intro hz
      have rr : (re (r y) : 𝕜) = r y := constrained_real hyS hua hwa ea
      have rs : (re (s y) : 𝕜) = s y := constrained_real hyS hwb hub eb
      have he : re (r y) = re (s y) := sub_eq_zero.mp (congrArg Prod.fst hz)
      have cz : c y = 0 := congrArg Prod.snd hz
      rw [cz, zero_smul, add_zero, ← rr] at ea
      rw [← rs, ← he] at eb
      have eq : inner 𝕜 (H y (a y)) (b y) = inner 𝕜 (a y) (H y (b y)) := hyS _ _
      have hau : inner 𝕜 (a y) u = 1 := by rw [← inner_conj_symm, hua, map_one]
      rw [ea, eb, inner_smul_left, RCLike.conj_ofReal, inner_add_right, inner_smul_right,
        inner_smul_right, hau, mul_one] at eq
      have dz : d y = 0 := by simpa using eq.symm
      rw [dz, zero_smul, add_zero] at eb
      exact ⟨re (r y), hy, repeated_of_vectors ea eb hua hub hwb, a y, hmem, ea⟩
    · rintro ⟨t, hnear, hm, _⟩
      have hn : ‖(t : 𝕜) - (e : 𝕜)‖ < min g l := by
        rwa [← RCLike.ofReal_sub, RCLike.norm_ofReal]
      obtain ⟨er, cz⟩ := ra t (lt_min_iff.mp hn).1 hm
      obtain ⟨es, _⟩ := rb t (lt_min_iff.mp hn).2 hm
      simp [f, ← er, ← es, cz]

private lemma crossing_equations {e : ℝ} [FiniteDimensional 𝕜 E]
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner 𝕜 u u = 1) (hw : inner 𝕜 w w = 1) (ho : inner 𝕜 u w = 0)
    (eu : H x u = (e : 𝕜) • u) (ew : H x w = (e : 𝕜) • w)
    (double : ∀ b, H x b = (e : 𝕜) • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0) :
    ∃ f : X → ℝ × 𝕜, AnalyticAt ℝ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℝ f x v =
        (RCLike.re (inner 𝕜 u (fderiv ℝ H x v u)) - RCLike.re (inner 𝕜 w (fderiv ℝ H x v w)),
          inner 𝕜 w (fderiv ℝ H x v u))) ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y = 0 ↔
        ∃ t : ℝ, |t - e| < g ∧
          1 < Module.finrank 𝕜 (Module.End.eigenspace (H y).toLinearMap (t : 𝕜)) := by
  obtain ⟨f, af, hf, df, g, hg, loc⟩ :=
    localized_crossing_equations ha hs hu hw ho eu ew double (U := Set.univ) univ_mem
  refine ⟨f, af, hf, df, g, hg, ?_⟩
  filter_upwards [loc] with y hy
  rw [hy]
  exact exists_congr fun t => and_congr_right fun _ =>
    ⟨And.left, fun h => ⟨h, 0, Set.mem_univ _, by simp⟩⟩

end Crossing

/-! ### Local zeros of analytic maps with independent derivatives -/

section Zeros

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma zero_isolated {f : Y → Y} {x : Y}
    (af : AnalyticAt ℝ f x) (hzero : f x = 0)
    (hi : ∀ v, fderiv ℝ f x v = 0 → v = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 ↔ y = x := by
  let : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let L := (fderiv ℝ f x).toLinearMap
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).mpr hi
  let iso := LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have dh : HasFDerivAt f iso.toContinuousLinearEquiv.toContinuousLinearMap x :=
    af.differentiableAt.hasFDerivAt
  have cf : ContDiffAt ℝ ω f x := af.contDiffAt
  have left := (cf.hasStrictFDerivAt dh (by decide)).eventually_left_inverse
  filter_upwards [left] with y hl
  constructor
  · intro h
    rw [h.trans hzero.symm] at hl
    exact hl.symm.trans left.self_of_nhds
  · rintro rfl
    exact hzero

-- Solve the equations for the last parameters while retaining the others.
private lemma zero_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X × Y → Y} {p : X × Y}
    (af : AnalyticAt ℝ f p) (hz : f p = 0)
    (hi : ∀ v, fderiv ℝ f p (0, v) = 0 → v = 0) :
    ∃ k : X → Y, AnalyticAt ℝ k p.1 ∧ k p.1 = p.2 ∧
      ∀ᶠ q in 𝓝 p, f q = 0 ↔ q.2 = k q.1 := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let F := fun q : X × Y => (q.1, f q)
  let L := (ContinuousLinearMap.fst ℝ X Y).prod (fderiv ℝ f p)
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v, w⟩ h
    change (v, fderiv ℝ f p (v, w)) = (0, 0) at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    rw [hi w h']
    rfl
  let iso := LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have df : HasFDerivAt F iso.toContinuousLinearEquiv.toContinuousLinearMap p :=
    hasFDerivAt_fst.prodMk af.differentiableAt.hasFDerivAt
  have cf : ContDiffAt ℝ ω F p := contDiffAt_fst.prodMk af.contDiffAt
  let G := cf.localInverse df (by decide)
  let path := fun z : X => (z, (0 : Y))
  have cp : ContDiffAt ℝ ω path p.1 := by unfold path; fun_prop
  have fp : F p = path p.1 := by simp [F, hz, path]
  have cg : ContDiffAt ℝ ω G (path p.1) := fp ▸ cf.to_localInverse df (by decide)
  have gp : G (path p.1) = p := by rw [← fp]; exact cf.localInverse_apply_image df (by decide)
  have left : ∀ᶠ q in 𝓝 p, G (F q) = q :=
    (cf.hasStrictFDerivAt df (by decide)).eventually_left_inverse
  have right : ∀ᶠ z in 𝓝 (path p.1), F (G z) = z :=
    fp ▸ (cf.hasStrictFDerivAt df (by decide)).eventually_right_inverse
  refine ⟨fun z => (G (path z)).2, (cg.comp _ cp).snd.analyticAt, congrArg Prod.snd gp, ?_⟩
  filter_upwards [left, (cp.continuousAt.comp (x := p) continuousAt_fst).eventually right]
    with q hl hr
  change F (G (path q.1)) = path q.1 at hr
  constructor
  · intro h
    have he : F q = path q.1 := Prod.ext rfl h
    rw [he] at hl
    exact congrArg Prod.snd hl.symm
  · intro h
    have ht := congrArg Prod.fst hr
    have he : G (path q.1) = q := Prod.ext ht h.symm
    rw [he] at hr
    exact congrArg Prod.snd hr

end Zeros

/-! ### Real symmetric families -/

section RealCrossing

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : X → E →L[ℝ] E} {x : X} {e : ℝ} {u w : E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]

/-- Near a real double eigenvalue in any finite dimension, multiplicity in a
fixed energy window is equivalent to two analytic equations. Their derivatives
are the diagonal difference and off-diagonal entry on the original eigenspace. -/
theorem double_eigenvalue_equations
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1) (ho : inner ℝ u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner ℝ u b = 0 → inner ℝ w b = 0 → b = 0) :
    ∃ f : X → ℝ × ℝ, AnalyticAt ℝ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℝ f x v =
        (inner ℝ u (fderiv ℝ H x v u) - inner ℝ w (fderiv ℝ H x v w),
          inner ℝ w (fderiv ℝ H x v u))) ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y = 0 ↔
        ∃ t : ℝ, |t - e| < g ∧
          1 < Module.finrank ℝ (Module.End.eigenspace (H y).toLinearMap t) := by
  exact crossing_equations (𝕜 := ℝ) (e := e) ha hs hu hw ho eu ew double

/-- If the two linearized splitting conditions are independent in two real
parameters, the double eigenvalue is isolated in parameter and energy. -/
theorem isolated_double_eigenvalue {H : ℝ × ℝ → E →L[ℝ] E} {x : ℝ × ℝ}
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1) (ho : inner ℝ u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner ℝ u b = 0 → inner ℝ w b = 0 → b = 0)
    (transverse : ∀ v : ℝ × ℝ,
      inner ℝ u (fderiv ℝ H x v u) = inner ℝ w (fderiv ℝ H x v w) →
      inner ℝ w (fderiv ℝ H x v u) = 0 → v = 0) :
    ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (∃ t : ℝ, |t - e| < g ∧ 1 < Module.finrank ℝ (Module.End.eigenspace (H y).toLinearMap t))
        ↔ y = x := by
  obtain ⟨f, af, hzero, df, g, hg, hf⟩ :=
    double_eigenvalue_equations ha hs hu hw ho eu ew double
  have hi (v) (hv : fderiv ℝ f x v = 0) : v = 0 := by
    change fderiv ℝ f x v = (0, 0) at hv
    rw [df, Prod.mk.injEq, sub_eq_zero] at hv
    exact transverse v hv.1 hv.2
  refine ⟨g, hg, ?_⟩
  filter_upwards [hf, zero_isolated af hzero hi] with y hy hl using hy.symm.trans hl

/-- If two controls split the doublet independently to first order, the
crossing locus is locally an analytic graph over all other parameters. -/
theorem double_eigenvalue_graph {H : X × ℝ × ℝ → E →L[ℝ] E} {x : X × ℝ × ℝ}
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1) (ho : inner ℝ u w = 0)
    (eu : H x u = e • u) (ew : H x w = e • w)
    (double : ∀ b, H x b = e • b → inner ℝ u b = 0 → inner ℝ w b = 0 → b = 0)
    (transverse : ∀ v : ℝ × ℝ,
      inner ℝ u (fderiv ℝ H x (0, v) u) = inner ℝ w (fderiv ℝ H x (0, v) w) →
      inner ℝ w (fderiv ℝ H x (0, v) u) = 0 → v = 0) :
    ∃ (k : X → ℝ × ℝ), AnalyticAt ℝ k x.1 ∧ k x.1 = x.2 ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (∃ t : ℝ, |t - e| < g ∧ 1 < Module.finrank ℝ (Module.End.eigenspace (H y).toLinearMap t))
          ↔ y.2 = k y.1 := by
  obtain ⟨f, af, hzero, df, g, hg, hf⟩ :=
    double_eigenvalue_equations ha hs hu hw ho eu ew double
  have hi (v) (hv : fderiv ℝ f x (0, v) = 0) : v = 0 := by
    change fderiv ℝ f x (0, v) = (0, 0) at hv
    rw [df, Prod.mk.injEq, sub_eq_zero] at hv
    exact transverse v hv.1 hv.2
  obtain ⟨k, ak, hk, hloc⟩ := zero_graph af hzero hi
  refine ⟨k, ak, hk, g, hg, ?_⟩
  filter_upwards [hf, hloc] with y hy hl using hy.symm.trans hl

/-- For a real analytic two-parameter family, if every repeated level at x
is a transverse double, there are no other nearby degeneracies at any energy. -/
theorem isolated_degeneracy {H : ℝ × ℝ → E →L[ℝ] E} {x : ℝ × ℝ}
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (generic : ∀ e : ℝ, 1 < Module.finrank ℝ (Module.End.eigenspace (H x).toLinearMap e) →
      ∃ u w, inner ℝ u u = 1 ∧ inner ℝ w w = 1 ∧ inner ℝ u w = 0 ∧
        H x u = e • u ∧ H x w = e • w ∧
        (∀ b, H x b = e • b → inner ℝ u b = 0 → inner ℝ w b = 0 → b = 0) ∧
        ∀ v : ℝ × ℝ, inner ℝ u (fderiv ℝ H x v u) = inner ℝ w (fderiv ℝ H x v w) →
          inner ℝ w (fderiv ℝ H x v u) = 0 → v = 0) :
    ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      1 < Module.finrank ℝ (Module.End.eigenspace (H y).toLinearMap t) → y = x := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0 : E) 1
  let K := S ×ˢ S
  have hc : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let r := fun (y : ℝ × ℝ) (p : E × E) => inner ℝ p.1 (H y p.1)
  let pair := fun (y : ℝ × ℝ) (p : E × E) =>
    inner ℝ p.1 p.2 = 0 ∧ H y p.1 = r y p • p.1 ∧ H y p.2 = r y p • p.2
  -- The second membership keeps the perturbed pair on the unit spheres.
  have hn : ∀ᶠ y in 𝓝 x, ∀ p ∈ K, p ∈ K → pair y p → y = x := by
    apply hc.eventually_forall_of_forall_eventually
    intro p hp
    have hu : ‖p.1‖ = 1 := by simpa [S] using hp.1
    have hw : ‖p.2‖ = 1 := by simpa [S] using hp.2
    have cH : ContinuousAt (fun z : (ℝ × ℝ) × E × E => H z.1) (x, p) :=
      ha.continuousAt.comp continuousAt_fst
    have cr : ContinuousAt (fun z : (ℝ × ℝ) × E × E => r z.1 z.2) (x, p) :=
      continuousAt_snd.fst.inner (𝕜 := ℝ) (cH.clm_apply continuousAt_snd.fst)
    by_cases h : pair x p
    · have hm := repeated_of_vectors h.2.1 h.2.2 (inner_self_eq_one_of_norm_eq_one hu)
        h.1 (inner_self_eq_one_of_norm_eq_one hw)
      obtain ⟨u, w, h₁, h₂, ho, eu, ew, hd, ht⟩ := generic (r x p) hm
      obtain ⟨g, hg, loc⟩ := isolated_double_eigenvalue ha hs h₁ h₂ ho eu ew hd ht
      have near : ∀ᶠ z : (ℝ × ℝ) × E × E in 𝓝 (x, p), |r z.1 z.2 - r x p| < g :=
        (cr.sub continuousAt_const).abs.eventually (gt_mem_nhds (by simpa [r] using hg))
      filter_upwards [near, continuousAt_fst.eventually loc] with z hz hloc
      intro hk hpair
      have h₃ : ‖z.2.1‖ = 1 := by simpa [S] using hk.1
      have h₄ : ‖z.2.2‖ = 1 := by simpa [S] using hk.2
      exact hloc.mp ⟨r z.1 z.2, hz, repeated_of_vectors hpair.2.1 hpair.2.2
        (inner_self_eq_one_of_norm_eq_one h₃) hpair.1 (inner_self_eq_one_of_norm_eq_one h₄)⟩
    · have diff : ContinuousAt (fun z : (ℝ × ℝ) × E × E =>
          (inner ℝ z.2.1 z.2.2, H z.1 z.2.1 - r z.1 z.2 • z.2.1,
            H z.1 z.2.2 - r z.1 z.2 • z.2.2)) (x, p) :=
        (continuousAt_snd.fst.inner (𝕜 := ℝ) continuousAt_snd.snd).prodMk
          (((cH.clm_apply continuousAt_snd.fst).sub (cr.smul continuousAt_snd.fst)).prodMk
            ((cH.clm_apply continuousAt_snd.snd).sub (cr.smul continuousAt_snd.snd)))
      have ne : (inner ℝ p.1 p.2, H x p.1 - r x p • p.1, H x p.2 - r x p • p.2) ≠
          (0, 0, 0) := by simpa [pair, sub_eq_zero] using h
      have nz := diff.eventually_ne ne
      filter_upwards [nz] with z hz
      exact fun _ he => False.elim (hz (by simpa [pair, sub_eq_zero] using he))
  filter_upwards [hn] with y hy
  intro t ht
  obtain ⟨a, ha, ea, _⟩ := exists_unit_eigenvector_perp 0 ht
  obtain ⟨b, hb, eb, ho⟩ := exists_unit_eigenvector_perp a ht
  have h : r y (a, b) = t := by
    simp only [r, ea, inner_smul_right, inner_self_eq_one_of_norm_eq_one ha, mul_one]
  have hk : (a, b) ∈ K := ⟨by simpa [S] using ha, by simpa [S] using hb⟩
  apply hy (a, b) hk hk
  exact ⟨ho, h.symm ▸ ea, h.symm ▸ eb⟩

end RealCrossing

/-! ### Complex Hermitian families -/

section HermitianCrossing

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : X → E →L[ℂ] E} {x : X} {e : ℝ} {u w : E}

variable [FiniteDimensional ℂ E] [FiniteDimensional ℝ X]

/-- Near a Hermitian double eigenvalue in any finite dimension, multiplicity in a
fixed energy window is equivalent to three real-analytic equations. Their derivatives
are the diagonal difference and off-diagonal entry on the original eigenspace. -/
theorem hermitian_double_eigenvalue_equations
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℂ u u = 1) (hw : inner ℂ w w = 1) (ho : inner ℂ u w = 0)
    (eu : H x u = (e : ℂ) • u) (ew : H x w = (e : ℂ) • w)
    (double : ∀ b, H x b = (e : ℂ) • b → inner ℂ u b = 0 → inner ℂ w b = 0 → b = 0) :
    ∃ f : X → ℝ × ℂ, AnalyticAt ℝ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℝ f x v =
        ((inner ℂ u (fderiv ℝ H x v u)).re - (inner ℂ w (fderiv ℝ H x v w)).re,
          inner ℂ w (fderiv ℝ H x v u))) ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x, f y = 0 ↔
        ∃ t : ℝ, |t - e| < g ∧
          1 < Module.finrank ℂ (Module.End.eigenspace (H y).toLinearMap (t : ℂ)) := by
  let : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  exact crossing_equations (𝕜 := ℂ) (e := e) ha hs hu hw ho eu ew double

/-- If the linearized splitting conditions are independent in three real
parameters, the double eigenvalue is isolated in parameter and energy. -/
theorem isolated_hermitian_double_eigenvalue {H : ℝ × ℂ → E →L[ℂ] E} {x : ℝ × ℂ}
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℂ u u = 1) (hw : inner ℂ w w = 1) (ho : inner ℂ u w = 0)
    (eu : H x u = (e : ℂ) • u) (ew : H x w = (e : ℂ) • w)
    (double : ∀ b, H x b = (e : ℂ) • b → inner ℂ u b = 0 → inner ℂ w b = 0 → b = 0)
    (transverse : ∀ v : ℝ × ℂ,
      (inner ℂ u (fderiv ℝ H x v u)).re = (inner ℂ w (fderiv ℝ H x v w)).re →
      inner ℂ w (fderiv ℝ H x v u) = 0 → v = 0) :
    ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (∃ t : ℝ, |t - e| < g ∧
        1 < Module.finrank ℂ (Module.End.eigenspace (H y).toLinearMap (t : ℂ)))
        ↔ y = x := by
  obtain ⟨f, af, hzero, df, g, hg, hf⟩ :=
    hermitian_double_eigenvalue_equations ha hs hu hw ho eu ew double
  have hi (v) (hv : fderiv ℝ f x v = 0) : v = 0 := by
    change fderiv ℝ f x v = (0, 0) at hv
    rw [df, Prod.mk.injEq, sub_eq_zero] at hv
    exact transverse v hv.1 hv.2
  refine ⟨g, hg, ?_⟩
  filter_upwards [hf, zero_isolated af hzero hi] with y hy hl using hy.symm.trans hl

/-- If three real controls split the doublet independently to first order, the
crossing locus is locally an analytic graph over all other parameters. -/
theorem hermitian_double_eigenvalue_graph {H : X × ℝ × ℂ → E →L[ℂ] E} {x : X × ℝ × ℂ}
    (ha : AnalyticAt ℝ H x) (hs : ∀ᶠ y in 𝓝 x, (H y).toLinearMap.IsSymmetric)
    (hu : inner ℂ u u = 1) (hw : inner ℂ w w = 1) (ho : inner ℂ u w = 0)
    (eu : H x u = (e : ℂ) • u) (ew : H x w = (e : ℂ) • w)
    (double : ∀ b, H x b = (e : ℂ) • b → inner ℂ u b = 0 → inner ℂ w b = 0 → b = 0)
    (transverse : ∀ v : ℝ × ℂ,
      (inner ℂ u (fderiv ℝ H x (0, v) u)).re = (inner ℂ w (fderiv ℝ H x (0, v) w)).re →
      inner ℂ w (fderiv ℝ H x (0, v) u) = 0 → v = 0) :
    ∃ (k : X → ℝ × ℂ), AnalyticAt ℝ k x.1 ∧ k x.1 = x.2 ∧
      ∃ g > (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (∃ t : ℝ, |t - e| < g ∧
          1 < Module.finrank ℂ (Module.End.eigenspace (H y).toLinearMap (t : ℂ)))
          ↔ y.2 = k y.1 := by
  obtain ⟨f, af, hzero, df, g, hg, hf⟩ :=
    hermitian_double_eigenvalue_equations ha hs hu hw ho eu ew double
  have hi (v) (hv : fderiv ℝ f x (0, v) = 0) : v = 0 := by
    change fderiv ℝ f x (0, v) = (0, 0) at hv
    rw [df, Prod.mk.injEq, sub_eq_zero] at hv
    exact transverse v hv.1 hv.2
  obtain ⟨k, ak, hk, hloc⟩ := zero_graph af hzero hi
  refine ⟨k, ak, hk, g, hg, ?_⟩
  filter_upwards [hf, hloc] with y hy hl using hy.symm.trans hl

end HermitianCrossing

end QM.Finite
