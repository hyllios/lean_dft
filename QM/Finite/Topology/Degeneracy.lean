/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.ConicalIntersection
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A finite cover of the degeneracy set

## Main results

* `RegularEquationsAt.chart` constructs a local analytic chart with the stated codimension.
* `finite_degeneracy_cover` covers every repeated eigenvalue, of any multiplicity,
  by finitely many regular analytic zero sets of real codimension two or three.
-/

namespace QM.Finite

open Filter Topology InnerProductSpace Module
open scoped ComplexConjugate ContDiff

section Regular

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local defining equations for an embedded real-analytic submanifold of
codimension `finrank ℝ Y` in a finite-dimensional real space. -/
def RegularEquationsAt (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set X) (x : X) : Prop :=
  ∃ f : X → Y, AnalyticAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0

variable [FiniteDimensional ℝ Y]

-- Restrict to a right inverse at the base point. The resulting square
-- derivative stays injective, hence surjective, nearby.
private lemma regular_near {S : Set X} {x : X} (h : RegularEquationsAt Y S x) :
    ∀ᶠ y in 𝓝 x, RegularEquationsAt Y S y := by
  obtain ⟨f, hf, hs, loc⟩ := h
  obtain ⟨g, hg⟩ := (fderiv ℝ f x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let G := g.toContinuousLinearMap
  have hi : Function.Injective ((fderiv ℝ f x).comp G) := by
    change Function.Injective ((fderiv ℝ f x).toLinearMap.comp g)
    rw [hg]
    exact Function.injective_id
  have hc : ContinuousAt (fun y => (fderiv ℝ f y).comp G) x :=
    hf.fderiv.continuousAt.clm_comp continuousAt_const
  have hn : ∀ᶠ y in 𝓝 x, Function.Injective ((fderiv ℝ f y).comp G) :=
    hc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  filter_upwards [hf.eventually_analyticAt, hn, eventually_eventually_nhds.mpr loc]
    with y hy hiy ly
  refine ⟨f, hy, ?_, ly⟩
  have sur := (LinearMap.injective_iff_surjective
    (f := ((fderiv ℝ f y).comp G).toLinearMap)).mp hiy
  exact fun z => (sur z).elim fun v hv => ⟨G v, hv⟩

private def regularPart (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set X) : Set X := {x | x ∈ S ∧ RegularEquationsAt Y S x}

private lemma regular_part {S : Set X} {x : X} (h : x ∈ regularPart Y S) :
    RegularEquationsAt Y (regularPart Y S) x := by
  have hn := regular_near h.2
  obtain ⟨f, hf, hs, loc⟩ := h.2
  refine ⟨f, hf, hs, ?_⟩
  filter_upwards [hn, loc] with y hy ly
  exact ⟨fun h => ly.mp h.1, fun h => ⟨ly.mpr h, hy⟩⟩

/-- Straighten the local equations by an analytic change of coordinates.
Rank-nullity computes the codimension of the resulting linear subspace. -/
theorem RegularEquationsAt.chart [FiniteDimensional ℝ X] {S : Set X} {x : X}
    (h : RegularEquationsAt Y S x) :
    ∃ (P : Submodule ℝ X) (F G : X → X),
      finrank ℝ P + finrank ℝ Y = finrank ℝ X ∧
      AnalyticAt ℝ F x ∧ AnalyticAt ℝ G (F x) ∧
      (∀ᶠ z in 𝓝 (F x), F (G z) = z) ∧
      ∀ᶠ y in 𝓝 x, G (F y) = y ∧ (y ∈ S ↔ F y ∈ P) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨f, hf, hs, loc⟩ := h
  let D := fderiv ℝ f x
  have full : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_rightInverse_of_surjective full
  let G := g.toContinuousLinearMap
  let F := fun y => y + G (f y - D y)
  have af : AnalyticAt ℝ F x :=
    analyticAt_id.add ((G.analyticAt _).comp (hf.sub (D.analyticAt x)))
  have df : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap x := by
    have d : HasFDerivAt (fun y => f y - D y) (0 : X →L[ℝ] Y) x := by
      simpa only [D, sub_self] using! hf.differentiableAt.hasFDerivAt.sub D.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using!
      (hasFDerivAt_id x).add (G.hasFDerivAt.comp x d)
  have cf : ContDiffAt ℝ ω F x := af.contDiffAt
  have inv := cf.hasStrictFDerivAt df (by decide)
  refine ⟨LinearMap.ker D.toLinearMap, F, cf.localInverse df (by decide), ?_, af,
    (cf.to_localInverse df (by decide)).analyticAt, inv.eventually_right_inverse, ?_⟩
  · have eq := D.toLinearMap.finrank_range_add_finrank_ker
    rwa [full, finrank_top, add_comm] at eq
  · filter_upwards [loc, inv.eventually_left_inverse] with y hy ly
    refine ⟨ly, ?_⟩
    have right (v : Y) : D (G v) = v := DFunLike.congr_fun hg v
    change y ∈ S ↔ D (y + G (f y - D y)) = 0
    rw [map_add, right, add_sub_cancel, hy]

end Regular

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The real vector space of self-adjoint operators over either scalar field. -/
def symmetricSpace (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] : Submodule ℝ (E →L[𝕜] E) where
  carrier := {T | T.toLinearMap.IsSymmetric}
  zero_mem' := by intro x y; simp
  add_mem' := fun {A B} hA hB => LinearMap.IsSymmetric.add hA hB
  smul_mem' := by
    intro r A hA x y
    change inner 𝕜 (r • A x) y = inner 𝕜 x (r • A y)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    exact congrArg ((r : 𝕜) * ·) (hA x y)

local notation "𝓗" => (symmetricSpace 𝕜 E)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
private lemma nonorthogonal {u v : E} (hu : ‖u‖ = 1) (hv : dist v u < 1) :
    inner 𝕜 u v ≠ 0 := by
  intro h
  have b := norm_inner_le_norm (𝕜 := 𝕜) u (v - u)
  rw [inner_sub_right, h, inner_self_eq_one_of_norm_eq_one hu, zero_sub, norm_neg, norm_one,
    hu, one_mul, ← dist_eq_norm] at b
  exact hv.not_ge b

variable [FiniteDimensional 𝕜 E]

include 𝕜 in
private lemma unit_net :
    ∃ V : Set E, V.Finite ∧ ∀ u : E, ‖u‖ = 1 → ∃ v ∈ V, dist u v < 1 / 4 := by
  let : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨V, _, hV, cover⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : E) 1)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨V, hV, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (cover
    (show u ∈ Metric.sphere (0 : E) 1 by simpa using hu))
  obtain ⟨h, hd⟩ := Set.mem_iUnion.mp hv
  exact ⟨v, h, hd⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
private lemma double_basis {T : E →L[𝕜] E} {t : 𝕜}
    (ht : finrank 𝕜 (End.eigenspace T.toLinearMap t) = 2) :
    ∃ u w, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner 𝕜 u w = 0 ∧ T u = t • u ∧ T w = t • w ∧
      ∀ b, T b = t • b → inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0 := by
  have h : 1 < finrank 𝕜 (End.eigenspace T.toLinearMap t) := by omega
  obtain ⟨u, hu, eu, _⟩ := exists_unit_eigenvector_perp 0 h
  obtain ⟨w, hw, ew, ho⟩ := exists_unit_eigenvector_perp u h
  refine ⟨u, w, hu, hw, ho, eu, ew, ?_⟩
  let S := End.eigenspace T.toLinearMap t
  let L := ((innerSL 𝕜 u).toLinearMap.prod (innerSL 𝕜 w).toLinearMap).comp S.subtype
  have hs : Function.Surjective L := by
    rintro ⟨r, s⟩
    refine ⟨⟨r • u + s • w, End.mem_eigenspace_iff.mpr ?_⟩, ?_⟩
    · change T _ = _
      rw [map_add, map_smul, map_smul, eu, ew, smul_add, smul_comm r, smul_comm s]
    · change (inner 𝕜 u (r • u + s • w), inner 𝕜 w (r • u + s • w)) = _
      simp [inner_add_right, inner_smul_right, ho, inner_eq_zero_symm.mp ho,
        hu, hw]
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [S, ht, finrank_prod])).mpr hs
  intro b hb h₁ h₂
  have hz : (⟨b, End.mem_eigenspace_iff.mpr hb⟩ : S) = 0 :=
    hi (by rw [map_zero]; exact Prod.ext h₁ h₂)
  exact congrArg Subtype.val hz

-- A rank-one shift cuts out one hyperplane from a chosen eigenspace.
private noncomputable def shift (v : E) : 𝓗 :=
  ⟨rankOne 𝕜 v v, by
    let : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
private lemma cut_dimension {S R : Submodule 𝕜 E} {u v : E} (eu : u ∈ S)
    (hv : inner 𝕜 u v ≠ 0) (he : ∀ b : E, b ∈ R ↔ b ∈ S ∧ inner 𝕜 v b = 0) :
    finrank 𝕜 R < finrank 𝕜 S ∧ finrank 𝕜 S ≤ finrank 𝕜 R + 1 := by
  constructor
  · apply Submodule.finrank_lt_finrank_of_lt
    refine ⟨fun b hb => ((he b).mp hb).1, fun h => hv ?_⟩
    exact inner_eq_zero_symm.mp ((he u).mp (h eu)).2
  · let L := (innerSL 𝕜 v).toLinearMap.comp S.subtype
    let i : LinearMap.ker L →ₗ[𝕜] R := (S.subtype.comp (LinearMap.ker L).subtype).codRestrict R
      (fun b => (he _).mpr ⟨b.val.property, b.property⟩)
    have hi : Function.Injective i := by
      intro a b h
      have hh := congrArg (fun z : R => (z : E)) h
      exact Subtype.ext (Subtype.ext hh)
    have b := LinearMap.finrank_le_finrank_of_injective hi
    have d := (LinearMap.range L).finrank_le
    rw [finrank_self] at d
    calc
      _ = finrank 𝕜 (LinearMap.range L) + finrank 𝕜 (LinearMap.ker L) :=
        L.finrank_range_add_finrank_ker.symm
      _ ≤ 1 + finrank 𝕜 R := Nat.add_le_add d b
      _ = _ := Nat.add_comm _ _

private lemma shift_dimension (T : 𝓗) {e : ℝ} {u v : E}
    (eu : T.val u = (e : 𝕜) • u) (hv : inner 𝕜 u v ≠ 0) :
    let S := End.eigenspace T.val.toLinearMap (e : 𝕜)
    let R := End.eigenspace (T + shift v).val.toLinearMap (e : 𝕜)
    finrank 𝕜 R < finrank 𝕜 S ∧ finrank 𝕜 S ≤ finrank 𝕜 R + 1 := by
  intro S R
  have he (b : E) : b ∈ R ↔ b ∈ S ∧ inner 𝕜 v b = 0 := by
    simp only [R, S, End.mem_eigenspace_iff]
    change T.val b + inner 𝕜 v b • v = (e : 𝕜) • b ↔
      T.val b = (e : 𝕜) • b ∧ inner 𝕜 v b = 0
    constructor
    · intro hb
      have sym : inner 𝕜 u (T.val b) = inner 𝕜 (T.val u) b := (T.property u b).symm
      have h := congrArg (inner 𝕜 u) hb
      rw [inner_add_right, sym, eu, inner_smul_left, RCLike.conj_ofReal, inner_smul_right,
        inner_smul_right, add_eq_left] at h
      have hz := (mul_eq_zero.mp h).resolve_right hv
      exact ⟨by simpa only [hz, zero_smul, add_zero] using hb, hz⟩
    · rintro ⟨h, hz⟩
      rw [hz, zero_smul, add_zero, h]
  exact cut_dimension (End.mem_eigenspace_iff.mpr eu) hv he

-- A finite list works simultaneously for every operator and energy.
private lemma finite_shifts (n : ℕ) :
    ∃ D : Set 𝓗, D.Finite ∧ ∀ (T : 𝓗) (e : ℝ),
      1 < finrank 𝕜 (End.eigenspace T.val.toLinearMap (e : 𝕜)) →
      finrank 𝕜 (End.eigenspace T.val.toLinearMap (e : 𝕜)) ≤ n →
      ∃ B ∈ D, finrank 𝕜 (End.eigenspace (T + B).val.toLinearMap (e : 𝕜)) = 2 := by
  induction n with
  | zero =>
    exact ⟨∅, Set.finite_empty, fun _ _ h h' => by omega⟩
  | succ n ih =>
    obtain ⟨D, hD, reduce⟩ := ih
    obtain ⟨V, hV, net⟩ := unit_net (𝕜 := 𝕜) (E := E)
    let addShift := fun (v : E) (B : 𝓗) => shift v + B
    refine ⟨insert 0 (Set.image2 addShift V D), (hV.image2 addShift hD).insert _,
      fun T e hm hn => ?_⟩
    by_cases h : finrank 𝕜 (End.eigenspace T.val.toLinearMap (e : 𝕜)) = 2
    · exact ⟨0, Set.mem_insert _ _, by rwa [add_zero]⟩
    obtain ⟨u, hu, eu, _⟩ := exists_unit_eigenvector_perp 0 hm
    obtain ⟨v, hv, d⟩ := net u hu
    have hvu : dist v u < 1 := by rw [dist_comm]; linarith
    obtain ⟨hlt, hle⟩ := shift_dimension T eu (nonorthogonal hu hvu)
    obtain ⟨B, hB, hred⟩ := reduce (T + shift v) e (by omega) (by omega)
    exact ⟨addShift v B, Set.mem_insert_of_mem _ ⟨v, hv, B, hB, rfl⟩,
      by rw [show T + addShift v B = T + shift v + B from (add_assoc _ _ _).symm]
         exact hred⟩

-- Mark a repeated eigenvalue by requiring a vector in a small ball. A single
-- such ball cannot meet eigenspaces at different energies for the same operator.
private def marked (B : 𝓗) (v : E) : Set 𝓗 :=
  {T | ∃ t : ℝ, 1 < finrank 𝕜 (End.eigenspace (T + B).val.toLinearMap (t : 𝕜)) ∧
    ∃ a ∈ Metric.ball v (1 / 4), (T + B).val a = (t : 𝕜) • a}

private lemma marked_energy {T B : 𝓗} {e : ℝ} {u v : E} (hu : ‖u‖ = 1)
    (eu : (T + B).val u = (e : 𝕜) • u) (hv : dist u v < 1 / 4)
    {g : ℝ} (hg : 0 < g) :
    ∀ᶠ A in 𝓝 T, ∀ a ∈ Metric.closedBall v (1 / 4), ∀ t : ℝ,
      (A + B).val a = (t : 𝕜) • a → |t - e| < g := by
  let : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro a ha
  have hau : dist a u < 1 := by
    rw [Metric.mem_closedBall] at ha
    linarith [dist_triangle a v u, dist_comm v u]
  have hn := nonorthogonal (𝕜 := 𝕜) hu hau
  let r := fun p : 𝓗 × E => inner 𝕜 u ((p.1 + B).val p.2) / inner 𝕜 u p.2
  have cr : ContinuousAt r (T, a) := by
    have ca : Continuous (fun p : 𝓗 × E => (p.1 + B).val) :=
      continuous_subtype_val.comp (continuous_fst.add continuous_const)
    exact ((continuous_const.inner (𝕜 := 𝕜) (ca.clm_apply continuous_snd)).continuousAt).div
      (continuous_const.inner (𝕜 := 𝕜) continuous_snd).continuousAt hn
  have hr : r (T, a) = (e : 𝕜) := by
    have sym : inner 𝕜 u ((T + B).val a) = inner 𝕜 ((T + B).val u) a :=
      ((T + B).property u a).symm
    change inner 𝕜 u ((T + B).val a) / inner 𝕜 u a = _
    rw [sym, eu, inner_smul_left, RCLike.conj_ofReal, mul_div_cancel_right₀ _ hn]
  have close : ∀ᶠ p in 𝓝 (T, a), ‖r p - (e : 𝕜)‖ < g :=
    (cr.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa [hr] using hg))
  have nh : ∀ᶠ p : 𝓗 × E in 𝓝 (T, a), inner 𝕜 u p.2 ≠ 0 :=
    (continuous_const.inner (𝕜 := 𝕜) continuous_snd).continuousAt.eventually_ne hn
  filter_upwards [close, nh] with p hp hnp
  intro t ht
  have he : r p = (t : 𝕜) := by
    unfold r
    rw [ht, inner_smul_right, mul_div_cancel_right₀ _ hnp]
  rwa [he, ← RCLike.ofReal_sub, RCLike.norm_ofReal] at hp

-- Any desired diagonal difference and off-diagonal entry can be prescribed
-- by a self-adjoint perturbation supported on the two eigenvectors.
private lemma splitting_onto {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (ho : inner 𝕜 u w = 0) :
    Function.Surjective (fun A : 𝓗 =>
      (RCLike.re (inner 𝕜 u (A.val u)) - RCLike.re (inner 𝕜 w (A.val w)),
        inner 𝕜 w (A.val u))) := by
  rintro ⟨r, z⟩
  let : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let C : 𝓗 := ⟨rankOne 𝕜 (z • w) u + rankOne 𝕜 u (z • w), by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    simp [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, add_comm]⟩
  let A : 𝓗 := r • shift u + C
  have au : A.val u = (r : 𝕜) • u + z • w := by
    change r • (inner 𝕜 u u • u) +
      (inner 𝕜 u u • (z • w) + inner 𝕜 (z • w) u • u) = _
    rw [inner_smul_left, inner_eq_zero_symm.mp ho, inner_self_eq_one_of_norm_eq_one hu,
      mul_zero, zero_smul, add_zero, one_smul, one_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have aw : inner 𝕜 w (A.val w) = 0 := by
    change inner 𝕜 w (r • (inner 𝕜 u w • u) +
      (inner 𝕜 u w • (z • w) + inner 𝕜 (z • w) w • u)) = 0
    simp [ho, inner_smul_right, inner_eq_zero_symm.mp ho]
  refine ⟨A, ?_⟩
  simp only [au, aw, inner_add_right, inner_smul_right, ho, inner_eq_zero_symm.mp ho,
    inner_self_eq_one_of_norm_eq_one hu, inner_self_eq_one_of_norm_eq_one hw,
    mul_one, mul_zero, add_zero, zero_add, RCLike.ofReal_re, map_zero, sub_zero]

private lemma affine_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (b : Y) (x : X) :
    AnalyticAt ℝ (fun y => L y + b) x ∧ fderiv ℝ (fun y => L y + b) x = L :=
  ⟨(L.analyticAt x).add analyticAt_const, (L.hasFDerivAt.add_const b).fderiv⟩

private lemma marked_regular {T B : 𝓗} {e : ℝ} {u w v : E}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (ho : inner 𝕜 u w = 0)
    (eu : (T + B).val u = (e : 𝕜) • u) (ew : (T + B).val w = (e : 𝕜) • w)
    (double : ∀ b, (T + B).val b = (e : 𝕜) • b →
      inner 𝕜 u b = 0 → inner 𝕜 w b = 0 → b = 0)
    (hv : dist u v < 1 / 4) :
    RegularEquationsAt (ℝ × 𝕜) (marked B v) T := by
  let : FiniteDimensional ℝ E := Module.Finite.trans 𝕜 E
  let : FiniteDimensional ℝ (E →L[𝕜] E) := Module.Finite.trans 𝕜 _
  let L : 𝓗 →L[ℝ] (E →L[𝕜] E) := (symmetricSpace 𝕜 E).subtypeL
  let H := fun A : 𝓗 => (A + B).val
  obtain ⟨ha, dh⟩ := affine_deriv L B.val T
  change AnalyticAt ℝ H T at ha
  change fderiv ℝ H T = L at dh
  have hs : ∀ᶠ A in 𝓝 T, (H A).toLinearMap.IsSymmetric := .of_forall fun A => (A + B).property
  obtain ⟨f, af, _, df, g, hg, loc⟩ :=
    localized_crossing_equations (e := e) ha hs (inner_self_eq_one_of_norm_eq_one hu)
      (inner_self_eq_one_of_norm_eq_one hw) ho eu ew double (Metric.isOpen_ball.mem_nhds hv)
  refine ⟨f, af, ?_, ?_⟩
  · intro p
    obtain ⟨A, hA⟩ := splitting_onto hu hw ho p
    exact ⟨A, by rw [df, dh]; exact hA⟩
  · filter_upwards [loc, marked_energy hu eu hv hg] with A he close
    rw [he]
    exact ⟨fun ⟨t, hm, a, ha, ea⟩ =>
      ⟨t, close a (Metric.ball_subset_closedBall ha) t ea, hm, a, ha, ea⟩,
      fun ⟨t, _, hm, h⟩ => ⟨t, hm, h⟩⟩

-- Pull the regular pieces back along each of the finitely many translations.
private theorem cover_real_energies :
    ∃ C : Set (Set 𝓗), C.Finite ∧
      (∀ S ∈ C, ∀ T ∈ S, RegularEquationsAt (ℝ × 𝕜) S T) ∧
      ∀ (T : 𝓗) (e : ℝ), 1 < finrank 𝕜 (End.eigenspace T.val.toLinearMap (e : 𝕜)) →
        T ∈ ⋃₀ C := by
  obtain ⟨V, hV, net⟩ := unit_net (𝕜 := 𝕜) (E := E)
  obtain ⟨D, hD, reduce⟩ := finite_shifts (𝕜 := 𝕜) (E := E) (finrank 𝕜 E)
  let piece := fun (B : 𝓗) (v : E) => regularPart (ℝ × 𝕜) (marked B v)
  refine ⟨Set.image2 piece D V, hD.image2 piece hV, ?_, ?_⟩
  · rintro S ⟨B, _, v, _, rfl⟩ T h
    exact regular_part h
  · intro T e hm
    obtain ⟨B, hB, htwo⟩ := reduce T e hm (Submodule.finrank_le _)
    obtain ⟨u, w, hu, hw, ho, eu, ew, double⟩ := double_basis htwo
    obtain ⟨v, hv, d⟩ := net u hu
    exact ⟨piece B v, ⟨B, hB, v, hv, rfl⟩,
      ⟨e, by omega, u, d, eu⟩, marked_regular hu hw ho eu ew double d⟩

/-- The non-crossing rule. The closed degeneracy set, including all higher
multiplicities, lies in a finite union of analytic submanifolds. The covering
sets can contain operators with simple spectra. -/
theorem finite_degeneracy_cover :
    let M := {T : 𝓗 | ∃ e : 𝕜, 1 < finrank 𝕜 (End.eigenspace T.val.toLinearMap e)}
    IsClosed M ∧ ∃ C : Set (Set 𝓗), C.Finite ∧ M ⊆ ⋃₀ C ∧
      ∀ S ∈ C, ∀ T ∈ S, RegularEquationsAt (ℝ × 𝕜) S T := by
  intro M
  obtain ⟨C, hC, reg, cover⟩ := cover_real_energies (𝕜 := 𝕜) (E := E)
  refine ⟨isClosed_repeated_eigenvalue.preimage continuous_subtype_val, C, hC, ?_, reg⟩
  rintro T ⟨e, he⟩
  obtain ⟨u, hu, eu, _⟩ := exists_unit_eigenvector_perp 0 he
  have eq : inner 𝕜 (T.val u) u = inner 𝕜 u (T.val u) := T.property u u
  rw [eu, inner_smul_left, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu,
    mul_one, mul_one] at eq
  apply cover T (RCLike.re e)
  rwa [RCLike.conj_eq_iff_re.mp eq]

end QM.Finite
