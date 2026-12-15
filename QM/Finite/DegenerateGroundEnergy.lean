/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Gibbs
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Lowest energy near a degenerate ground space

## Main results

* `degenerate_ground_quadratic` computes the one-sided second-order shift from
  the lowest eigenvalue of the compressed reduced-resolvent operator.
-/
namespace QM.Finite

open Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

private noncomputable abbrev scalar (d : Type*) [Fintype d] [DecidableEq d] (r : ℝ) :=
  algebraMap ℝ (Matrix d d ℂ) r

private lemma threshold [Nonempty d] {A : Matrix d d ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (A - scalar d r).PosSemidef ↔ r ≤ groundEnergy A := by
  rw [← Matrix.le_iff, algebraMap_le_iff_le_spectrum hA.isSelfAdjoint, groundEnergy_eq hA,
    Finset.le_inf'_iff, hA.spectrum_real_eq_range_eigenvalues]
  simp

omit [Fintype d] [DecidableEq d] in
/-- Hermitian matrices close enough to a positive definite limit remain positive definite. -/
lemma eventually_posDef [Finite d] {α : Type*} {l : Filter α} {M : α → Matrix d d ℂ}
    {D : Matrix d d ℂ} (hD : D.PosDef) (h : Tendsto M l (𝓝 D))
    (hM : ∀ᶠ t in l, (M t).IsHermitian) : ∀ᶠ t in l, (M t).PosDef := by
  classical
  let := Fintype.ofFinite d
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Eventually.of_forall fun t => by
      have he : M t = 1 := Subsingleton.elim _ _
      rw [he]; exact PosDef.one
  obtain ⟨r, hr, hle⟩ := (CFC.exists_pos_algebraMap_le_iff D hD.isHermitian.isSelfAdjoint).2
    fun _ hx => hD.isStrictlyPositive.spectrum_pos hx
  have hn : Tendsto (fun t => ‖D - M t‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D)).sub h).norm
  filter_upwards [hn.eventually_lt_const (half_pos hr), hM] with t ht htM
  have hb := IsSelfAdjoint.le_algebraMap_norm_self (D - M t)
    (hD.isHermitian.sub htM).isSelfAdjoint
  have hm : scalar d (r/2) ≤ M t := by
    have hh : scalar d ‖D - M t‖ ≤ scalar d (r/2) := by
      simp only [scalar, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right ht.le zero_le_one
    have ha := hb.trans hh
    have he : scalar d r = scalar d (r/2) + scalar d (r/2) := by
      rw [← map_add]; congr 1; ring
    change scalar d r ≤ D at hle
    rw [he] at hle
    exact le_of_add_le_add_left (a := scalar d (r/2)) (hle.trans (sub_le_iff_le_add.mp ha))
  have hs : (scalar d (r/2)).PosDef := by
    rw [scalar, Algebra.algebraMap_eq_smul_one]
    exact PosDef.one.smul (half_pos hr)
  exact (hs.isStrictlyPositive.of_le hm).posDef

private lemma posDef_sub_scalar [Nonempty d] {K : Matrix d d ℂ} (hK : K.IsHermitian)
    {r : ℝ} (hr : r < groundEnergy K) : (K - scalar d r).PosDef := by
  apply ((threshold hK r).2 hr.le).posDef_iff_isUnit.2
  have hn : r ∉ spectrum ℝ K := by
    rw [hK.spectrum_real_eq_range_eigenvalues]
    rintro ⟨i, rfl⟩
    exact (not_lt_of_ge ((groundEnergy_eq hK).trans_le (Finset.inf'_le _ (Finset.mem_univ i)))) hr
  change ¬ ¬ IsUnit (scalar d r - K) at hn
  simpa only [neg_sub] using (not_not.mp hn).neg

omit [Fintype d] [DecidableEq d] in
private lemma schur {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix d d ℂ) (B : Matrix d q ℂ) {D : Matrix q q ℂ} (hD : D.PosDef) :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ (A - B * D⁻¹ * Bᴴ).PosSemidef := by
  let := hD.isUnit.invertible
  exact PosDef.fromBlocks₂₂ A B hD

omit [Fintype d] [DecidableEq d] in
private lemma psd_smul {M : Matrix d d ℂ} {r : ℝ} (hr : 0 < r) :
    (r • M).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h => ?_, fun h => h.smul hr.le⟩
  simpa [smul_smul, hr.ne'] using h.smul (inv_nonneg.mpr hr.le)

private lemma inverse_limit {α : Type*} {l : Filter α} {M : α → Matrix d d ℂ}
    {D : Matrix d d ℂ} (hD : D.PosDef) (h : Tendsto M l (𝓝 D)) :
    Tendsto (fun t => (M t)⁻¹) l (𝓝 D⁻¹) := by
  apply (continuousAt_matrix_inv D ?_).tendsto.comp h
  change ContinuousAt (fun z : ℂ => Ring.inverse z) _
  simpa only [Ring.inverse_eq_inv] using
    (continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det D).mp hD.isUnit)))

omit [Fintype d] [DecidableEq d] in
private lemma linear_schur {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix d d ℂ) (B : Matrix d q ℂ) {D : Matrix q q ℂ} (hD : D.PosDef)
    {t : ℝ} (ht : 0 < t) :
    (fromBlocks A (t • B) (t • Bᴴ) (t • D)).PosSemidef ↔
      (A - t • (B * D⁻¹ * Bᴴ)).PosSemidef := by
  have he : fromBlocks A (t • B) (t • Bᴴ) (t • D) =
      t • fromBlocks (t⁻¹ • A) B Bᴴ D := by
    rw [fromBlocks_smul]; simp [smul_smul, ht.ne']
  rw [he, psd_smul ht, schur _ _ hD,
    ← psd_smul (M := t⁻¹ • A - B * D⁻¹ * Bᴴ) ht]
  simp [smul_sub, smul_smul, ht.ne']

omit [Fintype d] [DecidableEq d] in
private lemma quadratic_schur {q : Type*} [Fintype q] [DecidableEq q]
    (A : Matrix d d ℂ) (B : Matrix d q ℂ) {D : Matrix q q ℂ} (hD : D.PosDef)
    {t : ℝ} (ht : 0 < t) :
    (fromBlocks ((t^2) • A) (t • B) (t • Bᴴ) D).PosSemidef ↔
      (A - B * D⁻¹ * Bᴴ).PosSemidef := by
  rw [show t • Bᴴ = (t • B)ᴴ by simp, schur _ _ hD,
    ← psd_smul (M := A - B * D⁻¹ * Bᴴ) (sq_pos_of_pos ht)]
  simp [smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

variable {q u : Type*} [Fintype q] [DecidableEq q] [Fintype u] [DecidableEq u]

omit [Fintype d] [DecidableEq d] [Fintype q] [DecidableEq q] in
private lemma block_sub {A A' : Matrix d d ℂ} {B B' : Matrix d q ℂ}
    {C C' : Matrix q d ℂ} {D D' : Matrix q q ℂ} :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  ext (i|i) (j|j) <;> rfl

private lemma block_sub_scalar (A : Matrix d d ℂ) (B : Matrix d q ℂ)
    (C : Matrix q d ℂ) (D : Matrix q q ℂ) (r : ℝ) :
    fromBlocks A B C D - scalar _ r = fromBlocks (A-scalar _ r) B C (D-scalar _ r) := by
  have he : scalar (d ⊕ q) r = fromBlocks (scalar d r) 0 0 (scalar q r) := by
    simp only [scalar, Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one (l := d) (m := q), fromBlocks_smul]; simp
  rw [he, block_sub]; simp

/-- The Hermitian pencil in a basis adapted to the lowest energy and the lowest
first-order shift. After removing the scalar affine term, the three sectors are the
selected ground space, the excited space and the rest of the original ground space.
Their diagonal blocks are respectively zero, `D + t • V` and `t • T`. -/
noncomputable def degenerateGroundPencil (e a : ℝ) (D V : Matrix q q ℂ)
    (T : Matrix u u ℂ) (B : Matrix d q ℂ) (C : Matrix q u ℂ) (t : ℝ) :
    Matrix ((d ⊕ q) ⊕ u) ((d ⊕ q) ⊕ u) ℂ :=
  scalar _ (e+t*a) + fromBlocks (fromBlocks 0 (t • B) (t • Bᴴ) (D+t • V))
    (t • fromRows 0 C) (t • (fromRows 0 C)ᴴ) (t • T)

private lemma pencil_hermitian (e a t : ℝ) {D V : Matrix q q ℂ} {T : Matrix u u ℂ}
    (B : Matrix d q ℂ) (C : Matrix q u ℂ) (hD : D.IsHermitian) (hV : V.IsHermitian)
    (hT : T.IsHermitian) : (degenerateGroundPencil e a D V T B C t).IsHermitian := by
  apply IsHermitian.add
  · rw [scalar, Algebra.algebraMap_eq_smul_one]
    exact isHermitian_one.smul (IsSelfAdjoint.all _)
  · apply IsHermitian.fromBlocks _ (by simp) (hT.smul (IsSelfAdjoint.all _))
    exact isHermitian_zero.fromBlocks (by simp) (hD.add (hV.smul (IsSelfAdjoint.all _)))

private noncomputable def shiftedRest (T : Matrix u u ℂ) (θ t : ℝ) :=
  T - scalar u (t*θ)

private noncomputable def shiftedExcited (D V : Matrix q q ℂ) (T : Matrix u u ℂ)
    (C : Matrix q u ℂ) (θ t : ℝ) :=
  D + t • V - scalar q (t^2*θ) - t • (C * (shiftedRest T θ t)⁻¹ * Cᴴ)

private lemma pencil_test (e a θ : ℝ) (D V : Matrix q q ℂ) (T : Matrix u u ℂ)
    (B : Matrix d q ℂ) (C : Matrix q u ℂ) {t : ℝ} (ht : 0 < t)
    (hT : (shiftedRest T θ t).PosDef) (hD : (shiftedExcited D V T C θ t).PosDef) :
    ((degenerateGroundPencil e a D V T B C t) - scalar _ (e+t*a+t^2*θ)).PosSemidef ↔
      (-(B * (shiftedExcited D V T C θ t)⁻¹ * Bᴴ) - scalar _ θ).PosSemidef := by
  unfold degenerateGroundPencil
  rw [show scalar _ (e+t*a+t^2*θ) = scalar ((d ⊕ q) ⊕ u) (e+t*a) + scalar _ (t^2*θ) from map_add ..,
    add_sub_add_left_eq_sub, block_sub_scalar, block_sub_scalar]
  have hr : t • T - scalar u (t^2*θ) = t • shiftedRest T θ t := by
    simp [shiftedRest, scalar, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, pow_two,
      mul_assoc]
  rw [hr, linear_schur _ _ hT ht, fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, fromBlocks_smul, block_sub]
  simp only [Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero, smul_zero, sub_zero, zero_sub]
  have hs : -scalar d (t^2*θ) = (t^2) • (-scalar d θ) := by
    simp [scalar, Algebra.algebraMap_eq_smul_one, smul_smul]
  rw [hs]
  change (fromBlocks (t^2 • (-scalar d θ)) (t • B) (t • Bᴴ)
    (shiftedExcited D V T C θ t)).PosSemidef ↔ _
  rw [quadratic_schur _ _ hD ht]
  rw [show -scalar d θ - B * (shiftedExcited D V T C θ t)⁻¹ * Bᴴ =
      -(B * (shiftedExcited D V T C θ t)⁻¹ * Bᴴ) - scalar d θ by abel]

private lemma scalar_hermitian (r : ℝ) : (scalar d r).IsHermitian := by
  rw [scalar, Algebra.algebraMap_eq_smul_one]
  exact isHermitian_one.smul (IsSelfAdjoint.all _)

omit [Fintype d] [DecidableEq d] [DecidableEq q] in
private lemma sandwich_limit {α : Type*} {l : Filter α} {M : α → Matrix q q ℂ}
    {D : Matrix q q ℂ} (B : Matrix d q ℂ) (h : Tendsto M l (𝓝 D)) :
    Tendsto (fun t => B * M t * Bᴴ) l (𝓝 (B * D * Bᴴ)) := by
  have hc : Continuous (fun X : Matrix q q ℂ => B * X * Bᴴ) := by fun_prop
  exact hc.continuousAt.tendsto.comp h

/-- The second-order shift of the lowest branch is the lowest eigenvalue of the
negative reduced-resolvent operator compressed to the minimal first-order eigenspace.
The complementary sectors can both be empty. -/
theorem degenerate_ground_quadratic [Nonempty d] (e a : ℝ) {D V : Matrix q q ℂ}
    {T : Matrix u u ℂ} (B : Matrix d q ℂ) (C : Matrix q u ℂ)
    (hD : D.PosDef) (hV : V.IsHermitian) (hT : T.PosDef) :
    Tendsto (fun t : ℝ => (groundEnergy (degenerateGroundPencil e a D V T B C t) -
      (e+t*a)) / t^2) (𝓝[>] 0) (𝓝 (groundEnergy (-(B * D⁻¹ * Bᴴ)))) := by
  let K := -(B * D⁻¹ * Bᴴ)
  have hermK : K.IsHermitian := (isHermitian_mul_mul_conjTranspose B hD.isHermitian.inv).neg
  let F := fun t : ℝ => (groundEnergy (degenerateGroundPencil e a D V T B C t) - (e+t*a)) / t^2
  have test (θ : ℝ) :
      ∃ M : ℝ → Matrix d d ℂ, Tendsto M (𝓝[>] 0) (𝓝 (K - scalar d θ)) ∧
        (∀ t, (M t).IsHermitian) ∧ (∀ᶠ t in 𝓝[>] 0, (M t).PosSemidef ↔ θ ≤ F t) := by
    let R := shiftedRest T θ
    let Q := shiftedExcited D V T C θ
    have hr (t) : (R t).IsHermitian := hT.isHermitian.sub (scalar_hermitian _)
    have hq (t) : (Q t).IsHermitian :=
      (((hD.isHermitian.add (hV.smul (IsSelfAdjoint.all t))).sub (scalar_hermitian _))).sub
        ((isHermitian_mul_mul_conjTranspose C (hr t).inv).smul (IsSelfAdjoint.all t))
    have lr : Tendsto R (𝓝 0) (𝓝 T) := by
      have hc : Continuous R := by unfold R shiftedRest scalar; fun_prop
      have he : R 0 = T := by simp [R, shiftedRest, scalar]
      exact he ▸ (hc.continuousAt (x := 0)).tendsto
    have lc := sandwich_limit C (inverse_limit hT lr)
    have base : Continuous (fun t : ℝ => D + t • V - scalar q (t^2*θ)) := by unfold scalar; fun_prop
    have lq : Tendsto Q (𝓝 0) (𝓝 D) := by
      change Tendsto (fun t => D + t • V - scalar q (t^2*θ) - t • (C * (R t)⁻¹ * Cᴴ)) _ _
      simpa [scalar] using
        (base.continuousAt (x := 0)).tendsto.sub ((tendsto_id (x := (𝓝 (0 : ℝ)))).smul lc)
    let M := fun t => -(B * (Q t)⁻¹ * Bᴴ) - scalar d θ
    refine ⟨M, ((sandwich_limit B (inverse_limit hD lq)).neg.sub tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds, fun t => (isHermitian_mul_mul_conjTranspose B (hq t).inv).neg.sub
        (scalar_hermitian θ), ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_posDef hT lr (Eventually.of_forall hr)),
      nhdsWithin_le_nhds (eventually_posDef hD lq (Eventually.of_forall hq))] with t ht htR htQ
    have hp : 0 < t := ht
    rw [← pencil_test e a θ D V T B C hp htR htQ, threshold
      (pencil_hermitian e a t B C hD.isHermitian hV hT.isHermitian)]
    dsimp [F]; rw [le_div_iff₀ (sq_pos_of_pos hp)]; constructor <;> intro H <;> linarith
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨θ, hθ, hθ'⟩ := exists_between hr
    obtain ⟨M, hl, hh, he⟩ := test θ
    filter_upwards [eventually_posDef (posDef_sub_scalar hermK hθ') hl (Eventually.of_forall hh),
      he] with t ht ht'
    exact hθ.trans_le (ht'.mp ht.posSemidef)
  · intro θ hθ
    obtain ⟨M, hl, _, he⟩ := test θ
    have hn : ¬ (K - scalar d θ).PosSemidef := fun h => hθ.not_ge ((threshold hermK θ).mp h)
    have hc := isClosed_setOfPred_posSemidef (n := d) (R := ℂ)
    filter_upwards [hl (hc.isOpen_compl.mem_nhds hn), he] with t ht ht'
    exact lt_of_not_ge (fun h => ht (ht'.mpr h))

end QM.Finite
