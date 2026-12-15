/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.GibbsVariational

/-!
# Entropy selection in finite-dimensional constrained searches

## Main results

* `cooling` selects the unique most entropic energy minimizer under any closed
  constraint preserved by midpoints of density matrices.
-/

namespace QM.Finite.Ensemble.Cooling

open Matrix Filter Topology
open scoped ComplexOrder
noncomputable section

section Entropy
variable {d : Type} [Fintype d] [DecidableEq d]

private def avg (A : Matrix d d ℂ) (u : EuclideanSpace ℂ d) :=
  (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)).re

private def ent (X : MState d) := cfc Real.negMulLog X.M.mat

private lemma entropy_vector (X : MState d) {u : EuclideanSpace ℂ d} (hu : ‖u‖ = 1) :
    0 ≤ avg X.M.mat u ∧ avg (ent X) u ≤ Real.negMulLog (avg X.M.mat u) ∧
    (avg (ent X) u = Real.negMulLog (avg X.M.mat u) →
      X.M.mat *ᵥ WithLp.ofLp u = (avg X.M.mat u : ℂ) • WithLp.ofLp u) := by
  let b := X.M.H.eigenvectorBasis
  let w := fun k => ‖inner ℂ (b k) u‖ ^ 2
  have hb := mulVec_eigenvectorBasis' X.M.H
  have hw : ∑ k, w k = 1 := by
    simp only [w]; rw [b.sum_sq_norm_inner_right, hu, one_pow]
  have hw0 : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => sq_nonneg _
  have hr : ∀ i ∈ Finset.univ, X.M.H.eigenvalues i ∈ Set.Ici (0 : ℝ) :=
    fun i _ => MState_eigen_nonneg X b hb i
  have hf := Real.strictConcaveOn_negMulLog
  unfold avg ent
  have hre (v : ℝ) : (RCLike.ofReal v : ℂ).re = v := rfl
  rw [X.M.H.dotProduct_mulVec_eq_sum b hb, X.M.H.dotProduct_cfc_eq_sum b hb, hre, hre]
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (hr i hi), ?_, fun he => ?_⟩
  · exact hf.concaveOn.le_map_sum hw0 hw hr
  have hall := (hf.map_sum_eq_iff' hw0 hw hr).mp he.symm
  let m := ∑ k, w k * X.M.H.eigenvalues k
  have hm : ∀ k, inner ℂ (b k) u ≠ 0 → X.M.H.eigenvalues k = m := fun k hk =>
    hall k (Finset.mem_univ k) (by simp [w, hk])
  have hu' : WithLp.ofLp u = ∑ k, inner ℂ (b k) u • WithLp.ofLp (b k) := by
    conv_lhs => rw [← b.sum_repr' u]
    simp
  change _ = (m : ℂ) • _
  rw [hu', mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, hb k, smul_smul, smul_smul]
  by_cases hk : inner ℂ (b k) u = 0
  · simp [hk]
  · rw [hm k hk, mul_comm]

private lemma entropy_sum (X : MState d) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) :
    ∑ i, avg (ent X) (b i) = Sᵥₙ X := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, HermitianMat.trace_eq_re_trace, HermitianMat.mat_cfc,
    trace_eq_sum_dotProduct b, map_sum]
  rfl

private lemma midpoint_eq (X Y Z : MState d)
    (hz : Z.M.mat = (1 / 2 : ℝ) • X.M.mat + (1 / 2 : ℝ) • Y.M.mat)
    (hle : Sᵥₙ Z ≤ (Sᵥₙ X + Sᵥₙ Y) / 2) : X = Y := by
  let b := Z.M.H.eigenvectorBasis
  let r := Z.M.H.eigenvalues
  have hb := mulVec_eigenvectorBasis' Z.M.H
  have hav (i) : r i = (avg X.M.mat (b i) + avg Y.M.mat (b i)) / 2 := by
    have hu : star (WithLp.ofLp (b i)) ⬝ᵥ WithLp.ofLp (b i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        b.orthonormal.1 i]
      simp
    have h : avg Z.M.mat (b i) = r i := by
      rw [avg, hb i, dotProduct_smul, smul_eq_mul, hu, mul_one, Complex.ofReal_re]
    rw [← h, hz]
    simp only [avg, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  let delta := fun i => Real.negMulLog (r i) -
    (avg (ent X) (b i) + avg (ent Y) (b i)) / 2
  have key (i) : 0 ≤ delta i ∧ (delta i = 0 →
      X.M.mat *ᵥ WithLp.ofLp (b i) = (r i : ℂ) • WithLp.ofLp (b i) ∧
      Y.M.mat *ᵥ WithLp.ofLp (b i) = (r i : ℂ) • WithLp.ofLp (b i)) := by
    obtain ⟨hx, hx', ex⟩ := entropy_vector X (b.orthonormal.1 i)
    obtain ⟨hy, hy', ey⟩ := entropy_vector Y (b.orthonormal.1 i)
    dsimp only [delta]
    by_cases h : avg X.M.mat (b i) = avg Y.M.mat (b i)
    · have ha : r i = avg X.M.mat (b i) := by linarith [hav i]
      rw [ha]
      rw [← h] at hy' ey
      exact ⟨by linarith, fun he => ⟨ex (by linarith), ey (by linarith)⟩⟩
    · have hs := Real.strictConcaveOn_negMulLog.2 hx hy h
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hs
      rw [show 1 / 2 * avg X.M.mat (b i) + 1 / 2 * avg Y.M.mat (b i) = r i by
        linarith [hav i]] at hs
      exact ⟨by linarith, fun he => by exfalso; linarith⟩
  have hsum : ∑ i, delta i = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => (key i).1)
    simp only [delta, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      entropy_sum]
    rw [Sᵥₙ_eq_sum Z b hb] at hle
    exact sub_nonpos.mpr hle
  have eq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (key i).1).mp hsum
  have h i := (key i).2 (eq i (Finset.mem_univ i))
  apply MState.ext_m
  exact (MState_eq_sum X b (fun i => (h i).1)).trans
    (MState_eq_sum Y b (fun i => (h i).2)).symm

end Entropy

variable {d : Type} [Fintype d] [DecidableEq d]
  {H : Matrix d d ℂ} {P : MState d → Prop}

/-- Expectation of the internal Hamiltonian. -/
def energy (H : Matrix d d ℂ) (X : MState d) := (trace (X.M.mat * H)).re

/-- Minimize energy, then maximize entropy among the minimizers. -/
def Selected (H : Matrix d d ℂ) (P : MState d → Prop) (X : MState d) : Prop :=
  P X ∧ ∀ Y, P Y → energy H X ≤ energy H Y ∧
    (energy H Y = energy H X → Sᵥₙ Y ≤ Sᵥₙ X)

/-- Preservation of the constraint under equal mixing. -/
def MidpointClosed (P : MState d → Prop) : Prop :=
  ∀ X Y Z : MState d, P X → P Y →
    Z.M.mat = (1 / 2 : ℝ) • X.M.mat + (1 / 2 : ℝ) • Y.M.mat → P Z

private lemma selected_unique (hmix : MidpointClosed P) {X Y : MState d}
    (hx : Selected H P X) (hy : Selected H P Y) : X = Y := by
  obtain ⟨Z, hz⟩ := MState.convex d (Set.mem_range_self X) (Set.mem_range_self Y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hm := congrArg HermitianMat.mat hz
  simp only [HermitianMat.mat_add, HermitianMat.mat_smul] at hm
  have hd := hmix X Y Z hx.1 hy.1 hm
  have hxy := hx.2 Y hy.1
  have hyx := hy.2 X hx.1
  have he := le_antisymm hxy.1 hyx.1
  have hez : energy H Z = energy H X := by
    unfold energy at he ⊢
    rw [hm, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul,
      trace_smul]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    linarith
  apply midpoint_eq X Y Z hm
  linarith [(hx.2 Z hd).2 hez, hyx.2 he]

private lemma selected_cluster (hc : IsClosed {X | P X}) (G : ℝ → MState d)
    (hG : ∀ β : ℝ, 0 < β → P (G β) ∧ ∀ Y, P Y →
      energy H (G β) - β⁻¹ * Sᵥₙ (G β) ≤ energy H Y - β⁻¹ * Sᵥₙ Y)
    (X : MState d) (hx : MapClusterPt X atTop G) : Selected H P X := by
  let l := comap G (𝓝 X) ⊓ atTop
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr hx
  have ht : Tendsto G l (𝓝 X) := tendsto_iff_comap.mpr inf_le_left
  have hl : l ≤ atTop := inf_le_right
  have hp := (eventually_gt_atTop (0 : ℝ)).filter_mono hl
  have hmat : Continuous (fun Y : MState d => Y.M.mat) :=
    HermitianMat.continuous_mat.comp MState.toMat_IsEmbedding.continuous
  have he : Continuous (energy H) := by
    exact Complex.continuous_re.comp (hmat.mul continuous_const).matrix_trace
  have hs := (Sᵥₙ_continuous.tendsto X).comp ht
  have hb : Tendsto (fun β : ℝ => β⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.mono_left hl
  refine ⟨hc.mem_of_tendsto ht (hp.mono fun β h => (hG β h).1), fun Y hy => ?_⟩
  have hle := hp.mono fun β h => (hG β h).2 Y hy
  have hmin : ∀ Z, P Z → energy H X ≤ energy H Z := by
    intro Z hz
    have h := le_of_tendsto_of_tendsto
      (((he.tendsto X).comp ht).sub (hb.mul hs))
      (tendsto_const_nhds.sub (hb.mul_const (Sᵥₙ Z)))
      (hp.mono fun β h => (hG β h).2 Z hz)
    simpa using h
  refine ⟨hmin Y hy, fun hY => ?_⟩
  apply ge_of_tendsto hs
  filter_upwards [hp, hle] with β hβ h
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hβ)
  change β⁻¹ * Sᵥₙ Y ≤ β⁻¹ * Sᵥₙ (G β)
  linarith [hmin (G β) (hG β hβ).1]

/-- Every choice of free-energy minimizers converges to the same constrained
zero-temperature state, including in the presence of ground-state degeneracy. -/
theorem cooling (H : Matrix d d ℂ) (hc : IsClosed {X | P X}) (hmix : MidpointClosed P)
    (G : ℝ → MState d)
    (hG : ∀ β : ℝ, 0 < β → P (G β) ∧ ∀ Y, P Y →
      energy H (G β) - β⁻¹ * Sᵥₙ (G β) ≤ energy H Y - β⁻¹ * Sᵥₙ Y) :
    ∃ X, Selected H P X ∧ (∀ Y, Selected H P Y → Y = X) ∧ Tendsto G atTop (𝓝 X) := by
  have hsel := selected_cluster hc G hG
  obtain ⟨X, _, hx⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := G) (by simp)
  exact ⟨X, hsel X hx, fun _ h => selected_unique hmix h (hsel X hx),
    tendsto_nhds_of_unique_mapClusterPt fun Y hy =>
      selected_unique hmix (hsel Y hy) (hsel X hx)⟩

end
end QM.Finite.Ensemble.Cooling
