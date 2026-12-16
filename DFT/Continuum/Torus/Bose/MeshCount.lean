/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshCutoff
import DFT.Continuum.Torus.GroundState.OrbitalSpectrum

/-!
# Convergence of the spectral counting function on a periodic ring

## Main results

* `mesh_count` gives eventual equality of the numbers of grid and continuum
  levels below every cutoff in a spectral gap.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

/-- A scalar orbital basis with its ordered levels, repeated with multiplicity. -/
structure OrbitalData (v : RingDual) where
  f : ℕ → periodicSpace
  E : ℕ → ℝ
  b : HilbertBasis ℕ ℝ HL
  mono : Monotone E
  grows : Tendsto E atTop atTop
  emb : ∀ i, JE (f i).val = b i
  eq : ∀ i g, orbitalForm v (f i) g = E i * inner ℝ (b i) (JE g.val)
  cutoff : ∀ N (g : periodicSpace), (∀ i < N, inner ℝ (b i) (JE g.val) = 0) →
    E N * ‖JE g.val‖ ^ 2 ≤ orbitalForm v g g

lemma orbitalData_exists (v : RingDual) : Nonempty (OrbitalData v) := by
  obtain ⟨f, E, b, hm, ht, hJ, hq, hb⟩ := exists_periodic_orbitals v
  refine ⟨f, E, b, hm, ht, hJ, fun i g ↦ ?_, fun N g hg ↦ ?_⟩
  · rw [orbitalForm_apply, hq]
  · have h := hb N g
    have hz : (∑ i ∈ Finset.range N, inner ℝ (b i) (JE g.val) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hg i (Finset.mem_range.mp hi)]; norm_num
    have he : (∑ i ∈ Finset.range N, E i * inner ℝ (b i) (JE g.val) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hg i (Finset.mem_range.mp hi)]; ring
    rw [orbitalForm_apply, real_inner_self_eq_norm_sq]
    simpa only [he, hz, sub_zero, zero_add] using h

variable {v : RingDual} (s : OrbitalData v) {L : ℝ}

private lemma OrbitalData.reaches (L : ℝ) : ∃ n, L ≤ s.E n :=
  (s.grows.eventually (eventually_ge_atTop L)).exists

/-- Index of the first orbital at or above the cutoff. -/
def OrbitalData.count (L : ℝ) := Nat.find (s.reaches L)

lemma OrbitalData.lt_count {i : ℕ} : i < s.count L ↔ s.E i < L := by
  constructor
  · exact fun h ↦ not_le.mp (Nat.find_min (s.reaches L) h)
  · intro h
    exact lt_of_not_ge fun hi ↦ h.not_ge ((Nat.find_spec (s.reaches L)).trans (s.mono hi))

lemma OrbitalData.index {n : ℕ} (h : ∀ i < n, s.E i < L) (h' : L ≤ s.E n) :
    FormIndex (v - L • ringIntegral) (Fin n) := by
  have shift (f g : periodicSpace) : orbitalForm (v - L • ringIntegral) f g =
      orbitalForm v f g - L * inner ℝ (JE f.val) (JE g.val) := by
    rw [orbitalForm_apply, sub_apply, smul_apply, smul_eq_mul, integral_periodicProduct,
      ← add_sub_assoc, orbitalForm_apply]
  constructor
  · refine ⟨fun i ↦ s.f i.val, fun i ↦ s.E i.val - L,
      fun i ↦ sub_neg.mpr (h _ i.isLt), fun i j ↦ ?_⟩
    rw [shift, s.eq, s.emb, s.emb, orthonormal_iff_ite.mp s.b.orthonormal]
    simp only [Fin.val_inj]
    split <;> ring
  · let T := LinearMap.pi fun i : Fin n ↦
      (innerₗ _ (s.b i.val)).comp (JE.comp periodicSpace.subtypeL).toLinearMap
    refine ⟨T, fun g hg ↦ ?_⟩
    rw [shift, real_inner_self_eq_norm_sq, sub_nonneg]
    exact (mul_le_mul_of_nonneg_right h' (sq_nonneg _)).trans
      (s.cutoff n g fun i hi ↦ congrFun hg ⟨i, hi⟩)

lemma OrbitalData.gap (hL : ∀ i, s.E i ≠ L) :
    ∃ ε > 0, (∀ i < s.count L, s.E i < L - ε) ∧ L + ε < s.E (s.count L) := by
  have up : L < s.E (s.count L) :=
    lt_of_le_of_ne (Nat.find_spec (s.reaches L)) (hL _).symm
  have low : ∃ a < L, ∀ i < s.count L, s.E i ≤ a := by
    cases h : s.count L with
    | zero => exact ⟨L - 1, by linarith, fun i hi ↦ by omega⟩
    | succ n =>
      exact ⟨s.E n, s.lt_count.mp (by omega), fun i hi ↦ s.mono (by omega)⟩
  obtain ⟨a, ha, H⟩ := low
  obtain ⟨ε, he, h⟩ := exists_between (lt_min (sub_pos.mpr ha) (sub_pos.mpr up))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  exact ⟨ε, he, fun i hi ↦ by linarith [H i hi], by linarith⟩

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)] {a : ∀ j, Fin (m j) → ℝ}

theorem mesh_count (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (a j)) atTop (𝓝 v)) (hL : ∀ i, s.E i ≠ L) :
    ∀ᶠ j in atTop, gridCount (a j) L = s.count L := by
  obtain ⟨ε, he, low, high⟩ := s.gap hL
  have hc : L ≤ s.E (s.count L) := Nat.find_spec (s.reaches L)
  have h₁ := s.index low (show L - ε ≤ s.E (s.count L) by linarith)
  have h₂ := s.index (fun i hi ↦ (s.lt_count.mp hi).trans (lt_add_of_pos_right L he)) high.le
  rw [show v - (L - ε) • ringIntegral = v - L • ringIntegral + ε • ringIntegral by
    ext g
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring] at h₁
  rw [show v - (L + ε) • ringIntegral = v - L • ringIntegral - ε • ringIntegral by
    ext g
    simp only [sub_apply, smul_apply, smul_eq_mul]
    ring] at h₂
  have H := hv.sub ((quadrature_limit hm).const_smul L)
  filter_upwards [index_stability he H h₁ h₂] with j hj
  rw [grid_count_real]
  simpa only [Fintype.card_fin, Fintype.card_subtype] using hj _ (grid_index (a j) L)

end DFT.Continuum.Torus.Bose
