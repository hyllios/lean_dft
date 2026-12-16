/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshUnique

/-!
# Full convergence of the two fitted fields on the ring

## Main results

* `scalar_inverse` gives a unique scalar inverse through ordered real orbitals.
* `mesh_convergence` identifies the potential and both components of the
  source in the dual norm along every refining sequence of exact fits.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

/-- Scalar orbital representation with the complete ordered one-body spectrum. -/
def ScalarInverse (β : ℝ) (d : periodicSpace) (v : RingDual) : Prop :=
  ∃ (s : OrbitalData v) (f : ℕ → periodicSpace), ScalarFit β v d s.E f

variable {d : periodicSpace} {φ : Amplitude} {v w : RingDual}
  {m : ℕ → ℕ} [∀ j, NeZero (m j)] {p : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)}

theorem ScalarInverse.unique (hb : 0 < β) (h : ScalarInverse β d v)
    (r : ScalarInverse β d w) : v = w := by
  obtain ⟨s, _, hs⟩ := h
  obtain ⟨t, _, ht⟩ := r
  exact ScalarFit.unique hb s t hs ht

private lemma extract_inverse (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop) :
    ∃ (v : RingDual) (k : ℕ → ℕ), ScalarInverse β d v ∧
      Tendsto (fun j ↦ atomic (p (k j)).1) atTop (𝓝 v) ∧
      Tendsto (fun j ↦ sourceRe (p (k j)).2) atTop (𝓝 (source v φ).1) ∧
      Tendsto (fun j ↦ sourceIm (p (k j)).2) atTop (𝓝 (source v φ).2) := by
  obtain ⟨y, _, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  obtain ⟨v, k, hk, _, hv, hr, hi⟩ := strong_mesh_subsequence hb hd (fun _ ht ↦ high ht) fit hm
  let : ∀ j, NeZero ((m ∘ k) j) := fun j ↦ inferInstanceAs (NeZero (m (k j)))
  obtain ⟨s⟩ := orbitalData_exists v
  obtain ⟨f, _, _, _, h⟩ := mesh_density s (m := m ∘ k) (P := fun j ↦ p (k j))
    hb hd (fun j ↦ fit (k j)) (hm.comp hk.tendsto_atTop) hv
  exact ⟨v, k, ⟨s, f, h⟩, hv, hr, hi⟩

theorem scalar_inverse (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t) :
    ∃! v, ScalarInverse β d v := by
  obtain ⟨y, _, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_fnE d.val)
  let m (j : ℕ) := j + 1
  let : ∀ j, NeZero (m j) := fun j ↦ ⟨Nat.succ_ne_zero _⟩
  have H (j) : ∃ p : (Fin (m j) → ℝ) × (Fin (m j) → ℂ), MeshFit β d 0 p :=
    (regular_grid_inverse (D := sample (m j) d) hb (fun i ↦ hd _ (site_mem i))
      (fun i ↦ high (site_mem i)) (meshAmplitude (m j) 0)).1.exists
  choose p hp using H
  obtain ⟨v, _, h, _⟩ := extract_inverse (m := m) (p := p) hb hd hp (tendsto_add_atTop_nat 1)
  exact ⟨v, h, fun _ hw ↦ ScalarInverse.unique hb hw h⟩

theorem mesh_convergence (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop) :
    ∃ v, ScalarInverse β d v ∧
      Tendsto (fun j ↦ atomic (p j).1) atTop (𝓝 v) ∧
      Tendsto (fun j ↦ sourceRe (p j).2) atTop (𝓝 (source v φ).1) ∧
      Tendsto (fun j ↦ sourceIm (p j).2) atTop (𝓝 (source v φ).2) := by
  obtain ⟨v, hv, unique⟩ := scalar_inverse hb hd
  have H : Tendsto (fun j ↦ (atomic (p j).1, sourceRe (p j).2, sourceIm (p j).2)) atTop
      (𝓝 (v, source v φ)) := by
    refine tendsto_of_subseq_tendsto fun r hr ↦ ?_
    let : ∀ j, NeZero ((m ∘ r) j) := fun j ↦ inferInstanceAs (NeZero (m (r j)))
    obtain ⟨w, k, hw, h₁, h₂, h₃⟩ := extract_inverse (m := m ∘ r) (p := fun j ↦ p (r j))
      hb hd (fun j ↦ fit (r j)) (hm.comp hr)
    obtain rfl := unique w hw
    exact ⟨k, h₁.prodMk_nhds (h₂.prodMk_nhds h₃)⟩
  exact ⟨v, hv, H.fst_nhds, H.snd_nhds.fst_nhds, H.snd_nhds.snd_nhds⟩

end DFT.Continuum.Torus.Bose
