/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshLimit
import DFT.Continuum.Torus.Bose.MeshGradient

/-!
# Identification of the weak source on refining grids

## Main results

* `source_limit` transfers weak-star convergence of potentials to the sources.
* `mesh_subsequence` extracts a common limit with positive form and the
  correct weak source for that form.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology DFT.Lattice.Bridge

variable {m : ℕ → ℕ} [∀ j, NeZero (m j)] {d : periodicSpace} {φ : Amplitude}
  {p : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)} {v : RingDual}

theorem source_limit (hb : 0 < β) (fit : ∀ j, MeshFit β d φ (p j))
    (hm : Tendsto m atTop atTop)
    (lim : ∀ g, Tendsto (fun j ↦ atomic (p j).1 g) atTop (𝓝 (v g))) (g : periodicSpace) :
    Tendsto (fun j ↦ sourceRe (p j).2 g) atTop (𝓝 ((source v φ).1 g)) ∧
    Tendsto (fun j ↦ sourceIm (p j).2 g) atTop (𝓝 ((source v φ).2 g)) := by
  have H (f : periodicSpace) :
      Tendsto (fun j ↦ atomic (action (p j).1 f) g) atTop (𝓝 (orbitalForm v f g)) := by
    rw [orbitalForm_apply]
    exact ((bilinear_limit hm f g).add (lim (periodicProduct f g))).congr
      (fun j ↦ (weak_action (p j).1 f g).symm)
  constructor
  · apply (H φ.1).congr
    intro j
    have eq : atomic (action (p j).1 φ.1) = sourceRe (p j).2 := by
      apply congrArg atomic
      funext i
      simpa using congrArg Complex.re (mesh_source hb (fit j) i).symm
    rw [eq]
  · apply (H φ.2).congr
    intro j
    have eq : atomic (action (p j).1 φ.2) = sourceIm (p j).2 := by
      apply congrArg atomic
      funext i
      simpa using congrArg Complex.im (mesh_source hb (fit j) i).symm
    rw [eq]

/-- Compactness does not yet identify the limiting thermal depletion. -/
theorem mesh_subsequence (hb : 0 < β)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    {R : ℝ} (hr : ∀ t ∈ Icc (0 : ℝ) 1, fnE d.val t ≤ R)
    (fit : ∀ j, MeshFit β d φ (p j)) (hm : Tendsto m atTop atTop) :
    ∃ (v : RingDual) (k : ℕ → ℕ), StrictMono k ∧ ∀ g : periodicSpace,
      BoseMode.gap β R * ‖JE g.val‖ ^ 2 ≤ orbitalForm v g g ∧
      Tendsto (fun j ↦ atomic (p (k j)).1 g) atTop (𝓝 (v g)) ∧
      Tendsto (fun j ↦ sourceRe (p (k j)).2 g) atTop (𝓝 ((source v φ).1 g)) ∧
      Tendsto (fun j ↦ sourceIm (p (k j)).2 g) atTop (𝓝 ((source v φ).2 g)) := by
  obtain ⟨v, _, _, k, hk, lim⟩ := mesh_compact hb hd fit
  have hv (g) := (lim g).1
  have hm' := hm.comp hk.tendsto_atTop
  let : ∀ j, NeZero ((m ∘ k) j) := fun j ↦ inferInstanceAs (NeZero (m (k j)))
  have hf (j) := fit (k j)
  exact ⟨v, k, hk, fun g ↦ ⟨limit_form_bound (m := m ∘ k) (p := fun j ↦ p (k j))
    hb hd hr hf hm' hv g, hv g, source_limit (m := m ∘ k) (p := fun j ↦ p (k j))
      hb hf hm' hv g⟩⟩

end DFT.Continuum.Torus.Bose
