/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Compactness

/-!
# One common compactness subsequence for a finite spin space

## Main results

* `spin_compactness` retains every component on the same time interval with
  its own original bounds. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology

variable {N D : ℕ} [NeZero N] {ι : Type*}

/-- Convergence and bounds on one component of a finite-spin Galerkin sequence. -/
structure OrbitalCompactLimit (T B K : ℝ) (u : ℕ → ℝ → Wf N D) (φ : ℕ → ℕ)
    (v : ℝ → Wf N D) : Prop where
  modes : ∀ t ∈ Icc 0 T, ∀ p, Tendsto (fun n => u (φ n) t p) atTop (𝓝 (v t p))
  h2 : ∀ t ∈ Icc 0 T, MemHsN 2 (v t) ∧ normHsSqN 2 (v t) ≤ B
  mixed : ∀ t ∈ Icc 0 T, MemH12 (v t) ∧ normH12Sq (v t) ≤ B
  lipschitz : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, normL2SqN (v t - v s) ≤ K * |t - s| ^ 2
  uniform : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, normH11Sq (u (φ n) t - v t) < ε
  continuous_mixed : ∀ t ∈ Icc 0 T, Tendsto (fun s => normH11Sq (v s - v t)) (𝓝[Icc 0 T] t) (𝓝 0)

private theorem restrict_indices {T B K : ℝ} {u : ℕ → ℝ → Wf N D} {φ ψ : ℕ → ℕ}
    {v : ℝ → Wf N D} (h : OrbitalCompactLimit T B K u φ v) (hψ : StrictMono ψ) :
    OrbitalCompactLimit T B K u (φ ∘ ψ) v :=
  ⟨fun t ht p => (h.modes t ht p).comp hψ.tendsto_atTop, h.h2, h.mixed, h.lipschitz,
    fun ε hε => hψ.tendsto_atTop.eventually (h.uniform ε hε), h.continuous_mixed⟩

/-- The finite label set may be the set of all spin configurations.
The spatial orbitals need no individual exchange symmetry. -/
theorem spin_compactness [Fintype ι] {T : ℝ} (B K : ι → ℝ) (u : ι → ℕ → ℝ → Wf N D)
    (h2 : ∀ i n, ∀ t ∈ Icc 0 T, MemHsN 2 (u i n t) ∧ normHsSqN 2 (u i n t) ≤ B i)
    (hm : ∀ i n, ∀ t ∈ Icc 0 T, MemH12 (u i n t) ∧ normH12Sq (u i n t) ≤ B i)
    (hl : ∀ i n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      normL2SqN (u i n t - u i n s) ≤ K i * |t - s| ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ v, OrbitalCompactLimit T (B i) (K i) (u i) φ v := by
  classical
  have aux (S : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ S, ∃ v, OrbitalCompactLimit T (B i) (K i) (u i) φ v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨φ, hφ, H⟩ := ih
      obtain ⟨ψ, v, hψ, h1,h2',h3,h4,h5,h6⟩ := lemma39_compactness
        (fun n => h2 i (φ n)) (fun n => hm i (φ n)) (fun n => hl i (φ n))
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨v, h1,h2',h3,h4,h5,h6⟩
      · obtain ⟨w,hw⟩ := H j hj
        exact ⟨w, restrict_indices hw hψ⟩
  obtain ⟨φ,hφ,h⟩ := aux Finset.univ
  exact ⟨φ,hφ,fun i => h i (Finset.mem_univ i)⟩

end DFT.Continuum.Torus.TimeDependent.Density
