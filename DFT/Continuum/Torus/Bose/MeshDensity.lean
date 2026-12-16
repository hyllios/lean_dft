/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshLocal
import DFT.Continuum.Torus.Bose.MeshBasis
import DFT.Continuum.Torus.Bose.MeshSeries

/-!
# Identification of the scalar thermal density of a grid limit

## Main results

* `mesh_density` identifies the full occupation diagonal in periodic H¹.
* `ScalarFit.pointwise` gives the equality at every point of the closed period.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology QM.ManyBody.BoseMode

/-- Scalar representation of the depletion with a complete real eigenfamily.
The kinetic coefficient is one. Occupations refer to a single channel. -/
structure ScalarFit (β : ℝ) (v : RingDual) (d : periodicSpace) (E : ℕ → ℝ)
    (f : ℕ → periodicSpace) : Prop where
  pos : ∀ i, 0 < E i
  ortho : Orthonormal ℝ (fun i ↦ JE (f i).val)
  complete : (Submodule.span ℝ (range fun i ↦ JE (f i).val)).topologicalClosure = ⊤
  eigen : ∀ i g, orbitalForm v (f i) g = E i * inner ℝ (JE (f i).val) (JE g.val)
  moment : Summable fun i ↦ E i * depletion β (E i)
  diagonal : HasSum (fun i ↦ depletion β (E i) • periodicProduct (f i) (f i)) d

variable {d : periodicSpace} {φ : Amplitude}

private lemma point_sum {f : ℕ → periodicSpace} {b : ℕ → ℝ}
    (h : HasSum (fun i ↦ b i • periodicProduct (f i) (f i)) d)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i ↦ b i * fnE (f i).val x ^ 2) (fnE d.val x) := by
  have H := h.mapL (pointPotential ⟨x, hx⟩)
  have he (i) : fnE (periodicProduct (f i) (f i)).val x = fnE (f i).val x ^ 2 :=
    (fnE_dE2 _ _ hx).trans (sq _).symm
  simpa only [map_smul, smul_eq_mul, point_apply, he] using H

theorem ScalarFit.pointwise {v : RingDual} {E : ℕ → ℝ} {f : ℕ → periodicSpace}
    (h : ScalarFit β v d E f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun i ↦ depletion β (E i) * fnE (f i).val x ^ 2) (fnE d.val x) :=
  point_sum h.diagonal hx

private lemma eq_of_below {ρ : periodicSpace}
    (hle : ∀ x ∈ Ioo (0 : ℝ) 1, fnE ρ.val x ≤ fnE d.val x)
    (he : ringIntegral ρ = ringIntegral d) : ρ = d := by
  have int (g : periodicSpace) : Integrable (fnE g.val) vol01 :=
    (integrable_L2I (JE g.val)).congr (JE_ae g.val)
  have nn : 0 ≤ᵐ[vol01] (fun x ↦ fnE d.val x - fnE ρ.val x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact sub_nonneg.mpr (hle x hx)
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn ((int d).sub (int ρ))).mp (by
    rw [integral_sub (int d) (int ρ), ← ringIntegral_apply d, ← ringIntegral_apply ρ, he, sub_self])
  apply Subtype.ext
  apply JE_injective
  apply Lp.ext
  filter_upwards [hz, JE_ae d.val, JE_ae ρ.val] with x hx hd hr
  exact hr.trans ((sub_eq_zero.mp hx).symm.trans hd.symm)

variable {v : RingDual} (s : OrbitalData v) {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {P : ∀ j, (Fin (m j) → ℝ) × (Fin (m j) → ℂ)}

private lemma fit_limit (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v))
    {f : ℕ → periodicSpace}
    (hf : ∀ i, Tendsto (fun j ↦ meshLift (gridWave (P j).1 i)) atTop (𝓝 (f i)))
    (hn : ∀ i, ‖JE (f i).val‖ ^ 2 = 1)
    (eq : ∀ i g, orbitalForm v (f i) g = s.E i * inner ℝ (JE (f i).val) (JE g.val)) :
    ScalarFit β v d s.E f := by
  have he := mesh_level_pos s hb hd fit hm hv
  have ho := wave_orthonormal (a := fun j ↦ (P j).1) hm hf
  have ht := mesh_trace s hb hd fit hm hv
  have hE := mesh_moment s hb hd fit hm hv
  refine ⟨he, ho, orbital_complete s ho eq, eq, hE, ?_⟩
  obtain ⟨ρ, hρ⟩ := orbital_series s hb he ht.summable hE hn (fun i ↦ by
    rw [eq, real_inner_self_eq_norm_sq, hn, mul_one])
  have hle (x) (hx : x ∈ Ioo (0 : ℝ) 1) : fnE ρ.val x ≤ fnE d.val x :=
    le_of_tendsto (point_sum hρ (Ioo_subset_Icc_self hx)).tendsto_sum_nat
      (Eventually.of_forall (local_partial_le s hb hd fit hm hv hf hx))
  have mass : ringIntegral ρ = ringIntegral d := by
    have h := hρ.mapL ringIntegral
    simp only [map_smul, smul_eq_mul, integral_periodicProduct, real_inner_self_eq_norm_sq, hn,
      mul_one] at h
    exact h.unique ht
  exact eq_of_below hle mass ▸ hρ

theorem mesh_density (hb : 0 < β) (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t)
    (fit : ∀ j, MeshFit β d φ (P j)) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (P j).1) atTop (𝓝 v)) :
    ∃ (f : ℕ → periodicSpace) (r : ℕ → ℕ), StrictMono r ∧
      (∀ k, Tendsto (fun j ↦ meshLift (gridWave (P (r j)).1 k)) atTop (𝓝 (f k))) ∧
      ScalarFit β v d s.E f := by
  obtain ⟨f, r, hr, h⟩ := mode_family s (a := fun j ↦ (P j).1) hm hv
  let : ∀ j, NeZero ((m ∘ r) j) := fun j ↦ inferInstanceAs (NeZero (m (r j)))
  exact ⟨f, r, hr, fun k ↦ (h k).1,
    fit_limit s (m := m ∘ r) (P := fun j ↦ P (r j)) hb hd (fun j ↦ fit (r j))
      (hm.comp hr.tendsto_atTop) (hv.comp hr.tendsto_atTop)
      (fun i ↦ (h i).1) (fun i ↦ (h i).2.1) (fun i ↦ (h i).2.2)⟩

end DFT.Continuum.Torus.Bose
