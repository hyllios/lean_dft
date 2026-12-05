/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Hamiltonian
import DFT.Continuum.Torus.Thermal.Partition
import ForMathlib.Analysis.InnerProductSpace.PositiveTraceSeries

/-!
# Canonical heat operator and partition function on the ring

## Main results

* `heatOperator_trace` computes the interacting heat trace in any Hilbert basis.
* `partition_bound` bounds the positive trace by the free heat comparison.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib Real DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped InnerProductSpace

variable {n : ℕ}

structure RingSpectrum (W : RingInteraction n) (v : RingDual) where
  Index : Type
  basis : HilbertBasis Index ℂ (fermionSpace n)
  E : Index → ℝ
  u : Index → UnitFermion n
  state_eq : ∀ i, physicalState (u i) = (basis i).val
  energy : ∀ i, internalEnergy W (u i) + v (stateDensity (u i)) = E i
  shifted_pos : ∀ i, 0 < E i + ringShift W v
  inverse : ∀ i, ringResolvent W v (basis i) = ((E i + ringShift W v : ℝ) : ℂ)⁻¹ • basis i
  domain : ∀ i, basis i ∈ (ringHamiltonian W v).domain
  eigen : ∀ i, ringHamiltonian W v ⟨basis i,domain i⟩ = (E i : ℂ) • basis i

def ringSpectrum (W : RingInteraction n) (v : RingDual) : RingSpectrum W v := Classical.choice (by
  obtain ⟨ι,b,e,hp,he,_⟩ := ringResolvent_eigenbasis W v
  let R := ringResolvent W v
  have inv (i : ι) : R ((e i : ℂ) • b i) = b i := by
    change ringResolvent W v _ = _
    rw [map_smul, he, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hp i).ne'), one_smul]
  have dom (i : ι) : b i ∈ (ringHamiltonian W v).domain := ⟨_,inv i⟩
  let E i := e i - ringShift W v
  have eigen (i : ι) : ringHamiltonian W v ⟨b i, dom i⟩ = (E i : ℂ) • b i := by
    have H := ringHamiltonian_resolvent W v ((e i : ℂ) • b i)
    have h := inv i
    change ringResolvent W v _ = _ at h
    simpa only [h, E, Complex.ofReal_sub, sub_smul] using H
  choose a ha hq using fun i => ringHamiltonian_form W v ⟨b i, dom i⟩
  have mass i : ∑ s, ‖(a i).val s‖ ^ 2 = 1 := by
    have h : ‖physicalInclusion n (graphEquiv n (a i))‖ = 1 :=
      (congrArg norm (ha i)).trans (b.orthonormal.1 i)
    have hs : ‖physicalInclusion n (graphEquiv n (a i))‖^2 = ∑ s, ‖(a i).val s‖^2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    rw [h, one_pow] at hs
    exact hs.symm
  let u (i : ι) : UnitFermion n := ⟨a i, mass i⟩
  refine ⟨⟨ι,b,E,u,fun i => congrArg Subtype.val (ha i),fun i => ?_,
    fun i => by simpa [E] using hp i, fun i => by simpa [E] using he i, dom,eigen⟩⟩
  have h := hq i
  rw [eigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1] at h
  simpa [internalEnergy, u, stateKinetic, stateDensity] using h.symm)

namespace RingSpectrum

variable {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

theorem orthonormal : Orthonormal ℂ (physicalState ∘ s.u) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [Function.comp_apply, s.state_eq]
  exact orthonormal_iff_ite.mp s.basis.orthonormal i j

theorem heat_sum {β : ℝ} (hβ : 0 < β) : Summable (fun i => exp (-β * s.E i)) := by
  obtain ⟨_,_,bound⟩ := canonical_family_heat_summable W v (η := 1/2) (by norm_num) (by norm_num)
  simpa only [s.energy] using (bound β hβ s.u s.orthonormal).1

def partition (β : ℝ) : ℝ := ∑' i, exp (-β * s.E i)

theorem index_nonempty : Nonempty s.Index := by
  by_contra! h
  obtain ⟨u⟩ := unitFermion_nonempty n
  let z := physicalInclusion n (graphEquiv n u.val)
  have hz : z = 0 := by simpa using (s.basis.hasSum_repr z).tsum_eq.symm
  have hn : ‖z‖^2 = 1 := (PiLp.norm_sq_eq_of_L2 _ (physicalState u)).trans u.prop
  simp [hz] at hn

theorem partition_pos {β : ℝ} (hβ : 0 < β) : 0 < s.partition β :=
  let i := Classical.choice s.index_nonempty
  (exp_pos _).trans_le ((s.heat_sum hβ).le_tsum i (fun _ _ => exp_nonneg _))

/-- Spectral exponential of the physical self-adjoint Hamiltonian. -/
def heatOperator (β : ℝ) := s.basis.traceSeries (fun i => exp (-β * s.E i))

theorem heatOperator_eigen {β : ℝ} (hβ : 0 < β) (i : s.Index) :
    s.heatOperator β (s.basis i) = (exp (-β * s.E i) : ℂ) • s.basis i :=
  s.basis.traceSeries_eigen (s.heat_sum hβ) i

theorem heatOperator_positive {β : ℝ} (hβ : 0 < β) : (s.heatOperator β).IsPositive :=
  s.basis.traceSeries_positive (fun _ => exp_nonneg _) (s.heat_sum hβ)

theorem heatOperator_trace {β : ℝ} (hβ : 0 < β) {κ : Type*}
    (b : HilbertBasis κ ℂ (fermionSpace n)) :
    HasSum (fun j => (inner ℂ (b j) (s.heatOperator β (b j))).re) (s.partition β) :=
  s.basis.traceSeries_trace (fun _ => exp_nonneg _) (s.heat_sum hβ) b

theorem partition_bound {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 < β →
      s.partition β ≤ exp (β * C) * (2 * freeHeatTrace (β * η)) ^ (n + 1) := by
  obtain ⟨C,hC,bound⟩ := canonical_family_heat_summable W v hη hη1
  exact ⟨C,hC,fun β hβ => by
    simpa only [partition, s.energy] using (bound β hβ s.u s.orthonormal).2⟩

end RingSpectrum

end DFT.Continuum.Torus.Thermal
