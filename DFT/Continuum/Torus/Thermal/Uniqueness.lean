/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Minimum

/-!
# Uniqueness of the Gibbs density operator

## Main results

* `RingSpectrum.gibbs_unique` identifies the density operator of every minimizing
  finite-kinetic ensemble, including ensembles initially expressed in a different basis.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Real InnerProductSpace DFT.Continuum.Torus.GroundState
open scoped InnerProductSpace

variable {n : ℕ}

def FormEnsemble.operator (Γ : FormEnsemble n) : fermionSpace n →L[ℂ] fermionSpace n :=
  ∑' i, (Γ.p i : ℂ) • rankOne ℂ (RingSpectrum.formVector (Γ.u i)) (RingSpectrum.formVector (Γ.u i))

namespace RingSpectrum

variable {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

private theorem family_orthogonal (Γ : FormEnsemble n) :
    Orthonormal ℂ (formVector ∘ Γ.u) := by
  classical
  exact orthonormal_iff_ite.mpr (fun i j => orthonormal_iff_ite.mp Γ.orthogonal i j)

-- heartbeats: compare the two unconditionally convergent Boltzmann series on the ensemble index.
set_option maxHeartbeats 600000 in
private theorem optimal_weights {β : ℝ} (hβ : 0 < β) (Γ : FormEnsemble n)
    (hmin : ensembleFreeEnergy W β Γ + v Γ.density = -log (s.partition β) / β) :
    let E i := internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))
    HasSum (fun i => exp (-β * E i)) (s.partition β) ∧
      ∀ i, Γ.p i = exp (-β * E i) / s.partition β := by
  let E i := internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))
  obtain ⟨hs,hcap⟩ := heat_sum_of_finite_bound (n := n) (fun u => internalEnergy W u + v (stateDensity u)) β (s.partition β) (s.peierls_sum hβ) Γ.u Γ.orthogonal
  let Z := ∑' i, exp (-β * E i)
  have ex : Nonempty Γ.Index := by
    by_contra! h
    have := Γ.mass.tsum_eq; simp at this
  have hz : 0 < Z := (exp_pos _).trans_le (hs.le_tsum (Classical.choice ex) (fun _ _ => exp_nonneg _))
  have he := Γ.entropy_bound W v hβ
  have entropy : Γ.entropy = β * (Γ.internal W + v Γ.density) + log (s.partition β) := by
    unfold ensembleFreeEnergy at hmin
    field_simp [hβ.ne'] at hmin
    linarith
  have lower := he.2.1
  change Γ.entropy ≤ _ + log Z at lower
  have hZ : Z = s.partition β := le_antisymm hcap
    ((log_le_log_iff (s.partition_pos hβ) hz).mp (by linarith))
  have hsum : HasSum (fun i => exp (-β * E i)) Z := hs.hasSum
  refine ⟨hZ ▸ hsum, ?_⟩
  have eq := he.2.2.mp (by change Γ.entropy = _ + log Z; rw [hZ]; exact entropy)
  exact fun i => (eq i).trans (congrArg (fun z => exp (-β * E i) / z) hZ)

theorem gibbs_unique {β : ℝ} (hβ : 0 < β) (Γ : FormEnsemble n)
    (hmin : ensembleFreeEnergy W β Γ + v Γ.density = -log (s.partition β) / β) :
    Γ.operator = s.gibbs β := by
  classical
  let U := formVector ∘ Γ.u
  let E i := internalEnergy W (Γ.u i) + v (stateDensity (Γ.u i))
  let p j := exp (-β * s.E j)
  let d i := (inner ℂ (U i) (s.heatOperator β (U i))).re
  obtain ⟨hZ,weights⟩ := s.optimal_weights hβ Γ hmin
  have hu := family_orthogonal Γ
  obtain ⟨hs,hcap⟩ := s.basis.traceSeries_bessel (p := p) (fun _ => exp_nonneg _) (s.heat_sum hβ) hu
  have hs' : Summable d := hs
  have hle (i) : exp (-β * E i) ≤ d i := s.peierls hβ (Γ.u i)
  have eq (i) : exp (-β * E i) = d i := by
    apply (hle i).eq_of_not_lt
    intro hi
    have lt := hasSum_lt hle hi hZ hs'.hasSum
    exact lt.not_ge hcap
  have hd : HasSum d (s.partition β) := hZ.congr_fun (fun i => (eq i).symm)
  have span := s.basis.traceSeries_complete (fun i => exp_pos (-β * s.E i)) (s.heat_sum hβ) hu hd
  let b := HilbertBasis.mkOfOrthogonalEqBot hu span
  have hb : (⇑b) = U := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  have repr (i : Γ.Index) : s.gibbs β (U i) = (Γ.p i : ℂ) • U i := by
    apply s.basis.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_smul_right]
    have symm : ⟪s.basis j,s.gibbs β (U i)⟫_ℂ = ⟪s.gibbs β (s.basis j),U i⟫_ℂ :=
      ((s.gibbs_positive hβ).isSymmetric _ _).symm
    rw [symm, show s.gibbs β (s.basis j) = (s.probability β j : ℂ) • s.basis j from
      s.basis.traceSeries_eigen (s.probability_sum hβ).summable j, inner_smul_left, Complex.conj_ofReal]
    by_cases hz : ⟪s.basis j,U i⟫_ℂ = 0
    · simp [hz]
    · have hE := s.peierls_support hβ (Γ.u i) (eq i) j (by
        rwa [s.basis.repr_apply_apply])
      rw [weights i, probability, hE]
  have op : Γ.operator = b.traceSeries Γ.p := by
    exact congrArg (fun a : Γ.Index → fermionSpace n =>
      ∑' i, (Γ.p i : ℂ) • rankOne ℂ (a i) (a i)) hb.symm
  apply ContinuousLinearMap.ext
  intro z
  apply ((b.hasSum_repr z).mapL Γ.operator).unique
  apply ((b.hasSum_repr z).mapL (s.gibbs β)).congr_fun
  intro i
  simp only [map_smul]
  have eig i : Γ.operator (b i) = (Γ.p i : ℂ) • b i := by
    rw [op, b.traceSeries_eigen Γ.mass.summable]
  rw [eig, congrFun hb i, repr]

end RingSpectrum

end DFT.Continuum.Torus.Thermal
