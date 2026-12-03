/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Uniqueness

/-!
# Quasiparticle poles of the retarded Green's function

For a finite Lehmann sum, the residue at an energy is the sum of its transition weights there.
Positivity precludes cancellation. Where the self-energy has a finite boundary limit, Dyson's
equation identifies these poles with the singular energies of the effective one-body Hamiltonian.

## Main results

* `isPole_greenEns_iff` characterizes actual poles by visible transitions in adjacent sectors.
* `dyson_mul_residue` puts the residue columns in the kernel of the inverse propagator.
* `isPole_iff_det_dyson_eq_zero` characterizes poles by the quasiparticle equation.
-/

namespace QM.Green

open Matrix Complex Filter Topology QM.ManyBody
open scoped ComplexOrder

variable {M : ℕ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ} {x : ℝ}

/-- A real simple pole of a finite retarded Green's function, detected by its nonzero residue
approaching from the upper half plane. -/
def IsPole (G : ℂ → Matrix (Fin M) (Fin M) ℂ) (x : ℝ) : Prop :=
  ∃ R ≠ (0 : Matrix (Fin M) (Fin M) ℂ),
    Tendsto (fun η : ℝ => (I * η) • G (x + I * η)) (𝓝[>] 0) (𝓝 R)

section Lehmann

variable {ι : Type*} [Fintype ι] {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ}

/-- A pole is present exactly when at least one transition at this energy has nonzero weight. -/
theorem isPole_iff_exists_weight (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k)
    (hW : ∀ k, (W k).PosSemidef) :
    IsPole G x ↔ ∃ k, ω k = x ∧ W k ≠ 0 := by
  classical
  have hr := tendsto_residue_of_lehmann hG x
  constructor
  · rintro ⟨R, hR, hlim⟩
    rw [tendsto_nhds_unique hlim hr] at hR
    by_contra! h
    apply hR
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : ω k = x <;> simp [hk, h k]
  · rintro ⟨k, hk, hne⟩
    refine ⟨_, res_ne_zero_of_mem (P := fun _ => True) hW ?_, hr⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, hne⟩, hk⟩

/-- At a point with no visible transition, the upper boundary value of the propagator is finite.
Lean's total inverse gives zero in the summands of zero weight at a coincident energy. -/
private theorem tendsto_of_no_weight
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k)
    (hw : ∀ k, ω k = x → W k = 0) :
    Tendsto (fun η : ℝ => G (x + I * η)) (𝓝[>] 0) (𝓝 (∑ k, ((x : ℂ) - ω k)⁻¹ • W k)) := by
  have hterm (k : ι) : Tendsto (fun η : ℝ => ((x : ℂ) + I * η - ω k)⁻¹ • W k)
      (𝓝[>] 0) (𝓝 (((x : ℂ) - ω k)⁻¹ • W k)) := by
    by_cases hk : ω k = x
    · simp [hw k hk]
    · have hne : (x : ℂ) + I * (0 : ℝ) - ω k ≠ 0 := by simpa [sub_ne_zero] using Ne.symm hk
      have hc : ContinuousAt (fun η : ℝ => ((x : ℂ) + I * η - ω k)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) hne
      simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).smul_const (W k)
  refine (tendsto_finsetSum _ fun k _ => hterm k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (hG _ (by simpa using hη)).symm

variable {h S : Matrix (Fin M) (Fin M) ℂ}

private theorem tendsto_inv_of_selfEnergy
    (hSigma : Tendsto (fun η : ℝ => selfEnergy h G (x + I * η)) (𝓝[>] 0) (𝓝 S)) :
    Tendsto (fun η : ℝ => (G (x + I * η))⁻¹) (𝓝[>] 0) (𝓝 ((x : ℂ) • 1 - h - S)) := by
  have hz : Tendsto (fun η : ℝ => (x : ℂ) + I * η) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc : ContinuousAt (fun η : ℝ => (x : ℂ) + I * η) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [selfEnergy, sub_sub_cancel] using
    (((hz.smul_const (1 : Matrix (Fin M) (Fin M) ℂ)).sub_const h).sub hSigma)

/-- At a finite boundary value of the self-energy, every column of the pole residue satisfies
the quasiparticle equation. -/
theorem dyson_mul_residue (hu : ∀ z : ℂ, 0 < z.im → IsUnit (G z))
    (hSigma : Tendsto (fun η : ℝ => selfEnergy h G (x + I * η)) (𝓝[>] 0) (𝓝 S))
    {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : Tendsto (fun η : ℝ => (I * η) • G (x + I * η)) (𝓝[>] 0) (𝓝 R)) :
    ((x : ℂ) • 1 - h - S) * R = 0 := by
  have hlim := (tendsto_inv_of_selfEnergy hSigma).mul hR
  apply tendsto_nhds_unique hlim
  have hc : ContinuousAt (fun η : ℝ => (I * η) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0 := by fun_prop
  apply (show Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 (0 : Matrix (Fin M) (Fin M) ℂ)) from
    by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [mul_smul_comm, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hu _ (by simpa using hη)))]

/-- For a finite Lehmann propagator with positive weights and a finite limiting self-energy,
the quasiparticle secular equation detects exactly its poles. -/
theorem isPole_iff_det_dyson_eq_zero
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k)
    (hW : ∀ k, (W k).PosSemidef) (hsum : ∑ k, W k = 1)
    (hSigma : Tendsto (fun η : ℝ => selfEnergy h G (x + I * η)) (𝓝[>] 0) (𝓝 S)) :
    IsPole G x ↔ ((x : ℂ) • 1 - h - S).det = 0 := by
  have hu (z : ℂ) (hz : 0 < z.im) : IsUnit (G z) := by
    rw [hG z hz]
    exact isUnit_lehmann hW hsum hz
  constructor
  · rintro ⟨R, hR, hlim⟩
    have hker := dyson_mul_residue hu hSigma hlim
    by_contra hd
    have hinv := congrArg (fun A => ((x : ℂ) • 1 - h - S)⁻¹ * A) hker
    rw [← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mul, mul_zero] at hinv
    exact hR hinv
  · intro hd
    by_contra hp
    have hw (k : ι) (hk : ω k = x) : W k = 0 := by
      by_contra hn
      exact hp ((isPole_iff_exists_weight hG hW).mpr ⟨k, hk, hn⟩)
    have hlim := (tendsto_inv_of_selfEnergy hSigma).mul (tendsto_of_no_weight hG hw)
    have hone : ((x : ℂ) • 1 - h - S) * (∑ k, ((x : ℂ) - ω k)⁻¹ • W k) = 1 := by
      apply tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hu _ (by simpa using hη)))).symm
    have hdet := congrArg det hone
    rw [det_mul, hd, zero_mul, det_one] at hdet
    exact zero_ne_one hdet

end Lehmann

/-- In a number-conserving finite system the actual poles are the adjacent-sector excitation
energies with a nonzero addition or removal weight. Degeneracies and zero ensemble weights
are allowed. -/
theorem isPole_greenEns_iff {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H)
    {N n : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    (hens : IsNEnsemble N w Ψ) (he : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) :
    IsPole (greenEns H w Ψ) x ↔ ∃ p, ensPole hH N E p = x ∧ ensWeight hH N w Ψ p ≠ 0 :=
  isPole_iff_exists_weight (fun _ hz => greenEns_eq_ensSector hc hens.2.2 he hz)
    (ensWeight_posSemidef hens.1 Ψ)

/-- For a free propagator the poles are exactly the orbital eigenvalues, with arbitrary
degeneracies. -/
theorem isPole_greenFree_iff {h : Matrix (Fin M) (Fin M) ℂ} (hh : h.IsHermitian) :
    IsPole (greenFree h) x ↔ ∃ k, hh.eigenvalues k = x := by
  let u (k : Fin M) := (hh.eigenvectorBasis k).ofLp
  have hexp (z : ℂ) (hz : 0 < z.im) : greenFree h z =
      ∑ k, (z - hh.eigenvalues k)⁻¹ • vecMulVec (u k) (star (u k)) := by
    ext i j
    simp [greenFree_eq_sum hh hz, Matrix.sum_apply, vecMulVec_apply, u, div_eq_inv_mul]
  have hne (k : Fin M) : u k ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hh.eigenvectorBasis.orthonormal.ne_zero k)
  rw [isPole_iff_exists_weight hexp (fun k => posSemidef_vecMulVec_self_star (u k))]
  simp [hne]

end QM.Green
