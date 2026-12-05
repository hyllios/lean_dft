/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GalitskiiMigdal

/-!
# Lattice Sham–Schlüter equation

The diagonal of the occupied residue sum of the Dyson correction gives the difference
between interacting and Kohn–Sham site occupations, at a common chemical potential.
Repeated pole positions are counted once, with all their orbital weights.

## Main results

* `shamSchluter_density_error` evaluates the occupied correction at every site.
* `shamSchluter_iff_density_match` characterizes a density-reproducing local potential.
-/

namespace DFT.Lattice.KohnSham

open Matrix Complex Filter Topology QM.Green QM.ManyBody

variable {M N : ℕ}

local notation "Mat" => Matrix (Fin M) (Fin M) ℂ

/-- Boundary residue of a matrix function. Convergence for the Dyson correction is proved below. -/
noncomputable def upperResidue (F : ℂ → Mat) (p : ℝ) : Mat :=
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => (I * η) • F (p + I * η)

/-- The Dyson correction with a trial local Hartree–exchange–correlation potential. -/
noncomputable def shamSchluterCorrection (h : Mat) (v : Fin M → ℝ) (G : ℂ → Mat) (z : ℂ) : Mat :=
  let V := diagonal (fun i => (v i : ℂ))
  greenFree (h + V) z * (selfEnergy h G z - V) * G z

/-- The noninteracting density obtained by filling all orbitals below the chemical potential. -/
noncomputable def filledOrbitalDensity {s : Mat} (hs : s.IsHermitian) (μ : ℝ) (i : Fin M) : ℝ :=
  ∑ k, if hs.eigenvalues k < μ then normSq (hs.eigenvectorBasis k i) else 0

private noncomputable def orbitalWeight {s : Mat} (hs : s.IsHermitian) (k : Fin M) : Mat :=
  vecMulVec (hs.eigenvectorBasis k) (star ⇑(hs.eigenvectorBasis k))

private theorem free_lehmann {s : Mat} (hs : s.IsHermitian) (z : ℂ) (hz : 0 < z.im) :
    greenFree s z = ∑ k, (z - hs.eigenvalues k)⁻¹ • orbitalWeight hs k := by
  ext i j
  simp [greenFree_eq_sum hs hz, Matrix.sum_apply, orbitalWeight, vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem correction_eq_sub (h : Mat) (v : Fin M → ℝ) {s : Mat} (hs : s.IsHermitian)
    (hsplit : s = h + diagonal (fun i => (v i : ℂ))) (G : ℂ → Mat) {z : ℂ} (hz : 0 < z.im)
    (hG : IsUnit (G z)) : shamSchluterCorrection h v G z = G z - greenFree s z := by
  have invDiff : selfEnergy h G z - diagonal (fun i => (v i : ℂ)) =
      (greenFree s z)⁻¹ - (G z)⁻¹ := by
    rw [inv_greenFree hs hz, hsplit, selfEnergy]
    abel
  rw [shamSchluterCorrection, ← hsplit, invDiff, mul_sub, sub_mul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_greenFree hs hz)), one_mul,
    Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

variable {H : FockOp M} {Ψ : Fock M} {E μ : ℝ} {h s : Matrix (Fin M) (Fin M) ℂ} {v : Fin M → ℝ}

/-- The distinct candidate occupied poles of the two systems. Inactive poles contribute zero. -/
noncomputable def occupiedPoleSet (hH : H.IsHermitian) (E : ℝ) (hs : s.IsHermitian)
    (μ : ℝ) : Finset ℝ :=
  ((Finset.univ.image (lehmannPole hH E)) ∪ (Finset.univ.image hs.eigenvalues)).filter (· < μ)

private theorem correction_tendsto (hH : H.IsHermitian) (hs : s.IsHermitian)
    (hsplit : s = h + diagonal (fun i => (v i : ℂ)))
    (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) (p : ℝ) :
    Tendsto (fun η : ℝ => (I * η) • shamSchluterCorrection h v (greenMat H Ψ) (p + I * η))
      (𝓝[>] 0) (𝓝 (res (lehmannPole hH E) (lehmannWeight hH Ψ) p -
        res hs.eigenvalues (orbitalWeight hs) p)) := by
  have d := (tendsto_residue_of_lehmann (fun _ hz => greenMat_eq_lehmann hH he hz) p).sub
    (tendsto_residue_of_lehmann (free_lehmann hs) p)
  refine d.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz : 0 < ((p : ℂ) + I * η).im := by simpa using hη
  rw [correction_eq_sub h v hs hsplit _ hz (isUnit_greenMat hH he hn hz), smul_sub]

/-- The upper-half-plane residue of the full Dyson correction exists at every real energy. -/
theorem tendsto_shamSchluter_residue (hH : H.IsHermitian) (hs : s.IsHermitian)
    (hsplit : s = h + diagonal (fun i => (v i : ℂ)))
    (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) (p : ℝ) :
    Tendsto (fun η : ℝ => (I * η) • shamSchluterCorrection h v (greenMat H Ψ) (p + I * η))
      (𝓝[>] 0) (𝓝 (upperResidue (shamSchluterCorrection h v (greenMat H Ψ)) p)) := by
  have limit := correction_tendsto hH hs hsplit he hn p
  simpa only [upperResidue, limit.limUnder_eq] using limit

/-- The diagonal of the occupied residues of the whole self-energy correction gives the site
density error, including for a trial potential whose density differs from the interacting one. -/
theorem shamSchluter_density_error (hH : H.IsHermitian) (hc : IsNumConserving H)
    (hN : IsNState N Ψ) (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hg : IsActiveGapPure hH N Ψ E μ) (hs : s.IsHermitian)
    (hsplit : s = h + diagonal (fun i => (v i : ℂ))) (i : Fin M) :
    (rdm1 Ψ) i i - (filledOrbitalDensity hs μ i : ℂ) =
      ∑ p ∈ occupiedPoleSet hH E hs μ,
        upperResidue (shamSchluterCorrection h v (greenMat H Ψ)) p i i := by
  classical
  let T := Finset.univ.image (lehmannPole hH E) ∪ Finset.univ.image hs.eigenvalues
  let cut (x : ℝ) : ℂ := if x < μ then 1 else 0
  have occ {κ : Type} [Fintype κ] (ω : κ → ℝ) (W : κ → Mat) (hT : ∀ k, ω k ∈ T) :
      ∑ p ∈ T.filter (· < μ), res ω W p = ∑ k, cut (ω k) • W k := by
    rw [sum_smul_eq_sum_res cut ω W hT, Finset.sum_filter]
    simp [cut, ite_smul]
  have hi := occ (lehmannPole hH E) (lehmannWeight hH Ψ)
    (fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  rw [show (∑ k, cut (lehmannPole hH E k) • lehmannWeight hH Ψ k) = (rdm1 Ψ)ᵀ from
    sum_lt_lehmannWeight_of_activeGap hH hc hN he hg] at hi
  have hf := occ hs.eigenvalues (orbitalWeight hs) (fun k => by simp [T])
  have hd := congrArg (fun A : Mat => A i i) (congrArg₂ (· - ·) hi hf)
  simp only [Matrix.sub_apply, Matrix.sum_apply, transpose_apply] at hd
  rw [← Finset.sum_sub_distrib] at hd
  have freeDiag : (∑ k, (cut (hs.eigenvalues k) • orbitalWeight hs k) i i) =
      (filledOrbitalDensity hs μ i : ℂ) := by
    simp [cut, filledOrbitalDensity, orbitalWeight, vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, ite_mul, Complex.mul_conj, apply_ite Complex.ofReal]
  rw [freeDiag] at hd
  refine hd.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [upperResidue, (correction_tendsto hH hs hsplit he hn p).limUnder_eq]
  rfl

/-- The sitewise Sham–Schlüter equations hold exactly when the trial potential matches every
site density. -/
theorem shamSchluter_iff_density_match (hH : H.IsHermitian) (hc : IsNumConserving H)
    (hN : IsNState N Ψ) (he : toFockCLM H Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hg : IsActiveGapPure hH N Ψ E μ) (hs : s.IsHermitian)
    (hsplit : s = h + diagonal (fun i => (v i : ℂ))) :
    (∀ i, (rdm1 Ψ) i i = (filledOrbitalDensity hs μ i : ℂ)) ↔
      ∀ i, ∑ p ∈ occupiedPoleSet hH E hs μ,
        upperResidue (shamSchluterCorrection h v (greenMat H Ψ)) p i i = 0 := by
  simp_rw [← shamSchluter_density_error hH hc hN he hn hg hs hsplit, sub_eq_zero]

end DFT.Lattice.KohnSham
