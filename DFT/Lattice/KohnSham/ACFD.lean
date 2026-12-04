/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.Hartree
import QM.Finite.ImaginaryResponse
import Mathlib.Algebra.Order.Star.Real

/-!
# The adiabatic-connection fluctuation–dissipation formula on a lattice

Along the adiabatic connection `T + tW + v_t` at fixed density `ρ`, suppose each coupling
`t ∈ [0, 1]` has a nondegenerate ground state `ψ_t` with density `ρ`. The fluctuation–dissipation
theorem turns the pair covariances of D1's coupling integral into frequency integrals of the
density–density response `χ_t(iω)`. Subtracting the noninteracting (`t = 0`) term, which is the
exchange energy of the noninteracting ground state, gives the correlation energy

`E_c = -(1/2π) ∫₀¹ dt ∫₀^∞ dω Σ_ij w_ij (χ_t(iω) - χ_0(iω))_ij`.

## Main results

* `densityResponse` is the site-resolved imaginary-frequency density response.
* `pairOccupation_sub_eq_integral` is the fluctuation–dissipation identity for site occupations.
* `xcEnergy_sub_exchange_eq_acfd` is the ACFD formula for the correlation energy.
-/

namespace DFT.Lattice.KohnSham

open Matrix MeasureTheory Set Real QM.Finite DFT.Lattice.HK

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

/-- The density–density response `χ(iω)_ij` of the ground state `ψ` of `H` to the site
occupations `n_i`. -/
noncomputable def densityResponse (H : Matrix C C ℝ) (ψ : C → ℝ) (n : V → C → ℝ) (ω : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j => imagResponse H ψ (diagonal (n i)) (diagonal (n j)) ω

omit [Fintype V] in
private lemma pairOccupation_vecMulVec (n : V → C → ℝ) (ψ : C → ℝ) (i j : V) :
    pairOccupation n (vecMulVec ψ ψ) i j =
      ψ ⬝ᵥ ((diagonal (n i) * diagonal (n j)) *ᵥ ψ) := by
  simp only [pairOccupation, ensDens, vecMulVec_apply, dotProduct, diagonal_mul_diagonal,
    mulVec_diagonal]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fintype V] in
private lemma qf_diagonal (n : V → C → ℝ) (ψ : C → ℝ) (i : V) :
    qf (diagonal (n i)) ψ = dens n ψ i := by
  simp only [qf, dotProduct, mulVec_diagonal, dens]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

variable [Nonempty C]

omit [Fintype V] [Nonempty C] in
/-- **Fluctuation–dissipation for site occupations.** For a nondegenerate normalized ground
state, `∫₀^∞ χ(iω)_ij dω = -π (⟨n_i n_j⟩ - ρ_i ρ_j)`. -/
theorem pairOccupation_sub_eq_integral {H : Matrix C C ℝ} (hH : H.IsSymm) (n : V → C → ℝ)
    {ψ : C → ℝ} (hψ : IsGroundState H ψ) (hn : ψ ⬝ᵥ ψ = 1)
    (hnd : ∀ φ, IsGroundState H φ → ∃ c : ℝ, φ = c • ψ) (i j : V) :
    IntegrableOn (fun ω => densityResponse H ψ n ω i j) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), densityResponse H ψ n ω i j =
        -π * (pairOccupation n (vecMulVec ψ ψ) i j - dens n ψ i * dens n ψ j) := by
  have h := integral_imagResponse (B := diagonal (n j)) hH (isSymm_diagonal (n i)) hψ hn hnd
  simp only [densityResponse, of_apply]
  rw [pairOccupation_vecMulVec, ← qf_diagonal, ← qf_diagonal]
  exact h

/-- At a normalized ground state of `hamN H0 n v`, the Lieb functional equals the
expectation of `H0`. -/
private lemma lieb_eq_trv {H0 : Matrix C C ℝ} (hH0 : H0.IsSymm) (n : V → C → ℝ) (v : V → ℝ)
    {ψ : C → ℝ} (hψ : IsGroundState (hamN H0 n v) ψ) (hn : ψ ⬝ᵥ ψ = 1) :
    lieb H0 n (dens n ψ) = Scope.trv H0 (vecMulVec ψ ψ) := by
  have h := (lieb_duality hH0 n v).2 ψ hψ hn
  have hE : Egs H0 n v = qf H0 ψ + ∑ i, v i * dens n ψ i := by
    unfold Egs
    rw [← qf_groundState_eq (hamN_isSymm hH0 n v) hψ hn, qf_hamN]
  have htrv : Scope.trv H0 (vecMulVec ψ ψ) = qf H0 ψ := by
    simp only [Scope.trv, RCLike.re_to_real, trace, diag, vecMulVec, qf,
      dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [of_apply]
    ring
  rw [htrv]
  have hd : v ⬝ᵥ dens n ψ = ∑ i, v i * dens n ψ i := rfl
  linarith

/-- **Adiabatic-connection fluctuation–dissipation theorem (lattice).** Suppose that for every
coupling `t ∈ [0, 1]` the state `ψ t` is a normalized, nondegenerate ground state of
`T + t W + v_t` with density `ρ`. Then the correlation energy, i.e. the exchange–correlation
energy minus the exchange energy of the noninteracting ground state `ψ 0`, is the coupling and
imaginary-frequency integral of the interaction-weighted change in the density response. -/
theorem xcEnergy_sub_exchange_eq_acfd {T : Matrix C C ℝ} (hT : T.IsSymm) (U : PairInteraction V)
    (n : V → C → ℝ) {ρ : V → ℝ} (v : ℝ → V → ℝ) (ψ : ℝ → C → ℝ)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      IsGroundState (hamN (T + t • pairHamiltonian U n) n (v t)) (ψ t) ∧ ψ t ⬝ᵥ ψ t = 1 ∧
        dens n (ψ t) = ρ ∧ ∀ φ, IsGroundState (hamN (T + t • pairHamiltonian U n) n (v t)) φ →
          ∃ c : ℝ, φ = c • ψ t) :
    xcEnergy T U n ρ - (1 / 2 : ℝ) *
        ∑ i, ∑ j, U.weight i j * (pairOccupation n (vecMulVec (ψ 0) (ψ 0)) i j - ρ i * ρ j) =
      -(1 / (2 * π)) * ∫ t in (0 : ℝ)..1, ∫ ω in Ioi (0 : ℝ), ∑ i, ∑ j, U.weight i j *
        (densityResponse (hamN (T + t • pairHamiltonian U n) n (v t)) (ψ t) n ω i j -
          densityResponse (hamN T n (v 0)) (ψ 0) n ω i j) := by
  set W := pairHamiltonian U n
  have hW : W.IsSymm := isSymm_pairHamiltonian U n
  have hHt (t : ℝ) : (hamN (T + t • W) n (v t)).IsSymm :=
    hamN_isSymm (hT.add (hW.smul t)) n (v t)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hρ : ρ ∈ DensDomain n := (hψ 0 h0).2.2.1 ▸ dens_mem_domain n (hψ 0 h0).2.1
  set Γ : ℝ → Matrix C C ℝ := fun t => vecMulVec (ψ t) (ψ t)
  set F : ℝ → ℝ := fun t =>
    ∑ i, ∑ j, U.weight i j * (pairOccupation n (Γ t) i j - ρ i * ρ j)
  -- the minimizing ensembles of D1
  have hmin : ∀ t ∈ Ioo (0 : ℝ) 1, Γ t ∈ Scope.densMats ∧ ensDens n (Γ t) = ρ ∧
      lieb (T + t • W) n ρ = Scope.trv (T + t • W) (Γ t) := by
    intro t ht
    obtain ⟨hgs, hn, hd, -⟩ := hψ t (Ioo_subset_Icc_self ht)
    refine ⟨⟨by simpa [Γ] using posSemidef_vecMulVec_self_star (ψ t), ?_⟩, ?_, ?_⟩
    · simp only [Γ, trace_vecMulVec]
      exact hn
    · rw [← hd]
      funext i
      simp [Γ, ensDens, dens, vecMulVec_apply, sq]
    · rw [← hd]
      exact lieb_eq_trv (hT.add (hW.smul t)) n (v t) hgs hn
  -- integrability of the coupling integrand, as in D1
  have hF : IntervalIntegrable F volume 0 1 := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_lieb_coupling hT hW n hρ
    have hInt : IntervalIntegrable (fun t => Scope.trv W (Γ t)) volume 0 1 :=
      (hK.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv).congr_ae
        (trv_ae_eq_deriv_lieb_coupling hT hW n hρ Γ hmin).symm
    have hFeq : F = fun t => 2 * Scope.trv W (Γ t) - 2 * hartreeEnergy U ρ := by
      funext t
      simp only [F, W, trv_pairHamiltonian, hartreeEnergy, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hFeq]
    exact (hInt.const_mul 2).sub intervalIntegrable_const
  -- the frequency integral at each coupling
  have hω : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ ω in Ioi (0 : ℝ), ∑ i, ∑ j, U.weight i j *
        (densityResponse (hamN (T + t • W) n (v t)) (ψ t) n ω i j -
          densityResponse (hamN T n (v 0)) (ψ 0) n ω i j)) = -π * (F t - F 0) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hgs, hn, hd, hnd⟩ := hψ t ht
    obtain ⟨hgs0, hn0, hd0, hnd0⟩ := hψ 0 h0
    simp only [zero_smul, add_zero] at hgs0 hnd0
    have hH0 : (hamN T n (v 0)).IsSymm := by simpa using hHt 0
    have e1 := pairOccupation_sub_eq_integral (hHt t) n hgs hn hnd
    have e0 := pairOccupation_sub_eq_integral hH0 n hgs0 hn0 hnd0
    have hij (i j : V) : Integrable (fun ω => U.weight i j *
        (densityResponse (hamN (T + t • W) n (v t)) (ψ t) n ω i j -
          densityResponse (hamN T n (v 0)) (ψ 0) n ω i j)) (volume.restrict (Ioi 0)) :=
      ((e1 i j).1.sub (e0 i j).1).const_mul _
    have key (i j : V) : ∫ ω in Ioi (0 : ℝ), U.weight i j *
        (densityResponse (hamN (T + t • W) n (v t)) (ψ t) n ω i j -
          densityResponse (hamN T n (v 0)) (ψ 0) n ω i j) =
        -π * (U.weight i j * (pairOccupation n (vecMulVec (ψ t) (ψ t)) i j - ρ i * ρ j) -
          U.weight i j * (pairOccupation n (vecMulVec (ψ 0) (ψ 0)) i j - ρ i * ρ j)) := by
      rw [integral_const_mul, integral_sub (e1 i j).1 (e0 i j).1, (e1 i j).2, (e0 i j).2, hd, hd0]
      ring
    calc _ = ∑ i, ∑ j, ∫ ω in Ioi (0 : ℝ), U.weight i j *
          (densityResponse (hamN (T + t • W) n (v t)) (ψ t) n ω i j -
            densityResponse (hamN T n (v 0)) (ψ 0) n ω i j) := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
          exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hij i j
      _ = _ := by
          simp only [key, F, Γ, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [intervalIntegral.integral_congr hω, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hF intervalIntegrable_const, intervalIntegral.integral_const,
    xcEnergy_eq_integral_covariance hT U n hρ Γ hmin]
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [F, sub_zero, smul_eq_mul, one_mul]
  field_simp
  ring

end DFT.Lattice.KohnSham
