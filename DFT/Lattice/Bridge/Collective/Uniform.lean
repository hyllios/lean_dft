/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Gibbs
import QM.ManyBody.BogoliubovVacuum

/-!
# Number-sector mixture at zero field

At vanishing source the collective density matrix is equally
weighted in either basis. Since each number vector has a sharp
particle number the full anomalous matrix vanishes.

## Main results

* `uniform` expands the fermionic density in number states.
* `anomalous_zero` evaluates all pair amplitudes.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open QM.Finite

lemma modes_project (L : ℕ) :
    modes L * (modes L)ᴴ = ∑ k : Level L, fockDensity (etaPairState L k.val) := by
  have he : small L * (small L)ᴴ = 1 := by
    simpa only [small_herm] using small_iso L
  rw [modes,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (small L),he,Matrix.one_mul]
  ext u v
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [conjTranspose_apply]
  have hc (s : Config (L + L)) : numberBasis L s k =
      phase k.val * (etaPairState L k.val).ofLp s := congrFun (number_columns k) s
  rw [hc,hc,star_mul,fockDensity,vecMulVec_apply,Pi.star_apply]
  linear_combination
    (etaPairState L k.val).ofLp u * star ((etaPairState L k.val).ofLp v) * phase_unit k.val

theorem uniform (L : ℕ) (β : ℝ) :
    ensemble L β 0 =
      ((L+1 : ℂ)⁻¹) • ∑ k : Level L, fockDensity (etaPairState L k.val) := by
  have he : boltzmann (ham L 0) β = 1 := by
    rw [diagonal_weight]
    simp [weight]
  rw [ensemble,gibbs,partition,Z_zero,he,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,modes_project]
  simp

lemma vanish (k : Level L) (i j : Fin (L + L)) :
    (fockDensity (etaPairState L k.val) * (ann i * ann j)).trace = 0 := by
  have he := etaPairState_anomalous_eq_zero (Nat.le_of_lt_succ k.isLt) i j
  rw [trace_mul_comm,fockDensity,mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at he
  exact he

theorem anomalous_zero (L : ℕ) (β : ℝ) :
    pairingMatrix (ensemble L β 0) = 0 := by
  ext i j
  rw [pairingMatrix,uniform,Matrix.smul_mul,Matrix.sum_mul,trace_smul,trace_sum]
  simp [vanish]

def correlations (ρ : FockOp (L + L)) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j => (ρ * ((pair i)ᴴ * pair j)).trace

lemma pure_correlations (Ψ : Fock (L + L)) :
    correlations (fockDensity Ψ) = onSitePairDensity Ψ := by
  ext i j
  rw [correlations,Matrix.of_apply,pair,pair,conjTranspose_mul,
    show ∀ k : Fin (L+L), (ann k)ᴴ = cre k from fun _ => conjTranspose_conjTranspose _,
    show ∀ k : Fin (L+L), (ann k)ᴴ = cre k from fun _ => conjTranspose_conjTranspose _,
    trace_mul_comm,fockDensity,mul_vecMulVec,trace_vecMulVec,← mulVec_mulVec,← mulVec_mulVec,
    ← mulVec_mulVec,onSitePairDensity,submatrix_apply,rdm2,EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem mean_correlations (L : ℕ) (β : ℝ) :
    correlations (ensemble L β 0) =
      (L+1 : ℂ)⁻¹ • ∑ k : Level L, onSitePairDensity (etaPairState L k.val) := by
  simp_rw [← pure_correlations]
  ext i j
  simp only [correlations,Matrix.of_apply,uniform,Matrix.smul_mul,Matrix.sum_mul,trace_smul,
    trace_sum,Matrix.smul_apply,Matrix.sum_apply]

end

end DFT.Lattice.Bridge.Collective
