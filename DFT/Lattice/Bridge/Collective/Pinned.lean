/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Bare
import DFT.Lattice.Bridge.Collective.Uniform

/-!
# Pinned Gibbs state in Fock space

The zero-field state mixes one number vector with the uniform
tower state. Both have a vanishing anomalous matrix.

## Main results

* `pinned_response` identifies the derivative observable in Fock space.
* `pinned_mixture` gives the exact density matrix at zero field.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

open Real QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder

variable (m : Level L) (β : ℝ)

def pinned (h : ℝ) :=
  numberBasis L * gibbs (model m h) β * (numberBasis L)ᴴ

theorem pinned_density (h : ℝ) :
    (pinned m β h).PosSemidef ∧ (pinned m β h).trace = 1 := by
  refine ⟨(gibbs_posDef (model_herm m h) β).posSemidef.mul_mul_conjTranspose_same _,?_⟩
  rw [pinned,trace_mul_cycle,number_iso,Matrix.one_mul,trace_gibbs (model_herm _ _)]

theorem pinned_response (h : ℝ) :
    (pinned m β h * etaSource L).trace.re / (2*L) = magnet m β h := by
  rw [trace_mul_comm,pinned,← Matrix.mul_assoc,← Matrix.mul_assoc,number_action,
    Matrix.mul_assoc (numberBasis L),trace_mul_cycle,number_iso,Matrix.one_mul,trace_mul_comm,
    magnet,B,Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  ring

lemma lift_pin :
    numberBasis L * pin m * (numberBasis L)ᴴ = fockDensity (etaPairState L m.val) := by
  ext u v
  have hc (s : Config (L + L)) : numberBasis L s m =
      phase m.val * (etaPairState L m.val).ofLp s := congrFun (number_columns m) s
  rw [Matrix.mul_apply,pin]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,mul_ite,mul_one,mul_zero,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hc,hc,star_mul,fockDensity,vecMulVec_apply,Pi.star_apply]
  linear_combination
    (etaPairState L m.val).ofLp u * star ((etaPairState L m.val).ofLp v) * phase_unit m.val

lemma lift_id (L : ℕ) :
    numberBasis L * (numberBasis L)ᴴ = (L+1 : ℂ) • ensemble L β 0 := by
  have hp : (L+1 : ℂ) ≠ 0 := by exact_mod_cast (show (L : ℝ) + 1 ≠ 0 by positivity)
  rw [uniform,smul_inv_smul₀ hp,← modes_project,modes,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (small L),small_inverse,Matrix.one_mul]

def residueWeight (L : ℕ) (β : ℝ) :=
  ((L : ℝ)+1)*tailWeight L β/(1+L*tailWeight L β)

theorem pinned_mixture :
    pinned m β 0 =
      ((1-residueWeight L β : ℝ) : ℂ) • fockDensity (etaPairState L m.val) +
      (residueWeight L β : ℂ) • ensemble L β 0 := by
  have he : 1 - residueWeight L β = (1+L*tailWeight L β)⁻¹ * (1-tailWeight L β) := by
    have hp : 0 < tailWeight L β := exp_pos _
    unfold residueWeight
    field_simp
    ring
  rw [pinned,gibbs,bare_partition,bare_weights,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul,lift_pin,lift_id β,smul_add,smul_smul,smul_smul,
    smul_smul,he]
  simp only [residueWeight,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_div]
  congr 2
  ring

theorem pinned_anomalous : pairingMatrix (pinned m β 0) = 0 := by
  ext i j
  have he := congrFun (congrFun (anomalous_zero L β) i) j
  rw [pairingMatrix,Matrix.zero_apply] at he
  rw [pairingMatrix,pinned_mixture,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    trace_add,trace_smul,trace_smul,vanish,he]
  simp

end

end DFT.Lattice.Bridge.Collective
