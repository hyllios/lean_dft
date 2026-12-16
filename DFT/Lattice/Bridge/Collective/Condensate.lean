/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.BoseNumber
import DFT.Lattice.Bridge.Collective.Charge

/-!
# A Bose condensate at sharp number

A mode rotation followed by arbitrary site phases transports
the local number state to a single occupied orbital. Use the
one-body matrix with the annihilation index first.

## Main results

* `number_condensate` proves that the entire population is in
  a single mode even though all field expectations vanish.
-/

namespace DFT.Lattice.Bridge.Collective

open Matrix BoseLattice.Paired
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (r : Rotation ι) (g : ι → Circle) (c : ι) (N : ℕ)

def wave (i : ι) := (g i : ℂ) * r.R i c

def cloud := Gauge.rotate g (r.apply (numberVector c N))

def boseMatrix (v : State ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟪v.y j,v.y i⟫_ℂ

lemma wave_unit : star (wave r g c) ⬝ᵥ wave r g c = 1 := by
  have he := congrArg (fun A : Matrix ι ι ℂ => A c c) r.left
  simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq] at he
  rw [dotProduct,← he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,wave,← starRingEnd_apply,map_mul,r.real,
    ← Circle.coe_inv_eq_conj,Circle.coe_inv]
  field_simp [Circle.coe_ne_zero]

lemma cloud_down (i : ι) :
    (cloud r g c N).y i =
      wave r g c i • Gauge.lift g (r.U ((numberVector c N).y c)) := by
  have h : r.mix (numberVector c N).y i = r.R i c • r.U ((numberVector c N).y c) := by
    rw [Rotation.mix,Finset.sum_eq_single c]
    · intro j _ hj
      simp [numberVector,hj]
    · simp
  change (g i : ℂ) • Gauge.lift g (r.mix (numberVector c N).y i) = _
  rw [h,Gauge.lift_smul,smul_smul,wave]

lemma cloud_mean (i : ι) :
    ⟪(cloud r g c N).x,(cloud r g c N).y i⟫_ℂ = 0 := by
  rw [cloud_down,inner_smul_right]
  change _ * ⟪Gauge.lift g (r.U _),_⟫_ℂ = _
  rw [Gauge.lift_inner,LinearIsometryEquiv.inner_map_map,number_mean,mul_zero]

lemma cloud_matrix : boseMatrix (cloud r g c N) =
    (N : ℂ) • vecMulVec (wave r g c) (star (wave r g c)) := by
  ext i j
  rw [boseMatrix,Matrix.of_apply,cloud_down,cloud_down,inner_smul_left,inner_smul_right,
    Gauge.lift_inner,LinearIsometryEquiv.inner_map_map,number_count,Matrix.smul_apply,
    vecMulVec_apply,Pi.star_apply,smul_eq_mul,← starRingEnd_apply]
  ring

theorem number_condensate :
    let v := cloud r g c N
    let u := wave r g c
    ‖v.x‖ = 1 ∧ (∀ i, ⟪v.x,v.y i⟫_ℂ = 0) ∧ star u ⬝ᵥ u = 1 ∧
    boseMatrix v = (N : ℂ) • vecMulVec u (star u) ∧
    boseMatrix v *ᵥ u = (N : ℂ) • u := by
  refine ⟨?_,cloud_mean r g c N,wave_unit r g c,cloud_matrix r g c N,?_⟩
  · change ‖Gauge.lift g (r.U (numberVector c N).x)‖ = 1
    rw [Gauge.lift_norm,LinearIsometryEquiv.norm_map,number_norm]
  · rw [cloud_matrix,smul_mulVec,vecMulVec_mulVec,wave_unit,MulOpposite.op_one,one_smul]

end

end DFT.Lattice.Bridge.Collective
