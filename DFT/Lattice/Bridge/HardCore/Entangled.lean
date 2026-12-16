/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Domain

/-!
# Strict local inequality in a pure two-site state

A single delocalized hard-core particle is a pure state with mixed
one-site reductions. Its amplitudes do not factor across the two sites.

## Main results

* `entangled` excludes every two-site product.
* `strict_data` computes the two occupations and the absent amplitudes.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody DFT.Scope ComplexConjugate
open scoped ComplexOrder

private def h : ℂ := ↑(Real.sqrt (1/2))

private lemma half : h * conj h = 1/2 := by
  have he : Real.sqrt (1/2) * Real.sqrt (1/2) = 1/2 :=
    Real.mul_self_sqrt (by norm_num)
  unfold h
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, he]
  norm_num

def bell : Config 2 → ℂ := Pi.single {0} h + Pi.single {1} h

def pure : FockOp 2 := vecMulVec bell (star bell)

theorem entangled : ¬ ∃ f : Fin 2 → Fin 2 → ℂ,
    ∀ u, bell u = ∏ i, f i (bits 2 u i) := by
  rintro ⟨f,hf⟩
  have he : bell ∅ * bell {0,1} = bell {0} * bell {1} := by
    simp [hf, Fin.prod_univ_two, bit]
    ring
  have hn : h ≠ 0 := by
    intro hz
    have hc := half
    rw [hz] at hc
    norm_num at hc
  norm_num [bell, Pi.single_apply, hn] at he

private lemma expval (A : FockOp 2) :
    (pure * A).trace =
      (A *ᵥ bell) {0} * star h + (A *ᵥ bell) {1} * star h := by
  rw [pure, trace_mul_comm, mul_vecMulVec, trace_vecMulVec]
  have hs : star bell = Pi.single {0} (star h) + Pi.single {1} (star h) := by
    ext u
    simp [bell, Pi.single_apply, apply_ite (conj : ℂ → ℂ)]
  rw [hs, dotProduct_add, dotProduct_single, dotProduct_single]

theorem strict_data :
    pure ∈ densMats ∧ data pure (fun _ => 1/2) (fun _ => 0) ∧
    ‖(0 : ℂ)‖^2 < (1/2 : ℝ) * (1-1/2) := by
  refine ⟨⟨posSemidef_vecMulVec_self_star _,?_⟩,?_,by norm_num⟩
  · have he := expval 1
    norm_num [bell, Pi.single_apply, half] at he
    exact he
  intro i
  have hb : bell = h • Pi.single {0} 1 + h • Pi.single {1} 1 := by
    ext u
    simp [bell, Pi.single_apply]
  rw [expval, expval, hb]
  simp only [mulVec_add, mulVec_smul, occupation_single, lower_single]
  have hh : h.re * h.re + h.im * h.im = 1 / 2 := by
    simpa using congrArg Complex.re half
  fin_cases i <;> norm_num [Pi.single_apply, hh]

end

end DFT.Lattice.Bridge.HardCore
