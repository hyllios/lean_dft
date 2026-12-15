/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Standard
import QM.Schrodinger.Dirac.Resolvent
import QM.Schrodinger.Dirac.Coulomb

/-! # Essential self-adjointness of Dirac–Coulomb by the Hardy bound -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

lemma Frame.relative (M : Frame) {c : ℝ} (hc : 0 < c) (ν : ℝ) (f : core) :
    ‖potential ν f‖ ≤ 2 * |ν| / c * ‖J (M.D c f.val)‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, sq_abs, M.norm_sq]
  refine (mul_le_mul_of_nonneg_right (hardy ν f) (sq_nonneg c)).trans ?_
  rw [mul_add]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

theorem Frame.coulomb (M : Frame) {c ν : ℝ} (h : 2 * |ν| < c) :
    (M.free c + op (potential ν)).IsEssentiallySelfAdjoint ∧
      (M.free c + op (potential ν)).closure.domain = (M.free c).closure.domain := by
  have hc : 0 < c := lt_of_le_of_lt (by positivity) h
  have hd : (M.free c).domain ≤ (op (potential ν)).domain := le_rfl
  refine LinearPMap.isEssentiallySelfAdjoint_add_of_relBound (a := 2 * |ν| / c)
    (b := 0) hd ?_ (M.essential c) (potential_symmetric ν) (by positivity)
      ((div_lt_one hc).mpr (by simpa using h)) le_rfl
  rintro ⟨_, f, rfl⟩
  let A := J.toLinearMap.comp ((M.D c).comp core.subtype)
  rw [zero_mul, add_zero]
  change ‖op (potential ν) ⟨J f.val, ⟨f, rfl⟩⟩‖ ≤
    2 * |ν| / c * ‖op A ⟨J f.val, ⟨f, rfl⟩⟩‖
  rw [op_apply (potential ν) f ⟨f, rfl⟩, op_apply A f ⟨f, rfl⟩]
  exact M.relative hc ν f

/-- The point nucleus on the punctured spinor domain in the standard representation. -/
def hamiltonian (c ν : ℝ) := standard.free c + op (potential ν)

/-- At small coupling the Coulomb singularity leaves the free closure domain unchanged. -/
theorem dirac_coulomb {c ν : ℝ} (h : 2 * |ν| < c) :
    (hamiltonian c ν).IsEssentiallySelfAdjoint ∧
      (hamiltonian c ν).closure.domain = (standard.free c).closure.domain :=
  standard.coulomb h

end QM.Schrodinger.Dirac
end
