/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Space
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction on real potentials

## Main results

* `fixed_field` gives a unique fixed point for a contraction of the closed
  real L² ball, expressed directly in Fourier coefficients.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped NNReal

/-- Admissible real perturbations of norm at most r. -/
structure InBall (r : ℝ) (V : Fn D) : Prop where
  mem : MemL2 V
  real : IsReal V
  bound : l2 V ≤ r

variable {r : ℝ}

lemma zero_inBall (D : ℕ) (hr : 0 ≤ r) : InBall r (0 : Fn D) := by
  refine ⟨by simp [MemL2], by intro q; simp, ?_⟩
  simpa [l2, normL2Sq] using hr

private def fieldBall (D : ℕ) (r : ℝ) :=
  {x : Fields D | IsReal x.val} ∩ {x : Fields D | ‖x‖ ≤ r}

private lemma fieldBall_closed (D : ℕ) (r : ℝ) : IsClosed (fieldBall D r) :=
  (field_closed D).inter (isClosed_le continuous_norm continuous_const)

private def pack {V : Fn D} (h : InBall r V) : fieldBall D r :=
  let x : Fields D := ⟨V, fields_iff.mpr h.mem⟩
  ⟨x, h.real, (fields_norm x).symm.le.trans h.bound⟩

private lemma unpack (x : fieldBall D r) : InBall r x.val.val :=
  ⟨fields_mem _,x.property.1,(fields_norm _).le.trans x.property.2⟩

theorem fixed_field (hr : 0 < r) (F : Fn D → Fn D)
    (maps : ∀ V, InBall r V → InBall r (F V))
    (lip : ∀ V U, InBall r V → InBall r U → l2 (F V - F U) ≤ 1 / 2 * l2 (V - U)) :
    ∃! V : Fn D, InBall r V ∧ F V = V := by
  let : Nonempty (fieldBall D r) := ⟨pack (zero_inBall D hr.le)⟩
  let : IsClosed (fieldBall D r) := fieldBall_closed D r
  let T := fun x : fieldBall D r ↦ pack (maps _ (unpack x))
  have hd (x y : fieldBall D r) : dist x y = l2 (x.val.val - y.val.val) := by
    change dist x.val y.val = _
    rw [dist_eq_norm, ← fields_norm, lp.coeFn_sub]
    rfl
  have hc : ContractingWith (1/2 : ℝ≥0) T := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [hd, hd, NNReal.coe_div]
    norm_num
    exact lip _ _ (unpack x) (unpack y)
  let x := ContractingWith.fixedPoint T hc
  have he : T x = x := hc.fixedPoint_isFixedPt
  refine ⟨x.val.val, ⟨unpack x, congrArg (fun y : fieldBall D r ↦ y.val.val) he⟩, ?_⟩
  rintro V ⟨hv,heq⟩
  have h : T (pack hv) = pack hv := Subtype.ext (lp.ext heq)
  exact congrArg (fun y : fieldBall D r ↦ y.val.val) (hc.fixedPoint_unique h)

end DFT.Continuum.Torus.Bose.Box
