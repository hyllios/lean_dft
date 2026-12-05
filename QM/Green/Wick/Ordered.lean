/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.MatsubaraCoupling

/-!
# Ordered imaginary-time integrals on the two sides of an external field

## Main results

* `insertion_interaction` factors an ordered Duhamel insertion into the interaction picture.
* `block_integral` evaluates a continuous linear observable on an ordered block of fields.
-/

namespace QM.Green.Wick

open Matrix QM.Finite
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Iterated integral with decreasing time coordinates on the interval from `a` to `b`. -/
noncomputable def simplex : ℕ → ℝ → ℝ → (List ℝ → ℂ) → ℂ
  | 0, _, _, f => f []
  | n + 1, a, b, f => ∫ u in a..b, simplex n a u (fun ts => f (u :: ts))

/-- The earlier external field is at zero. The external annihilator at τ splits the ordered
integration domain into two simplices. -/
noncomputable def sector (l r : ℕ) (β τ : ℝ) (f : List ℝ → List ℝ → ℂ) : ℂ :=
  simplex l τ β fun us => simplex r 0 τ (f us)

/-- Ordered matrix integral in the interaction picture. -/
noncomputable def block (D : ℝ → Matrix d d ℂ) : ℕ → ℝ → ℝ → Matrix d d ℂ
  | 0, _, _ => 1
  | n + 1, a, b => ∫ u in a..b, D u * block D n a u

private lemma continuous_block {D : ℝ → Matrix d d ℂ} (hD : Continuous D) (n : ℕ) (a : ℝ) :
    Continuous (block D n a) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
    exact (hD.mul ih).comp continuous_snd

/-- Apply a linear observable before integrating the ordered matrix word. -/
theorem block_integral {D : ℝ → Matrix d d ℂ} (hD : Continuous D) (n : ℕ) (a b : ℝ)
    (L : Matrix d d ℂ →L[ℂ] ℂ) :
    L (block D n a b) = simplex n a b fun ts => L ((ts.map D).prod) := by
  induction n generalizing L b with
  | zero => rfl
  | succ n ih =>
    have hc : Continuous (fun u => D u * block D n a u) := hD.mul (continuous_block hD n a)
    rw [block, simplex, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    let U := (LinearMap.mulLeft ℂ (D u)).toContinuousLinearMap
    exact ih u (L.comp U)

/-- Free propagation for an oriented time interval. -/
noncomputable def freeEvolution (H : Matrix d d ℂ) (t : ℝ) :=
  NormedSpace.exp ((-(t : ℂ)) • H)

private lemma evolution_mul (H : Matrix d d ℂ) (t s : ℝ) :
    freeEvolution H t * freeEvolution H s = freeEvolution H (t + s) := by
  unfold freeEvolution
  rw [exp_smul_mul_exp_smul, Complex.ofReal_add, neg_add]

private lemma picture (H V : Matrix d d ℂ) (t : ℝ) :
    heisIm H t V = freeEvolution H (-t) * V * freeEvolution H t := by
  simp [heisIm_eq_exp, freeEvolution]

theorem continuous_picture (H V : Matrix d d ℂ) : Continuous (fun t => heisIm H t V) := by
  have he : Continuous (NormedSpace.exp : Matrix d d ℂ → Matrix d d ℂ) :=
    continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt
  simp only [heisIm_eq_exp]
  exact ((he.comp (by fun_prop)).mul continuous_const).mul (he.comp (by fun_prop))

/-- Translate an absolute-time ordered block to the Duhamel insertion on the interval length. -/
theorem insertion_interaction (H V : Matrix d d ℂ) (n : ℕ) (a b : ℝ) :
    matsubaraInsertion H V n (b - a) = freeEvolution H b *
      block (fun t => heisIm H t V) n a b * freeEvolution H (-a) := by
  induction n generalizing b with
  | zero =>
    change freeEvolution H (b - a) = freeEvolution H b * 1 * freeEvolution H (-a)
    rw [Matrix.mul_one, evolution_mul, sub_eq_add_neg]
  | succ n ih =>
    let D (t : ℝ) := heisIm H t V
    let L := ((LinearMap.mulRight ℂ (freeEvolution H (-a))).comp
      (LinearMap.mulLeft ℂ (freeEvolution H b))).toContinuousLinearMap
    have hc : Continuous (fun u => D u * block D n a u) :=
      (continuous_picture H V).mul (continuous_block (continuous_picture H V) n a)
    change (∫ u in (0 : ℝ)..b - a, freeEvolution H (b - a - u) * V * matsubaraInsertion H V n u) =
      L (∫ u in a..b, D u * block D n a u)
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    have shift := intervalIntegral.integral_comp_add_left (a := 0) (b := b - a)
      (fun u => L (D u * block D n a u)) a
    rw [add_zero, add_sub_cancel] at shift
    rw [← shift]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hi := ih (a + u)
    rw [add_sub_cancel_left] at hi
    rw [hi]
    change _ = (freeEvolution H b * ((heisIm H (a + u) V) * _) * freeEvolution H (-a))
    rw [picture]
    simp only [← Matrix.mul_assoc, evolution_mul, show b + -(a + u) = b - a - u by ring, D]

/-- Subtract the vacuum contribution of the two propagation blocks from the external trace. -/
noncomputable def externalTrace (ρ A B P Q : Matrix d d ℂ) :=
  trace (ρ * P * A * Q * B) - trace (ρ * A * B) * trace (ρ * P * Q)

private noncomputable def trMap (P Q : Matrix d d ℂ) : Matrix d d ℂ →L[ℂ] ℂ :=
  ((traceLinearMap d ℂ ℂ).comp ((LinearMap.mulRight ℂ Q).comp
    (LinearMap.mulLeft ℂ P))).toContinuousLinearMap

private lemma trMap_apply (P Q X : Matrix d d ℂ) : trMap P Q X = trace (P * X * Q) := rfl

theorem sector_trace {D : ℝ → Matrix d d ℂ} (hD : Continuous D) (ρ A B : Matrix d d ℂ)
    (l r : ℕ) (β τ : ℝ) :
    externalTrace ρ A B (block D l τ β) (block D r 0 τ) =
      sector l r β τ (fun us vs => externalTrace ρ A B (us.map D).prod (vs.map D).prod) := by
  let R := block D r 0 τ
  let L := trMap ρ (A * R * B) - trace (ρ * A * B) • trMap ρ R
  have left (P : Matrix d d ℂ) : L P = externalTrace ρ A B P R := by
    simp [L, trMap_apply, externalTrace, Matrix.mul_assoc]
  rw [← left, block_integral hD, sector]
  congr 1
  funext us
  let P := (us.map D).prod
  let L' := trMap (ρ * P * A) B - trace (ρ * A * B) • trMap (ρ * P) 1
  have right (Q : Matrix d d ℂ) : L' Q = externalTrace ρ A B P Q := by
    simp [L', trMap_apply, externalTrace]
  rw [left]
  change externalTrace ρ A B P (block D r 0 τ) = simplex r 0 τ _
  rw [← right, block_integral hD]
  exact congrArg (simplex r 0 τ) (funext fun vs => right (vs.map D).prod)

private lemma zero_evolution (H : Matrix d d ℂ) : freeEvolution H 0 = 1 := by
  simp [freeEvolution]

/-- Divide an unnormalized Duhamel sector by the unperturbed partition function. -/
theorem sector_normalized {H : Matrix d d ℂ} (hh : H.IsHermitian) (V A B : Matrix d d ℂ)
    (β τ : ℝ) (l r : ℕ) :
    let K := matsubaraInsertion H V
    let D := fun t => heisIm H t V
    trace (K l (β - τ) * A * K r τ * B) / (partitionFn H β : ℂ) =
      trace (gibbs H β * block D l τ β * heisIm H τ A * block D r 0 τ * B) := by
  intro K D
  have hR := insertion_interaction H V r 0 τ
  simp only [sub_zero, neg_zero, zero_evolution, Matrix.mul_one] at hR
  change trace (matsubaraInsertion H V l (β - τ) * A * matsubaraInsertion H V r τ * B) / _ = _
  rw [insertion_interaction, hR, picture H A, gibbs_eq_exp hh]
  change _ = trace (((partitionFn H β : ℂ)⁻¹ • freeEvolution H β) * _ * _ * _ * B)
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc, D, div_eq_mul_inv,
    mul_comm (partitionFn H β : ℂ)⁻¹]

/-- Center an insertion against a normalized reference density. -/
noncomputable def center {d : Type*} [Fintype d] [DecidableEq d] (ρ V : Matrix d d ℂ) :=
  V - trace (ρ * V) • (1 : Matrix d d ℂ)

theorem picture_one (H : Matrix d d ℂ) (t : ℝ) : heisIm H t 1 = 1 := by
  rw [picture, Matrix.mul_one, evolution_mul, neg_add_cancel, zero_evolution]

theorem picture_mul (H X Y : Matrix d d ℂ) (t : ℝ) :
    heisIm H t (X * Y) = heisIm H t X * heisIm H t Y := by
  simp only [picture, Matrix.mul_assoc,
    ← Matrix.mul_assoc (freeEvolution H t) (freeEvolution H (-t)),
    evolution_mul, add_neg_cancel, zero_evolution, Matrix.one_mul]

theorem stationary_trace {H : Matrix d d ℂ} (hh : H.IsHermitian) (β : ℝ)
    (X : Matrix d d ℂ) (t : ℝ) : trace (gibbs H β * heisIm H t X) = trace (gibbs H β * X) := by
  rw [picture, gibbs_eq_exp hh]
  change trace (((partitionFn H β : ℂ)⁻¹ • freeEvolution H β) * _) =
    trace (((partitionFn H β : ℂ)⁻¹ • freeEvolution H β) * X)
  simp only [Matrix.smul_mul, trace_smul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    evolution_mul, evolution_mul, show t + β + -t = β by ring]

theorem picture_center {H : Matrix d d ℂ} (hh : H.IsHermitian) (β : ℝ)
    (V : Matrix d d ℂ) (t : ℝ) : heisIm H t (center (gibbs H β) V) =
      center (gibbs H β) (heisIm H t V) := by
  rw [center, picture, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, evolution_mul, neg_add_cancel, zero_evolution, ← picture, center,
    stationary_trace hh]

end QM.Green.Wick
