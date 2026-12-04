/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.NormPreservingFlow
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.ODE

/-!
# A shared-field Galerkin equation on the finite spin space

## Main results

* `spin_cutoff_ode` gives a unique norm-preserving trajectory for a real common
  field on the entire data interval. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology
open scoped InnerProductSpace

variable {N D : ℕ} [NeZero N] {ι : Type*} [Fintype ι]

/-- The spatial cutoff in each spin component, with the direct sum Hilbert norm. -/
abbrev SpinCutoffSpace (ι : Type*) (S : Finset (Fin N → Mom D)) := PiLp 2 (fun _ : ι => NxE S)

/-- The compressed Hamiltonian acts on each component in the same field. -/
noncomputable def spinCutoffLin (S : Finset (Fin N → Mom D)) (v W : Fn D)
    (x : SpinCutoffSpace ι S) : SpinCutoffSpace ι S := WithLp.toLp 2 fun i => nxLin v S W (x i)

private theorem norm_le_components {S : Finset (Fin N → Mom D)} (x : SpinCutoffSpace ι S)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ √(Fintype.card ι) * B := by
  have ha : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * B^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖x i‖^2 ≤ ∑ _ : ι, B^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
      _ = _ := by simp
  simpa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt ha

/-- A time-continuous field with uniform local Lipschitz and size bounds in L² gives
a unique continuously differentiable spinor with conserved total norm. -/
theorem spin_cutoff_ode {S : Finset (Fin N → Mom D)} (hD : D ≤ 3) {v : Fn D}
    (hv : VeeAssumption v) (G : ℝ → SpinCutoffSpace ι S → Fn D)
    (hm : ∀ t x, MemHs 2 (G t x)) (hr : ∀ t x, IsReal (G t x))
    (hl : ∀ R : ℝ, ∃ C ≥ 0, ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      normL2Sq (G t x - G t y) ≤ C * ‖x - y‖^2)
    (hb : ∀ R : ℝ, ∃ M ≥ 0, ∀ t x, ‖x‖ ≤ R → normL2Sq (G t x) ≤ M)
    (hc : ∀ x t, Tendsto (fun u => normL2Sq (G u x - G t x)) (𝓝 t) (𝓝 0))
    {T : ℝ} (hT : 0 ≤ T) (x₀ : SpinCutoffSpace ι S) :
    let F := fun t x => spinCutoffLin S v (G t x) x
    ∃ ψ : ℝ → SpinCutoffSpace ι S, ψ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 T) t) ∧
      ContinuousOn (fun t => F t (ψ t)) (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = ‖x₀‖) ∧
      ∀ φ : ℝ → SpinCutoffSpace ι S, φ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (F t (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  intro F
  apply ForMathlib.norm_preserving_flow F _ _ _ hT x₀
  · intro R
    obtain ⟨C,hC,hL⟩ := hl R
    obtain ⟨M,hM,hB⟩ := hb R
    let A := nxKS S + N * √M + N * N * √(normL2Sq v)
    let K := √(S.card) * (A + N * √C * max R 0)
    have ha : 0 ≤ A := by dsimp [A]; exact add_nonneg (add_nonneg (nx_KS_nonneg _) (by positivity)) (by positivity)
    have hk : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨√(Fintype.card ι) * K, by positivity, fun t x y hx hy => ?_⟩
    rw [mul_assoc]
    apply norm_le_components _ (mul_nonneg hk (norm_nonneg _))
    intro i
    have h1 := Real.sqrt_le_sqrt (hB t x hx)
    have h2 := Real.sqrt_le_sqrt (hL t x y hx hy)
    rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)] at h2
    have hd : ‖x i - y i‖ ≤ ‖x-y‖ := PiLp.norm_apply_le (x-y) i
    have hy' := (PiLp.norm_apply_le y i).trans (hy.trans (le_max_left R 0))
    refine (nx_lin_sub_le hv (hm t x).memL2 (hm t y).memL2 (x i) (y i)).trans ?_
    calc _ ≤ √(S.card) * (A * ‖x-y‖ + N * (√C * ‖x-y‖) * max R 0) := by dsimp [A]; gcongr
      _ = _ := by dsimp [K]; ring
  · intro x t
    let A := √(Fintype.card ι) * (√(S.card) * N * ‖x‖)
    have hh := ((hc x t).sqrt).const_mul A
    refine squeeze_zero (fun u => norm_nonneg _) (fun u => ?_) (by simpa using hh)
    calc _ ≤ √(Fintype.card ι) * (√(S.card) * (N * √(normL2Sq (G u x - G t x)) * ‖x‖)) := by
            apply norm_le_components _ (by positivity)
            intro i
            have h := nx_lin_sub_le hv (hm u x).memL2 (hm t x).memL2 (x i) (x i)
            simp only [sub_self,norm_zero,mul_zero,zero_add] at h
            exact h.trans (by gcongr; exact PiLp.norm_apply_le _ _)
      _ = _ := by dsimp [A]; ring
  · intro t x
    rw [PiLp.inner_apply,Complex.re_sum]
    exact Finset.sum_eq_zero fun i _ => nx_re_inner_lin hD hv (hr t x) (hm t x) (x i)

end DFT.Continuum.Torus.TimeDependent.Density
