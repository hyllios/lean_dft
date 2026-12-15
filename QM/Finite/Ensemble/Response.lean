/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.GibbsVariational

/-!
# Static thermal response on finite Hilbert spaces

## Main results

* `continuous_gibbs` gives continuity along any continuous Hermitian family.
* `gibbs_response_le` compares the expectations of the Hamiltonian change.
* `gibbs_eq_of_response_eq` and `scalar_of_gibbs_eq` give the equality case.
-/

namespace QM.Finite

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d]

/-- At fixed inverse temperature a continuous Hamiltonian gives a continuous state. -/
theorem continuous_gibbs {X : Type*} [TopologicalSpace X] {H : X → Matrix d d ℂ}
    (hh : Continuous H) (hH : ∀ x, (H x).IsHermitian) (β : ℝ) :
    Continuous (fun x => gibbs (H x) β) := by
  have hc : Continuous (fun v => boltzmann (H v) β) := by
    simp_rw [boltzmann_eq_exp (hH _)]
    have hexp : Continuous (NormedSpace.exp : Matrix d d ℂ → Matrix d d ℂ) :=
      continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    exact hexp.comp (show Continuous (fun v => ((-β : ℝ) : ℂ) • H v) by fun_prop)
  have hz : Continuous (fun v => partitionFn (H v) β) := by
    unfold partitionFn
    fun_prop
  have hn (v : X) : (partitionFn (H v) β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partitionFn_pos (hH v) β).ne'
  unfold gibbs
  fun_prop (disch := exact hn _)

variable {H K : Matrix d d ℂ} (hK : K.IsHermitian) (hH : H.IsHermitian)
    {β : ℝ} (hb : 0 < β)

include hK hH hb

/-- The equilibrium expectation of a perturbation decreases when it is applied. -/
theorem gibbs_response_le :
    (gibbs K β * (K - H)).trace.re ≤ (gibbs H β * (K - H)).trace.re := by
  have h := peierls_bogoliubov hH hK hb
  rw [← neg_sub K, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith [peierls_bogoliubov hK hH hb]

theorem gibbs_eq_of_response_eq
    (he : (gibbs K β * (K - H)).trace.re = (gibbs H β * (K - H)).trace.re) :
    gibbs K β = gibbs H β := by
  have h₁ := peierls_bogoliubov hK hH hb
  have h₂ := peierls_bogoliubov hH hK hb
  rw [← he] at h₁
  have hs : gibbsState hK β = gibbsState hH β := by
    apply (freeEnergy_eq_iff hH hb _).mp
    have hg := freeEnergy_gibbsState hK hb
    rw [gibbsState_mat] at hg ⊢
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h₁ h₂
    linarith
  exact congrArg (fun G => G.M.mat) hs

theorem scalar_of_gibbs_eq (h : gibbs K β = gibbs H β) :
    ∃ c : ℝ, K - H = (c : ℂ) • (1 : Matrix d d ℂ) := by
  have he := congrArg (cfc Real.log) h
  rw [cfc_log_gibbs hK, cfc_log_gibbs hH] at he
  refine ⟨(Real.log (partitionFn H β) - Real.log (partitionFn K β)) / β, ?_⟩
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hb.ne')
  dsimp only
  rw [smul_smul, Complex.ofReal_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.ofReal_sub, sub_smul, smul_sub]
  linear_combination (norm := abel) -he

end QM.Finite
