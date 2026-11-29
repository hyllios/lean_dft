/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SturmLiouville.Solve

/-!
# Dirichlet eigenpairs on `[0, 1]` are simple

A Dirichlet eigenpair `(E, y)` of `-d²/dx² + W` is, together with `y'`, a solution of the
first-order system `(y, y')' = (y', (W - E) y)` on `[0, 1]`; by uniqueness for this system, `y` is
`y'(0)` times the shooting solution, `y'(0) ≠ 0`, and every zero of `y` is simple.

* `IsDirichletEigen`: Dirichlet eigenpairs.
* `IsDirichletEigen.eq_smul`, `IsDirichletEigen.deriv_ne_zero`: simplicity.
-/

namespace SturmLiouville

open Set Filter Topology Real

/-- `(E, y)` is a **Dirichlet eigenpair** of `-d²/dx² + W` on `[0, 1]`. -/
def IsDirichletEigen (W : C01) (E : ℝ) (y : ℝ → ℝ) : Prop :=
  y ∈ Dom ∧ (∃ t ∈ Ioo (0 : ℝ) 1, y t ≠ 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, -deriv (deriv y) t + iccExt W t * y t = E * y t

/-! ### Uniqueness on `[0, 1]` -/

/-- A solution of the linear system on `[0, 1]` vanishing at one point of `[0, 1]` vanishes on
`[0, 1]`. -/
lemma eq_zero_on_Icc {V : ℝ → ℝ} {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, |V t| ≤ B)
    {β : ℝ → ℝ × ℝ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (field V t (β t)) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (h0 : β t₀ = 0) : ∀ t ∈ Icc (0 : ℝ) 1, β t = 0 := by
  have hc : ContinuousOn β (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hz : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ × ℝ)) (field V t 0) t := fun t => by
    convert hasDerivAt_const t (0 : ℝ × ℝ) using 1
    simp [field]
  intro t ht
  rcases le_total t₀ t with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := field V) (s := fun _ => univ)
      (K := Real.toNNReal (1 + B)) (f := β) (g := fun _ => 0)
      (fun s hs => lipschitz_field' (hB s ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩))
      (hc.mono (Icc_subset_Icc ht₀.1 ht.2))
      (fun s hs => (hd s ⟨ht₀.1.trans hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun s _ => (hz s).hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨h, le_rfl⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := field V) (s := fun _ => univ)
      (K := Real.toNNReal (1 + B)) (f := β) (g := fun _ => 0)
      (fun s hs => lipschitz_field' (hB s ⟨ht.1.trans hs.1.le, hs.2.trans ht₀.2⟩))
      (hc.mono (Icc_subset_Icc ht.1 ht₀.2))
      (fun s hs => (hd s ⟨ht.1.trans hs.1.le, hs.2.trans ht₀.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const (fun s _ => (hz s).hasDerivWithinAt)
      (fun _ _ => mem_univ _) h0 ⟨le_rfl, h⟩

/-! ### The coefficient `W - E` -/

/-- The coefficient `W - E` of `y'' = (W - E) y`, extended to `ℝ`. -/
noncomputable def pot (W : C01) (E t : ℝ) : ℝ := iccExt W t - E

variable {W : C01} {E : ℝ} {y : ℝ → ℝ}

lemma continuous_pot (W : C01) (E : ℝ) : Continuous (pot W E) :=
  (continuous_iccExt W).sub continuous_const

lemma abs_iccExt_le (W : C01) (t : ℝ) : |iccExt W t| ≤ ‖W‖ := by
  have := W.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  rwa [Real.norm_eq_abs] at this

lemma abs_pot_le (W : C01) (E t : ℝ) : |pot W E t| ≤ ‖W‖ + |E| := by
  have h1 := abs_le.mp (abs_iccExt_le W t)
  have h2 := le_abs_self E
  have h3 := neg_abs_le E
  simp only [pot]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- An eigenfunction together with its derivative solves the first-order system on `[0, 1]`. -/
lemma IsDirichletEigen.hasDerivAt (hy : IsDirichletEigen W E y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (y s, deriv y s)) (field (pot W E) t (y t, deriv y t)) t := by
  have h1 : HasDerivAt y (deriv y t) t := (diff_of_mem hy.1 t).hasDerivAt
  have hc1 : ContDiff ℝ 1 (deriv y) := (contDiff_succ_iff_deriv.1 hy.1.1).2.2
  have h2 : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    (hc1.differentiable (by norm_num) t).hasDerivAt
  have heq := hy.2.2 t ht
  convert h1.prodMk h2 using 1
  simp only [field, pot, Prod.mk.injEq, true_and]
  linarith

/-! ### Simplicity -/

/-- **Simple zeros.** An eigenfunction and its derivative do not vanish together on `[0, 1]`. -/
theorem IsDirichletEigen.deriv_ne_zero (hy : IsDirichletEigen W E y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : y t = 0) : deriv y t ≠ 0 := by
  intro h1
  have hz := eq_zero_on_Icc (fun s _ => abs_pot_le W E s) (fun s hs => hy.hasDerivAt hs) ht
    (by simp [h0, h1])
  obtain ⟨s, hs, hys⟩ := hy.2.1
  exact hys (congrArg Prod.fst (hz s (Ioo_subset_Icc_self hs)))

/-- The shooting solution of `y'' = (W - E) y`, `(y, y')(0) = (0, 1)`, on `(-1, 2)`. -/
noncomputable def shoot (W : C01) (E : ℝ) : ℝ → ℝ × ℝ :=
  Classical.choose (exists_sol (continuous_pot W E))

lemma shoot_zero (W : C01) (E : ℝ) : shoot W E 0 = (0, 1) :=
  (Classical.choose_spec (exists_sol (continuous_pot W E))).1

lemma hasDerivAt_shoot (W : C01) (E : ℝ) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt (shoot W E) (field (pot W E) t (shoot W E t)) t :=
  (Classical.choose_spec (exists_sol (continuous_pot W E))).2

lemma Icc01_sub_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun t ht =>
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Every eigenfunction is `y'(0)` times the shooting solution on `[0, 1]`. -/
lemma IsDirichletEigen.eq_mul_shoot (hy : IsDirichletEigen W E y) :
    ∀ t ∈ Icc (0 : ℝ) 1, y t = deriv y 0 * (shoot W E t).1 := by
  set c := deriv y 0
  set β : ℝ → ℝ × ℝ := fun s => (y s, deriv y s) - c • shoot W E s
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (field (pot W E) t (β t)) t := by
    intro t ht
    convert (hy.hasDerivAt ht).sub ((hasDerivAt_shoot W E t (Icc01_sub_Ioo ht)).const_smul c)
      using 1
    simp only [β, field, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
    ext
    · simp
    · simp
      ring
  have h0 : β 0 = 0 := by
    simp [β, shoot_zero, hy.1.2.1, c]
  intro t ht
  have := congrArg Prod.fst (eq_zero_on_Icc (fun s _ => abs_pot_le W E s) hd
    ⟨le_rfl, zero_le_one⟩ h0 t ht)
  simp only [β, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
  linarith

/-- **Simplicity.** Two eigenfunctions of the same eigenvalue are proportional on `[0, 1]`. -/
theorem IsDirichletEigen.eq_smul {z : ℝ → ℝ} (hy : IsDirichletEigen W E y)
    (hz : IsDirichletEigen W E z) : ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, z t = c * y t := by
  have hy0 := hy.deriv_ne_zero ⟨le_rfl, zero_le_one⟩ hy.1.2.1
  refine ⟨deriv z 0 / deriv y 0, fun t ht => ?_⟩
  rw [hz.eq_mul_shoot t ht, hy.eq_mul_shoot t ht]
  field_simp

end SturmLiouville
