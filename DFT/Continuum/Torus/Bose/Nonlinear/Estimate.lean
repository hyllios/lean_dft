/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Reality
import DFT.Continuum.Torus.Bose.Nonlinear.Contraction

/-!
# The inverse multiplier as a preconditioner

## Main results

* `response_lower` gives a quantitative L² to H² lower bound.
* `step_bound` controls the change of a potential after one inverse step.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open scoped ComplexConjugate

variable {V U u : Fn D} {a r : ℝ}

/-- Divide by the response multiplier, including its sign. -/
def undo (β c g : ℝ) (u : Fn D) : Fn D := fun q ↦ u q / (↑(-susceptibility β c g q) : ℂ)

private lemma symbol_ne (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (q : Mom D) :
    (↑(-susceptibility β c g q) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (susceptibility_pos hD hb hc hg q).ne')

lemma response_undo (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (u : Fn D) :
    response β c g (undo β c g u) = u :=
  funext fun q ↦ mul_div_cancel₀ _ (symbol_ne hD hb hc hg q)

lemma undo_response (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (V : Fn D) :
    undo β c g (response β c g V) = V :=
  funext fun q ↦ mul_div_cancel_left₀ _ (symbol_ne hD hb hc hg q)

lemma undo_real (β c g : ℝ) (hr : IsReal u) : IsReal (undo β c g u) := by
  intro q
  simp only [undo, hr q, susceptibility_neg, map_div₀, Complex.conj_ofReal]

lemma response_mem (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (V : Fn D) :
    MemHsB 2 (response β c g V) ↔ MemL2 V := by
  have hh := scale_iff (s := 0) (response_symbol hD hb hc hg) V
  rw [zero_add, memHsB_zero_iff] at hh
  exact hh

lemma undo_mem (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (hu : MemHsB 2 u) :
    MemL2 (undo β c g u) := by
  rw [← response_mem hD hb hc hg, response_undo hD hb hc hg]
  exact hu

theorem response_lower (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ a : ℝ, 0 < a ∧ ∀ V : Fn D, MemL2 V → a * l2 V ≤ h2 (response β c g V) := by
  obtain ⟨a,ha,_,_,h⟩ := response_symbol hD hb hc hg
  refine ⟨a,ha,fun V hv ↦ ?_⟩
  have hm := (response_mem hD hb hc hg V).mpr hv
  have hp (q : Mom D) : a ^ 2 * ‖V q‖ ^ 2 ≤
      (1 + kSq q) ^ (2 : ℝ) * ‖response β c g V q‖ ^ 2 := by
    have e := scale_term 0 (fun q ↦ -susceptibility β c g q) V q
    rw [zero_add, Real.rpow_zero, one_mul] at e
    unfold response
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (h q).1 _) (sq_nonneg _)
  have he := (hv.mul_left (a ^ 2)).tsum_le_tsum hp hm
  rw [tsum_mul_left] at he
  simpa only [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, l2, h2, normHsBSq, normL2Sq]
    using Real.sqrt_le_sqrt he

/-- Solve the linear inverse after subtracting the current nonlinear error. -/
def step (β c g : ℝ) (u V : Fn D) : Fn D := undo β c g (u - error β c g V)

lemma step_fixed (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) (u V : Fn D) :
    step β c g u V = V ↔ continuum β c g V = continuum β c g 0 + u := by
  constructor
  · intro h
    have he := response_undo hD hb hc hg (u - error β c g V)
    change response β c g (step β c g u V) = _ at he
    rw [h, error] at he
    apply sub_eq_zero.mp
    calc
      _ = response β c g V - (u - (continuum β c g V - continuum β c g 0 -
          response β c g V)) := by abel
      _ = 0 := sub_eq_zero.mpr he
  · intro h
    rw [step, error, h, show u - (continuum β c g 0 + u - continuum β c g 0 -
      response β c g V) = response β c g V by abel, undo_response hD hb hc hg]


/-- Conditions coupling the response lower bound with the size of the ball. -/
structure Region (D : ℕ) (β c g a r : ℝ) : Prop where
  pos : 0 < a
  size : 0 < r
  small : r ≤ radius D c g
  lower : ∀ V : Fn D, MemL2 V → a * l2 V ≤ h2 (response β c g V)
  lip : variationConstant D β c g * r ≤ a / 2

lemma region_exists (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g) :
    ∃ a r, Region D β c g a r := by
  obtain ⟨a,ha,hl⟩ := response_lower hD hb hc hg
  have hp := variation_pos hD hb hc hg
  have hr := radius_pos hD hc hg
  refine ⟨a,min (radius D c g) (a / 2 / variationConstant D β c g),
    ha,by positivity,min_le_left _ _,hl,?_⟩
  rw [mul_comm, ← le_div_iff₀ hp]
  exact min_le_right _ _

namespace Region

variable (h : Region D β c g a r) (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
include h hD hb hc hg

lemma step_mem (hu : MemHsB 2 u) (hv : InBall r V) : MemL2 (step β c g u V) :=
  undo_mem hD hb hc hg (hs_sub hu (error_mem hD hb hc hg hv.mem hv.real (hv.bound.trans h.small)))

lemma step_real (hr : IsReal u) (hv : InBall r V) : IsReal (step β c g u V) :=
  undo_real β c g (hr.sub (error_real hD hb hc hg (small_of_le hD hv.mem
    (hv.bound.trans h.small)) hv.real))

lemma step_bound (hu : MemHsB 2 u) (hv : InBall r V) (hw : InBall r U) :
    l2 (step β c g u V - step β c g u U) ≤ 1 / 2 * l2 (V-U) := by
  have hm := qb_memL2_sub (h.step_mem hD hb hc hg hu hv) (h.step_mem hD hb hc hg hu hw)
  have he : response β c g (step β c g u V - step β c g u U) =
      error β c g U - error β c g V := by
    rw [show response β c g (step β c g u V - step β c g u U) =
        response β c g (step β c g u V) - response β c g (step β c g u U) from scale_sub _ _ _,
      step, step, response_undo hD hb hc hg, response_undo hD hb hc hg]
    abel
  have hl := h.lower _ hm
  rw [he] at hl
  have hvar := error_lipschitz hD hb hc hg h.size h.small hw.mem hv.mem hw.real hv.real
    hw.bound hv.bound
  have hx : l2 (U-V) = l2 (V-U) := by rw [l2, l2, nx_normL2Sq_comm]
  rw [hx] at hvar
  apply (mul_le_mul_iff_right₀ h.pos).mp
  exact (hl.trans hvar).trans ((mul_le_mul_of_nonneg_right h.lip (l2_nonneg _)).trans_eq (by ring))



lemma step_maps (hu : MemHsB 2 u) (hr : IsReal u) (hd : h2 u ≤ a * r / 2)
    (hv : InBall r V) : InBall r (step β c g u V) := by
  have hm := h.step_mem hD hb hc hg hu hv
  refine ⟨hm,h.step_real hD hb hc hg hr hv,?_⟩
  have hz := zero_inBall D h.size.le
  have hm0 := h.step_mem hD hb hc hg hu hz
  have h0 := h.lower _ hm0
  have he : error β c g (0 : Fn D) = 0 := by
    ext q
    simp [error, response, scale]
  have hx : response β c g (step β c g u 0) = u := by
    rw [step, response_undo hD hb hc hg, he, sub_zero]
  rw [hx] at h0
  have hhalf : l2 (step β c g u 0) ≤ r / 2 :=
    (mul_le_mul_iff_right₀ h.pos).mp ((h0.trans hd).trans_eq (by ring))
  have hk := h.step_bound hD hb hc hg hu hv hz
  rw [sub_zero] at hk
  have triangle := l2_add (qb_memL2_sub hm hm0) hm0
  rw [sub_add_cancel] at triangle
  linarith [hv.bound]

theorem local_inverse (hu : MemHsB 2 u) (hr : IsReal u) (hd : h2 u ≤ a * r / 2) :
    ∃! V : Fn D, InBall r V ∧ continuum β c g V = continuum β c g 0 + u := by
  simp_rw [← step_fixed hD hb hc hg]
  exact fixed_field h.size (step β c g u)
    (fun _ ↦ h.step_maps hD hb hc hg hu hr hd)
    (fun _ _ ↦ h.step_bound hD hb hc hg hu)

end Region

end DFT.Continuum.Torus.Bose.Box
