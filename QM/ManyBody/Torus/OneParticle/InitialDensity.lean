/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.OneParticle.Regularity
import QM.ManyBody.Torus.ContinuityEq
import QM.ManyBody.Torus.Position.Sobolev

/-!
# A normalized initial state whose density is outside H⁴

## Main results

`exists_initial_density_not_H4` witnesses the extra compatibility regularity in
Remark 2.8 on the one-dimensional unit torus. Statements pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open scoped ComplexConjugate

private noncomputable def amplitude (m : Mom 1) : ℝ := ((1 + kSq m) ^ 2)⁻¹
private noncomputable def exampleState (c : ℝ) : Wf 1 1 := fun p => ↑(c * amplitude (p 0))

private theorem amplitude_zero : amplitude 0 = 1 := by simp [amplitude, kSq]

private theorem state_regular (c : ℝ) : MemHsN 2 (exampleState c) ∧ MemHsN 3 (exampleState c) := by
  have hs : Summable fun m : Mom 1 => (1 + kSq m)⁻¹ := by
    simpa only [Real.rpow_neg_one] using (summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num))
  have hc := ((Equiv.funUnique (Fin 1) (Mom 1)).summable_iff.mpr hs).mul_left (c ^ 2)
  have bound (s : ℕ) (he : s = 2 ∨ s = 3) : MemHsN s (exampleState c) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hc
    · have := kSqN_nonneg p
      positivity
    · have hk : kSqN p = kSq (p 0) := Fin.sum_univ_one _
      change _ ≤ c ^ 2 * (1 + kSq (p 0))⁻¹
      rw [hk]
      simp only [exampleState, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      let r := kSq (p 0)
      have hr : 0 ≤ r := kSq_nonneg _
      change (1 + r ^ s) * (c ^ 2 * ((1 + r) ^ 2)⁻¹ ^ 2) ≤ _
      have hp : 0 < 1 + r := by positivity
      rcases he with rfl | rfl <;> change _ ≤ c ^ 2 * (1 + r)⁻¹ <;>
        field_simp <;> nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) hr,
          mul_nonneg (sq_nonneg c) (sq_nonneg r), mul_nonneg (sq_nonneg c) (pow_nonneg hr 3)]
  exact ⟨bound 2 (Or.inl rfl), bound 3 (Or.inr rfl)⟩

private theorem density_lower {c : ℝ} (hc : 0 < c) (m : Mom 1) :
    c ^ 2 * amplitude m ≤ ‖density (exampleState c) m‖ := by
  let f := exampleState c
  let sh : Fin 1 → Mom 1 := fun _ => m
  let term (p : Fin 1 → Mom 1) := c * amplitude (p 0) * (c * amplitude (p 0 + m))
  have hpos (p) : 0 ≤ term p := by
    dsimp [term, amplitude]
    positivity
  have hL := memL2N_of_memHsN (state_regular c).1
  have hs : Summable (fun p => conj (f p) * f (p + sh)) := summable_pairS hL hL sh
  have hid (p : Fin 1 → Mom 1) : conj (f p) * f (p + sh) = (term p : ℂ) := by
    simp [f, exampleState, sh, term]
  have hh : Summable term := by
    have := hs.mapL Complex.reCLM
    exact this.congr fun p => by
      change (conj (f p) * f (p + sh)).re = term p
      rw [hid, Complex.ofReal_re]
  have hupdate (p : Fin 1 → Mom 1) : Function.update p 0 (p 0 + m) = p + sh := by
    funext j
    fin_cases j
    simp [sh]
  have hr : (density f m).re = ∑' p, term p := by
    simp only [density, rhoBil, Nat.cast_one, one_mul, hupdate]
    rw [Complex.re_tsum hs]
    exact tsum_congr fun p => by rw [hid, Complex.ofReal_re]
  have hle := hh.le_tsum (0 : Fin 1 → Mom 1) (fun p _ => hpos p)
  calc c ^ 2 * amplitude m = term 0 := by simp [term, amplitude_zero, sq, mul_assoc]
    _ ≤ _ := hle.trans (hr ▸ Complex.re_le_norm _)

private theorem not_regular_of_lower {c : ℝ} (hc : 0 < c) {g : Fn 1}
    (lower : ∀ m, c ^ 2 * amplitude m ≤ ‖g m‖) : ¬MemHs 4 g := by
  intro hs
  have hle (m : Mom 1) : c ^ 4 / 8 ≤ (1 + kSq m ^ 4) * ‖g m‖ ^ 2 := by
    let r := kSq m
    have hr : 0 ≤ r := kSq_nonneg _
    have h : c ^ 2 * amplitude m ≤ ‖g m‖ := lower m
    have hpos : 0 ≤ c ^ 2 * amplitude m := by unfold amplitude; positivity
    have h1 : (1 + r) ^ 4 ≤ 8 * (1 + r ^ 4) := by
      nlinarith [sq_nonneg (r ^ 2 - 1), mul_nonneg (sq_nonneg (r - 1)) (sq_nonneg (r + 1)),
        mul_nonneg (sq_nonneg (r - 1)) (by positivity : 0 ≤ 4 * r)]
    calc c ^ 4 / 8 ≤ (1 + r ^ 4) * (c ^ 2 * amplitude m) ^ 2 := by
          change _ ≤ (1 + r ^ 4) * (c ^ 2 * ((1 + r) ^ 2)⁻¹) ^ 2
          have hp : 0 < 1 + r := by positivity
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg hc.le 4)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos h 2) (by positivity)
  have hcon : Summable (fun _ : Mom 1 => c ^ 4 / 8) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hs
  have := Finite.of_summable_const (by positivity : 0 < c ^ 4 / 8) hcon
  exact not_finite (Mom 1)

private theorem density_not_regular {c : ℝ} (hc : 0 < c) : ¬MemHs 4 (density (exampleState c)) :=
  not_regular_of_lower hc (density_lower hc)

/-- Even for one particle, normalization and the full initial state domain do
not imply H⁴ regularity of the marginal density. -/
theorem exists_initial_density_not_H4 :
    ∃ f : Wf 1 1, normL2SqN f = 1 ∧ MemHsN 2 f ∧ MemH12 f ∧ ¬ MemHs 4 (density f) := by
  let A := normL2SqN (exampleState 1)
  have hA : 0 < A := by
    have h := (memL2N_of_memHsN (state_regular 1).1).le_tsum (0 : Fin 1 → Mom 1)
      (fun _ _ => sq_nonneg _)
    change _ ≤ A at h
    simpa [exampleState, amplitude_zero] using (lt_of_lt_of_le (by
      simp [exampleState, amplitude_zero] : 0 < ‖exampleState 1 (0 : Fin 1 → Mom 1)‖ ^ 2) h)
  let c := (√A)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨exampleState c, ?_, (state_regular c).1,
    (memH12_one_iff_memHsN_three _).mpr (state_regular c).2, density_not_regular hc⟩
  have he (p) : ‖exampleState c p‖ ^ 2 = c ^ 2 * ‖exampleState 1 p‖ ^ 2 := by
    simp [exampleState, Complex.norm_real, mul_pow]
  simp only [normL2SqN, he, tsum_mul_left]
  change (√A)⁻¹ ^ 2 * A = 1
  rw [inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']

private noncomputable def currentState (c : ℝ) (p : Fin 1 → Mom 1) : ℂ :=
  ⟨c * amplitude (p 0), if p = 0 then c else 0⟩

private theorem currentState_regular (c : ℝ) {s : ℕ} (hg : MemHsN s (exampleState c)) :
    MemHsN s (currentState c) := by
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (by positivity [kSqN_nonneg p]) (sq_nonneg _)) (fun p => ?_)
    (hg.mul_left 2)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity [kSqN_nonneg p])
  rw [Complex.sq_norm, Complex.normSq_apply]
  by_cases hp : p = 0 <;> simp [currentState,exampleState,hp,amplitude_zero,mul_pow] <;>
    nlinarith [sq_nonneg (c * amplitude (p 0))]

private theorem shifted_pair_sum {a b : Wf 1 1} (ha : MemL2N a) (hb : MemL2N b) (m : Mom 1) :
    Summable (fun p => conj (a p) * b (Function.update p 0 (p 0 + m))) := by
  simpa only [update_zero_add] using summable_pairS ha hb (Pi.single 0 m)

private theorem currentState_density_lower {c : ℝ} (hc : 0 < c) (m : Mom 1) :
    c ^ 2 * amplitude m ≤ ‖density (currentState c) m‖ := by
  let f := currentState c
  let S (p : Fin 1 → Mom 1) := Function.update p 0 (p 0 + m)
  let t p := conj (f p) * f (S p)
  have hL := memL2N_of_memHsN (currentState_regular _ (state_regular c).1)
  have hs : Summable t := shifted_pair_sum hL hL m
  have ht p : 0 ≤ (t p).re := by
    simp only [t,f,currentState,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
    have hp : 0 ≤ (if p = 0 then c else 0) := by split_ifs <;> positivity
    have hS : 0 ≤ (if S p = 0 then c else 0) := by split_ifs <;> positivity
    dsimp [amplitude]
    positivity
  have h0 : c ^ 2 * amplitude m ≤ (t 0).re := by
    simp only [t,f,currentState,Complex.mul_re,Complex.conj_re,Complex.conj_im,ite_true,neg_mul,
      sub_neg_eq_add]
    simp only [S,Pi.zero_apply,zero_add,Function.update_self,amplitude_zero,mul_one]
    split_ifs <;> nlinarith [sq_nonneg c]
  have hr : (density f m).re = ∑' p, (t p).re := by
    simpa only [density,rhoBil,Nat.cast_one,one_mul] using Complex.re_tsum hs
  have hsum : Summable (fun p => (t p).re) := hs.mapL Complex.reCLM
  exact (h0.trans (hsum.le_tsum 0 fun p _ => ht p)).trans (hr ▸ Complex.re_le_norm _)

private theorem lap_currentState (c : ℝ) (p : Fin 1 → Mom 1) :
    lapOne (currentState c) p = (-(kSq (p 0)) * (c * amplitude (p 0)) : ℝ) := by
  apply Complex.ext <;> by_cases hp : p = 0 <;> simp [currentState,lapOne,hp,kSq,Complex.mul_re,Complex.mul_im]

private theorem currentState_div_re (c : ℝ) (m : Mom 1) :
    (divCurrent (currentState c) m).re = 2 * c ^ 2 * kSq m * amplitude m := by
  let f := currentState c
  have h₂ : MemHsN 2 f := currentState_regular _ (state_regular c).1
  have hIm (n : Mom 1) : (rhoBil f (lapOne f) n).im = c ^ 2 * kSq n * amplitude n := by
    let S (p : Fin 1 → Mom 1) := Function.update p 0 (p 0 + n)
    let t p := conj (f p) * lapOne f (S p)
    have hs : Summable t := shifted_pair_sum h₂.memL2N h₂.lapOne n
    have he : (rhoBil f (lapOne f) n).im = ∑' p, (t p).im := by
      simpa only [rhoBil,Nat.cast_one,one_mul] using Complex.im_tsum hs
    rw [he,tsum_eq_single 0]
    · simp only [t,f,lap_currentState,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        Complex.conj_im,currentState,ite_true,mul_zero,zero_add,S,Function.update_self,
        Pi.zero_apply,zero_add]
      ring
    · intro p hp
      simp [t,f,lap_currentState,currentState,hp,Complex.mul_im]
  have he := congrArg Complex.im (rhoBil_neg f (lapOne f) m)
  simp only [Complex.conj_im] at he
  simp only [divCurrent,Complex.mul_re,Complex.neg_re,Complex.I_re,neg_zero,zero_mul,
    Complex.neg_im,Complex.I_im,Complex.sub_im]
  rw [hIm, kSq_neg, show amplitude (-m) = amplitude m by simp [amplitude,kSq_neg]] at he
  change 0 - -1 * ((rhoBil f (lapOne f) m).im - (rhoBil (lapOne f) f m).im) = _
  rw [hIm]
  linarith

private theorem current_tail_scalar {c r z : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (he : 2*c^2*r*((1+r)^2)⁻¹ ≤ z) :
    c^4 / 4 ≤ (1+r^2)*z^2 + c^4*(1+r)⁻¹ := by
  have hp : 0 < 1+r := by positivity
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ 2*c^2*r*((1+r)^2)⁻¹) he 2
  by_cases h1 : r ≤ 1
  · have hsmall : (1:ℝ)/2 ≤ (1+r)⁻¹ := by
      rw [← one_div,div_le_div_iff₀ (by norm_num) hp]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hsmall (pow_nonneg hc.le 4),
      mul_nonneg (by positivity : 0 ≤ 1+r^2) (sq_nonneg z)]
  · have h2 : (1+r)^4 ≤ (2*r)^4 := pow_le_pow_left₀ hp.le (by linarith) 4
    have hlow : c^4/4 ≤ (1+r^2)*(2*c^2*r*((1+r)^2)⁻¹)^2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hc.le 4),
        mul_nonneg (pow_nonneg hc.le 4) (sq_nonneg r)]
    exact hlow.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hn (by positivity))
      (mul_nonneg (pow_nonneg hc.le 4) (inv_nonneg.mpr hp.le)))

private theorem currentState_obstruction {c : ℝ} (hc : 0 < c) : ¬MemHs 2 (divCurrent (currentState c)) := by
  intro hs
  have htail : Summable fun m : Mom 1 => (1 + kSq m)⁻¹ := by
    simpa only [Real.rpow_neg_one] using (summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num))
  change Summable (fun m => (1 + kSq m ^ 2) * ‖divCurrent (currentState c) m‖ ^ 2) at hs
  have h (m : Mom 1) : c^4 / 4 ≤
      (1 + kSq m ^ 2) * ‖divCurrent (currentState c) m‖^2 + c^4 * (1 + kSq m)⁻¹ :=
    current_tail_scalar hc (kSq_nonneg m)
      ((currentState_div_re c m).symm.le.trans (Complex.re_le_norm _))
  have hcc : Summable (fun _ : Mom 1 => c^4/4) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) h (hs.add (htail.mul_left _))
  have := Finite.of_summable_const (by positivity : 0 < c^4/4) hcc
  exact not_finite (Mom 1)

/-- A single normalized one-particle state in the full initial domain violates
both regularity requirements of the prescribed data (Remark 2.8). -/
theorem exists_initial_density_current_not_regular :
    ∃ f : Wf 1 1, normL2SqN f = 1 ∧ MemHsN 2 f ∧ MemH12 f ∧
      ¬ MemHs 4 (density f) ∧ ¬ MemHs 2 (divCurrent f) := by
  let A := normL2SqN (currentState 1)
  have hA : 0 < A := by
    have h := (memL2N_of_memHsN (currentState_regular _ (state_regular 1).1)).le_tsum
      (0 : Fin 1 → Mom 1) (fun _ _ => sq_nonneg _)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (by
      intro hz
      have := congrArg Complex.im hz
      simp [currentState] at this))) h
  let c := (√A)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨currentState c, ?_, currentState_regular _ (state_regular c).1,
    (memH12_one_iff_memHsN_three _).mpr (currentState_regular _ (state_regular c).2),
    not_regular_of_lower hc (currentState_density_lower hc), currentState_obstruction hc⟩
  have he (p) : ‖currentState c p‖ ^ 2 = c ^ 2 * ‖currentState 1 p‖ ^ 2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,currentState]
    split_ifs <;> ring
  simp only [normL2SqN,he,tsum_mul_left]
  change (√A)⁻¹ ^ 2 * A = 1
  rw [inv_pow,Real.sq_sqrt hA.le,inv_mul_cancel₀ hA.ne']

end QM.ManyBody.Torus
