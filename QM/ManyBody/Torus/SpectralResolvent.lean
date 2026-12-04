/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Operators
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A large real shift of the interacting Hamiltonian on the torus

The inverse of the shifted free kinetic energy is a Fourier multiplier. The interaction bound in
Assumption 2.1 makes its composition with the interaction small on the coefficient Hilbert space.
All statements and definitions are (statement pending approval).

## Main results

* `exists_shiftedHamiltonian_inverse`: a common shift gives an inverse into the operator domain
  for all square-summable right-hand sides, with a uniform bound in the full many-body H² norm.
* `shiftedHamiltonian_inverse_isSymm`: uniqueness preserves either particle exchange statistic.
-/

open ForMathlib

namespace QM.ManyBody.Torus

open ForMathlib QM.ManyBody.Torus

variable {N D : ℕ}

/-- Fourier multiplier for the free resolvent at the real spectral parameter `-a`, for `a > 0`. -/
noncomputable def freeResolvent (a : ℝ) (f : Wf N D) : Wf N D :=
  fun p => f p / ((a + kSqN p : ℝ) : ℂ)

/-- The kinetic-energy equation solved by the shifted Fourier multiplier. -/
theorem kinAct_freeResolvent {a : ℝ} (ha : 0 < a) (f : Wf N D) :
    kinAct (freeResolvent a f) + (a : ℂ) • freeResolvent a f = f := by
  funext p
  have h : (a + kSqN p : ℝ) ≠ 0 := by linarith [kSqN_nonneg p]
  have hc : ((a + kSqN p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  change (kSqN p : ℂ) * (f p / _) + (a : ℂ) * (f p / _) = f p
  rw [← add_mul, add_comm, ← Complex.ofReal_add]
  field_simp

private theorem resolvent_weight {a : ℝ} (ha : 0 < a) (s : ℕ) (f : Wf N D)
    (p : Fin N → Mom D) :
    (1 + kSqN p ^ s) * ‖freeResolvent a f p‖ ^ 2 =
      ((1 + kSqN p ^ s) / (a + kSqN p) ^ 2) * ‖f p‖ ^ 2 := by
  have h : 0 < a + kSqN p := by linarith [kSqN_nonneg p]
  rw [freeResolvent, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_pow]
  ring

/-- The free inverse maps L² into H² with a uniform bound for shifts of at least one. -/
theorem freeResolvent_memHsN_two {a : ℝ} (ha : 1 ≤ a) {f : Wf N D} (hf : MemL2N f) :
    MemHsN 2 (freeResolvent a f) ∧ normHsSqN 2 (freeResolvent a f) ≤ normL2SqN f := by
  have ha' : 0 < a := by linarith
  have hpt (p : Fin N → Mom D) :
      (1 + kSqN p ^ 2) * ‖freeResolvent a f p‖ ^ 2 ≤ ‖f p‖ ^ 2 := by
    have hx := kSqN_nonneg p
    have hh : (1 + kSqN p ^ 2) / (a + kSqN p) ^ 2 ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (a - 1), mul_nonneg ha'.le hx]
    rw [resolvent_weight ha']
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (one_mul _)
  have hs := Summable.of_nonneg_of_le (fun p => by positivity) hpt hf
  exact ⟨hs, hs.tsum_le_tsum hpt hf⟩

/-- Its squared L²-to-H¹ operator norm is bounded by the reciprocal shift. -/
theorem freeResolvent_normHsSqN_one_le {a : ℝ} (ha : 1 ≤ a) {f : Wf N D} (hf : MemL2N f) :
    normHsSqN 1 (freeResolvent a f) ≤ a⁻¹ * normL2SqN f := by
  have ha' : 0 < a := by linarith
  have hpt (p : Fin N → Mom D) :
      (1 + kSqN p ^ 1) * ‖freeResolvent a f p‖ ^ 2 ≤ a⁻¹ * ‖f p‖ ^ 2 := by
    have hx := kSqN_nonneg p
    rw [resolvent_weight ha', pow_one]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← one_div, div_le_div_iff₀ (by positivity) ha']
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) ha'.le, mul_nonneg ha'.le hx, sq_nonneg (kSqN p)]
  have hs := (ne_memHsN_one (freeResolvent_memHsN_two ha hf).1).1
  exact (hs.tsum_le_tsum hpt (hf.mul_left a⁻¹)).trans_eq (tsum_mul_left)

private theorem exists_bound_above [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    (M : ℝ) :
    ∃ a : ℝ, M ≤ a ∧ 1 ≤ a ∧ ∀ f : Wf N D, MemL2N f →
      MemL2N (veeAct Vee (freeResolvent a f)) ∧
        normL2SqN (veeAct Vee (freeResolvent a f)) ≤ (1 / 4 : ℝ) * normL2SqN f := by
  obtain ⟨C, hC, hb⟩ := ne_veeAct_bound (N := N) hV
  let a := max M (1 + 4 * C)
  have hl : 1 + 4 * C ≤ a := le_max_right _ _
  have ha : 1 ≤ a := by linarith
  have hp : 0 < a := by linarith
  refine ⟨a, le_max_left _ _, ha, fun f hf => ?_⟩
  obtain ⟨hm, he⟩ := hb _ (ne_memHsN_one (freeResolvent_memHsN_two ha hf).1).1
  refine ⟨hm, he.trans ?_⟩
  calc C * normHsSqN 1 (freeResolvent a f)
      ≤ C * (a⁻¹ * normL2SqN f) :=
        mul_le_mul_of_nonneg_left (freeResolvent_normHsSqN_one_le ha hf) hC
    _ = (C / a) * normL2SqN f := by ring
    _ ≤ (1 / 4 : ℝ) * normL2SqN f := by
      apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun _ => sq_nonneg _)
      apply (div_le_iff₀ hp).2
      linarith

/-- A single shift makes the composition of the interaction and free inverse a contraction. -/
theorem exists_veeAct_freeResolvent_bound [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ f : Wf N D, MemL2N f →
      MemL2N (veeAct Vee (freeResolvent a f)) ∧
        normL2SqN (veeAct Vee (freeResolvent a f)) ≤ (1 / 4 : ℝ) * normL2SqN f := by
  obtain ⟨a, _, ha, hb⟩ := exists_bound_above (N := N) hV 1
  exact ⟨a, ha, hb⟩

private noncomputable abbrev CoeffL2 (N D : ℕ) := lp (fun _ : Fin N → Mom D => ℂ) 2

private theorem coeff_memLp {f : Wf N D} : Memℓp f 2 ↔ MemL2N f := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [MemL2N]

private theorem coeff_norm_sq (f : CoeffL2 N D) : ‖f‖ ^ 2 = normL2SqN f := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f

private def bundleCoeff (f : Wf N D) (hf : MemL2N f) : CoeffL2 N D :=
  ⟨f, coeff_memLp.mpr hf⟩

private theorem inverse_at_shift [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    {a : ℝ} (ha : 1 ≤ a)
    (hb : ∀ f : Wf N D, MemL2N f →
      MemL2N (veeAct Vee (freeResolvent a f)) ∧
        normL2SqN (veeAct Vee (freeResolvent a f)) ≤ (1 / 4 : ℝ) * normL2SqN f)
    (f : Wf N D) (hf : MemL2N f) :
    ∃ u : Wf N D, MemHsN 2 u ∧ hamAct Vee 0 u + (a : ℂ) • u = f ∧
      normHsSqN 2 u ≤ 4 * normL2SqN f ∧
      ∀ v : Wf N D, MemHsN 2 v → hamAct Vee 0 v + (a : ℂ) • v = f → v = u := by
  let F := bundleCoeff f hf
  have hm (x : CoeffL2 N D) : MemL2N (x : Wf N D) := coeff_memLp.mp x.prop
  let B (x : CoeffL2 N D) := bundleCoeff _ (hb x (hm x)).1
  have hB (x : CoeffL2 N D) : ‖B x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    have h := (hb x (hm x)).2
    change normL2SqN (B x) ≤ 1 / 4 * normL2SqN x at h
    rw [← coeff_norm_sq, ← coeff_norm_sq] at h
    nlinarith [norm_nonneg (B x), norm_nonneg x]
  have hsub (x y : CoeffL2 N D) : B (x - y) = B x - B y := by
    apply lp.ext
    change veeAct Vee (freeResolvent a (⇑x - ⇑y)) =
      veeAct Vee (freeResolvent a x) - veeAct Vee (freeResolvent a y)
    have hs : freeResolvent a (⇑x - ⇑y) = freeResolvent a x - freeResolvent a y := by
      funext k
      exact sub_div _ _ _
    rw [hs, veeAct_sub hV.summable_sq ((freeResolvent_memHsN_two ha (hm x)).1.memL2N)
      ((freeResolvent_memHsN_two ha (hm y)).1.memL2N)]
  let G (x : CoeffL2 N D) := F - B x
  have hG : ContractingWith (1 / 2) G := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(F - B x) - (F - B y)‖ ≤ _ * _
    rw [show (F - B x) - (F - B y) = -(B x - B y) by abel, norm_neg, ← hsub]
    simpa using hB (x - y)
  let g := ContractingWith.fixedPoint G hG
  have hfix : F - B g = g := hG.fixedPoint_isFixedPt
  have hgn : ‖g‖ ≤ 2 * ‖F‖ := by
    have h := norm_sub_le F (B g)
    rw [hfix] at h
    linarith [hB g]
  have he : hamAct Vee 0 (freeResolvent a g) + (a : ℂ) • freeResolvent a g = f := by
    have hx : f - veeAct Vee (freeResolvent a g) = ⇑g :=
      congrArg (fun w : CoeffL2 N D => (w : Wf N D)) hfix
    rw [ne_ham0_eq, add_right_comm, kinAct_freeResolvent (by linarith)]
    exact eq_sub_iff_add_eq.mp hx.symm
  have hr := freeResolvent_memHsN_two ha (hm g)
  refine ⟨freeResolvent a g, hr.1, he, hr.2.trans ?_, ?_⟩
  · change normL2SqN g ≤ 4 * normL2SqN F
    rw [← coeff_norm_sq, ← coeff_norm_sq]
    nlinarith [sq_le_sq' (show -(2 * ‖F‖) ≤ ‖g‖ by linarith [norm_nonneg F, norm_nonneg g]) hgn]
  · intro v hv heq
    obtain ⟨_, _, hvb⟩ := ne_veeAct_bound (N := N) hV
    let z := bundleCoeff (f - veeAct Vee v) (hf.sub (hvb v (ne_memHsN_one hv).1).1)
    have hz : freeResolvent a z = v := by
      rw [ne_ham0_eq] at heq
      funext k
      have e := congrFun heq k
      change (kSqN k : ℂ) * v k + veeAct Vee v k + (a : ℂ) * v k = f k at e
      change (f k - veeAct Vee v k) / ((a + kSqN k : ℝ) : ℂ) = v k
      have hpos : 0 < a + kSqN k := by linarith [kSqN_nonneg k]
      apply (div_eq_iff (by exact_mod_cast hpos.ne')).2
      push_cast
      linear_combination -e
    have hzf : G z = z := by
      apply lp.ext
      change f - veeAct Vee (freeResolvent a z) = f - veeAct Vee v
      rw [hz]
    have hzg : z = g := hG.fixedPoint_unique hzf
    rw [← hzg, hz]

/-- The shift for the interacting inverse can be chosen above any prescribed lower bound. -/
theorem exists_shiftedHamiltonian_inverse_ge [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee)
    (M : ℝ) :
    ∃ a : ℝ, M ≤ a ∧ 1 ≤ a ∧ ∀ f : Wf N D, MemL2N f →
      ∃ u : Wf N D, MemHsN 2 u ∧ hamAct Vee 0 u + (a : ℂ) • u = f ∧
        normHsSqN 2 u ≤ 4 * normL2SqN f ∧
        ∀ v : Wf N D, MemHsN 2 v → hamAct Vee 0 v + (a : ℂ) • v = f → v = u := by
  obtain ⟨a, hM, ha, hb⟩ := exists_bound_above (N := N) hV M
  exact ⟨a, hM, ha, inverse_at_shift hV ha hb⟩

/-- The shifted interacting Hamiltonian has an inverse from L² into H² with a uniform bound. -/
theorem exists_shiftedHamiltonian_inverse [NeZero N] {Vee : Fn D} (hV : VeeAssumption Vee) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ f : Wf N D, MemL2N f →
      ∃ u : Wf N D, MemHsN 2 u ∧ hamAct Vee 0 u + (a : ℂ) • u = f ∧
        normHsSqN 2 u ≤ 4 * normL2SqN f ∧
        ∀ v : Wf N D, MemHsN 2 v → hamAct Vee 0 v + (a : ℂ) • v = f → v = u := by
  obtain ⟨a, ha, hb⟩ := exists_veeAct_freeResolvent_bound (N := N) hV
  exact ⟨a, ha, inverse_at_shift hV ha hb⟩

/-- For an even pair interaction the unique inverse image inherits the exchange statistic. -/
theorem shiftedHamiltonian_inverse_isSymm {Vee : Fn D} (hV : VeeAssumption Vee)
    {a : ℝ} {f u : Wf N D} {fermionic : Bool} (hf : IsSymm fermionic f) (hu : MemHsN 2 u)
    (he : hamAct Vee 0 u + (a : ℂ) • u = f)
    (huniq : ∀ v : Wf N D, MemHsN 2 v → hamAct Vee 0 v + (a : ℂ) • v = f → v = u) :
    IsSymm fermionic u := by
  intro σ p
  let c : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1
  have hc : c = 1 ∨ c = -1 := by
    dsimp [c]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · simp
  have hc2 : c * c = 1 := by rcases hc with h | h <;> simp [h]
  have hnorm : ‖c‖ = 1 := by rcases hc with h | h <;> simp [h]
  have hp := (memHsN_permWf σ 2 u).2 hu
  have hmem : MemHsN 2 (c • permWf σ u) := by
    simpa only [MemHsN, fb_norm_smul hnorm] using hp
  have hv := huniq _ hmem (by
    rw [hamAct_smul, hamAct_permWf σ hV.even, smul_comm (a : ℂ) c, ← smul_add]
    change c • permWf σ (hamAct Vee 0 u + (a : ℂ) • u) = f
    rw [he]
    funext k
    change c * f (k ∘ σ) = f k
    rw [show f (k ∘ σ) = c * f k from hf σ k, ← mul_assoc, hc2, one_mul])
  have hvp : c * u (p ∘ σ) = u p := congrFun hv p
  change u (p ∘ σ) = c * u p
  rw [← hvp, ← mul_assoc, hc2, one_mul]

end QM.ManyBody.Torus
