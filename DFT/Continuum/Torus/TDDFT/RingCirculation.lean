/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingMomentum
import DFT.Continuum.Torus.TDDFT.SpectralMultiplication

/-!
# Total momentum and the constant current mode

Periodic pair interactions cannot change the total momentum. A spatially varying scalar
potential contributes its derivative through the commutator with total momentum.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set
open scoped ComplexConjugate

variable {N : ℕ}

/-- Generator of simultaneous spatial translation, with eigenvalues in physical units. -/
noncomputable def momentum (ψ : Wf N 1) : Wf N 1 := rgMul (fun k => kComp k 0) ψ

/-- A state in H¹ belongs to the domain of the total momentum. -/
theorem momentum_bound {ψ : Wf N 1} (hψ : MemHsN 1 ψ) :
    MemL2N (momentum ψ) ∧ normL2SqN (momentum ψ) ≤ N * normHsSqN 1 ψ := by
  suffices hb : ∀ p, ‖momentum ψ p‖ ^ 2 ≤ (N : ℝ) * ((1 + kSqN p ^ 1) * ‖ψ p‖ ^ 2) by
    have hm := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb (hψ.mul_left (N : ℝ))
    exact ⟨hm, (hm.tsum_le_tsum hb (hψ.mul_left (N : ℝ))).trans_eq (tsum_mul_left ..)⟩
  intro p
  change ‖(↑(kComp (totalMom p) 0) : ℂ) * ψ p‖ ^ 2 ≤
    (N : ℝ) * ((1 + kSqN p ^ 1) * ‖ψ p‖ ^ 2)
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := (ke_kComp_sq_le (totalMom p) 0).trans (kSq_totalMom_le p)
  linarith [Nat.cast_nonneg (α := ℝ) N]

variable [NeZero N]

/-- The spatial average of the paramagnetic current equals twice the expectation of
total momentum. Exchange symmetry allows the sum over particle labels to be recovered
from the first-particle marginal for both bosons and fermions. -/
theorem paramagnetic_mean {ψ : Wf N 1} {fermionic : Bool}
    (hs : IsSymm fermionic ψ) (hψ : MemHsN 1 ψ) :
    paramagnetic ψ 0 = 2 * innerN ψ (momentum ψ) := by
  let F (j : Fin N) (p : Fin N → Mom 1) := (kComp (p j) 0 : ℂ) * (conj (ψ p) * ψ p)
  have hl := memL2N_of_memHsN hψ
  have h0 : Summable (F 0) := by
    have hd := ne_summable_inner hl (memL2N_derivCoeff hψ (0 : Fin 1))
    apply (hd.mul_left (-I)).congr
    intro p
    simp only [F, derivCoeff, kComp]
    push_cast
    ring_nf
    simp
  have swap (j : Fin N) : Summable (F j) ∧ ∑' p, F j p = ∑' p, F 0 p := by
    let σ := Equiv.swap (0 : Fin N) j
    let e := fbPermEquiv (D := 1) σ
    have hpt (p) : F j (e p) = F 0 p := by
      simp only [F, e, ne_fbPermEquiv_apply, Function.comp_apply, hs σ p, map_mul]
      rw [show σ j = 0 from Equiv.swap_apply_right ..]
      linear_combination (↑(kComp (p 0) 0) * (conj (ψ p) * ψ p)) * rg_conj_sign_mul fermionic σ
    refine ⟨e.summable_iff.mp (h0.congr fun p => (hpt p).symm), ?_⟩
    rw [← e.tsum_eq (F j)]
    exact tsum_congr hpt
  have total : innerN ψ (momentum ψ) = N * ∑' p, F 0 p := by
    have hpt (p) : conj (ψ p) * momentum ψ p = ∑ j, F j p := by
      simp [momentum, rgMul, kComp, totalMom, Finset.sum_apply, F, Finset.mul_sum,
        Finset.sum_mul, mul_assoc, mul_left_comm]
    rw [innerN, tsum_congr hpt, Summable.tsum_finsetSum (fun j _ => (swap j).1)]
    simp only [fun j => (swap j).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hplus (p : Fin N → Mom 1) : conj (ψ p) * derivCoeff ψ 0 p = I * F 0 p := by
    simp [derivCoeff, F, kComp]
    ring
  have hminus (p : Fin N → Mom 1) : conj (derivCoeff ψ 0 p) * ψ p = -I * F 0 p := by
    simp [derivCoeff, F, kComp, map_ofNat]
    ring
  simp only [paramagnetic, rhoBil, add_zero, Function.update_eq_self, hplus, hminus,
    tsum_mul_left, total]
  ring_nf
  simp

/-- The field-free Hamiltonian gives zero rate of total momentum on its H² domain.
Moving the pair multiplier in the inner product requires only one derivative on the test. -/
theorem momentum_internal_cancellation {w : Fn 1} (hw : VeeAssumption w) {ψ : Wf N 1}
    (hψ : MemHsN 2 ψ) : (innerN (momentum ψ) (hamAct w 0 ψ)).im = 0 := by
  have h1 := (ne_memHsN_one hψ).1
  have hp := (momentum_bound h1).1
  obtain ⟨_, _, hv⟩ := ne_veeAct_bound (N := N) hw
  have hk := (ne_kinAct_bound hψ).1
  have hi := (hv ψ h1).1
  have ek : innerN (momentum ψ) (kinAct ψ) = innerN (kinAct ψ) (momentum ψ) := by
    rw [momentum, rg_inner_rgMul, ← rg_kinAct_rgMul, ne_kin_sym]
  have ev : innerN (momentum ψ) (veeAct w ψ) = innerN (veeAct w ψ) (momentum ψ) := by
    rw [momentum, rg_inner_rgMul, ← rg_veeAct_rgMul]
    exact ne_veeAct_sym hw h1 hp
  have real_of_eq (a b : Wf N 1) (he : innerN a b = innerN b a) : (innerN a b).im = 0 := by
    rw [ne_inner_conj b a] at he
    have him := congrArg Complex.im he
    simpa only [conj_im, CharZero.eq_neg_self_iff] using him
  rw [ne_ham0_eq, ne_inner_add_right (ne_summable_inner hp hk) (ne_summable_inner hp hi),
    add_im, real_of_eq _ _ ek, real_of_eq _ _ ev, add_zero]

omit [NeZero N] in
/-- Leibniz rule for the commutator of total momentum with a one-body scalar potential,
including the sum over all particles. -/
theorem momentum_potAct {V : Fn 1} {ψ : Wf N 1} (hV : MemHs 1 V) (hψ : MemHsN 1 ψ) :
    momentum (potAct V ψ) = potAct V (momentum ψ) +
      potAct (fun k => (kComp k 0 : ℂ) * V k) ψ := by
  let dV : Fn 1 := fun k => (kComp k 0 : ℂ) * V k
  have hmem : MemL2 dV := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hV
    dsimp [dV]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [ke_kComp_sq_le k 0]) (sq_nonneg _)
  have hm := (momentum_bound hψ).1
  have hl : MemL2N ψ := memL2N_of_memHsN hψ
  funext p
  simp only [momentum, rgMul, potAct, Finset.mul_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let shift (q : Mom 1) := Function.update p j (p j - q)
  have hinj : Function.Injective shift := fun q r he => by simpa [shift] using congrFun he j
  change _ = (∑' q, V q * momentum ψ (shift q)) + ∑' q, dV q * ψ (shift q)
  rw [← tsum_mul_left, ← (fb_summable_slice hV.memL2 hm hinj).tsum_add
    (fb_summable_slice hmem hl hinj)]
  apply tsum_congr
  intro q
  have ht : totalMom (shift q) = totalMom p - q := by
    simp only [shift, totalMom, von_sum_update]
    abel
  have hc : (kComp (totalMom (shift q)) 0 : ℂ) = (kComp (totalMom p) 0 : ℂ) - kComp q 0 := by
    rw [ht]
    simp [kComp, mul_sub]
  change _ = V q * ((kComp (totalMom (shift q)) 0 : ℂ) * ψ (shift q)) +
    ((kComp q 0 : ℂ) * V q) * ψ (shift q)
  rw [hc]
  ring

/-- In the scalar gauge the rate of the circulating paramagnetic current is determined
entirely by the applied potential. This is the zero-mode balance in expectation form. -/
theorem scalar_current_balance_mean {w : Fn 1} (hw : VeeAssumption w)
    {W : ℝ → Fn 1} {ψ₀ : Wf N 1} {T : ℝ} {fermionic : Bool} (h0 : IsSymm fermionic ψ₀)
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t)) {ψ : ℝ → Wf N 1}
    (hψ : IsSolution w W ψ₀ T ψ) {t : ℝ} (ht : t ∈ Icc 0 T) (hWt : MemHs 2 (W t)) :
    HasDerivWithinAt (fun u => (paramagnetic (ψ u) 0).re)
      (4 * (innerN (momentum (ψ t)) (potAct (W t) (ψ t))).im) (Icc 0 T) t := by
  have bound (x : Wf N 1) (hx : MemHsN 2 x) : MemL2N (momentum x) ∧
      normL2SqN (momentum x) ≤ (N * 2 : ℝ) * normHsSqN 2 x := by
    have h1 := ne_memHsN_one hx
    obtain ⟨hm, hb⟩ := momentum_bound h1.1
    exact ⟨hm, hb.trans (by simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg (α := ℝ) N))⟩
  have mean u (hu : u ∈ Icc 0 T) : (paramagnetic (ψ u) 0).re =
      2 * (innerN (ψ u) (momentum (ψ u))).re := by
    rw [paramagnetic_mean (IsSolution.isSymm (by decide) hw hW h0 hψ u hu)
      (ne_memHsN_one (hψ.1.1 u hu)).1]
    simp [mul_re]
  obtain ⟨h2, _, dψ, hd, _, eqn⟩ := hψ
  have deriv := (ne_quad_deriv (fun a b _ _ => rgMul_sub _ a b) bound
    (fun a b _ _ => (rg_inner_rgMul _ a b).symm) h2 hd).2 t ht
  apply ((deriv.const_mul 2).congr mean (mean t ht)).congr_deriv
  have eqH : dψ t = (-I) • (hamAct w 0 (ψ t) + potAct (W t) (ψ t)) := by
    have e : hamAct w (W t) (ψ t) = hamAct w 0 (ψ t) + potAct (W t) (ψ t) := by
      rw [ne_ham0_eq]
      unfold hamAct
      abel
    rw [← e, ← eqn t ht, smul_smul]
    simp
  have hP := (bound _ (h2.1 t ht)).1
  have hH := ((ne_ham0_bound (N := N) hw).choose_spec.2 _ (h2.1 t ht)).1
  have hV := rg_potAct_memL2N (by decide) hWt (h2.1 t ht)
  rw [eqH, ne_inner_smul_left, ne_inner_conj (_ + _)]
  change 2 * (2 * (conj (-I) * conj (innerN (momentum (ψ t)) (_ + _))).re) = _
  rw [ne_inner_add_right
    (ne_summable_inner hP hH) (ne_summable_inner hP hV)]
  simp [mul_re, momentum_internal_cancellation hw (h2.1 t ht)]
  ring

/-- An absolutely summable scalar potential can be paired with any two square-integrable
states in the same exchange sector by integrating their bilinear density. -/
theorem pair_potential {V : Fn 1} (hV : Summable fun q => ‖V q‖) {a b : Wf N 1}
    {fermionic : Bool} (sa : IsSymm fermionic a) (sb : IsSymm fermionic b)
    (ha : MemL2N a) (hb : MemL2N b) :
    innerN a (potAct V b) = ∑' q, V q * rhoBil a b (-q) := by
  let s (q : Mom 1) : Fin N → Mom 1 := Pi.single (0 : Fin N) (-q)
  let F (p : Fin N → Mom 1) (q : Mom 1) := conj (a p) * (V q * b (p + s q))
  have hshift (p : Fin N → Mom 1) (q : Mom 1) :
      Function.update p 0 (p 0 - q) = p + s q := by
    simp [s, ← update_zero_add, sub_eq_add_neg]
  have hsum : Summable (Function.uncurry F) := by
    have hbound q : ∑' p, ‖a p‖ * ‖b (p + s q)‖ ≤
        Real.sqrt (normL2SqN a * normL2SqN b) := by
      have hh := (ForMathlib.summable_mul_and_tsum_mul_sq_le (fun p => norm_nonneg (a p))
        (fun p => norm_nonneg (b (p + s q))) ha (hb.shift (s q))).2
      rw [tsum_norm_sq_shift] at hh
      exact (le_abs_self _).trans (Real.abs_le_sqrt hh)
    have hn p q : ‖F p q‖ = ‖V q‖ * (‖a p‖ * ‖b (p + s q)‖) := by
      simp [F, mul_left_comm]
    have col q : Summable fun p => ‖F p q‖ :=
      ((summable_norm_mul_shift ha hb (s q)).mul_left ‖V q‖).congr fun p => (hn p q).symm
    have cs : Summable fun q => ∑' p, ‖F p q‖ :=
      Summable.of_nonneg_of_le (fun q => tsum_nonneg fun p => norm_nonneg _) (fun q => by
        simp_rw [hn, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hbound q) (norm_nonneg _)) (hV.mul_right _)
    have allCols : Summable (fun z : Mom 1 × (Fin N → Mom 1) => ‖F z.2 z.1‖) :=
      (summable_prod_of_nonneg fun z => norm_nonneg _).2 ⟨col, cs⟩
    exact Summable.of_norm ((Equiv.prodComm _ _).summable_iff.mpr allCols)
  have row p : conj (a p) * mulOne V b p = ∑' q, F p q := by
    simp only [mulOne, ← tsum_mul_left, F, hshift]
  have hrow : Summable fun p => conj (a p) * mulOne V b p :=
    hsum.prod.congr fun p => (row p).symm
  have reduced := rg_inner_potAct_symm sa sb (fun _ => 1) V (by simpa [rgMul] using hrow)
  rw [rgMul_one, rgMul_one] at reduced
  rw [reduced, innerN, tsum_congr row, ← hsum.tsum_comm, ← tsum_mul_left]
  apply tsum_congr
  intro q
  simp only [rhoBil, ← sub_eq_add_neg, hshift]
  have hc (p : Fin N → Mom 1) : F p q = V q * (conj (a p) * b (p + s q)) := by
    dsimp [F]
    ring
  simp_rw [hc, tsum_mul_left]
  ring

/-- In one spatial dimension an H¹ function has absolutely summable Fourier coefficients. -/
theorem summable_norm_H1 {V : Fn 1} (h : MemHs 1 V) : Summable fun q => ‖V q‖ := by
  have hw : Summable fun q : Mom 1 => (1 + kSq q)⁻¹ := by
    simpa only [Real.rpow_neg_one] using
      (summable_bracket_rpow_neg (D := 1) (σ := 1) (by norm_num))
  have hh : Summable fun q => (1 + kSq q) * ‖V q‖ ^ 2 := by simpa [MemHs] using h
  apply Summable.of_nonneg_of_le (fun q => norm_nonneg (V q)) _ (hh.add hw)
  intro q
  change ‖V q‖ ≤ (1 + kSq q) * ‖V q‖ ^ 2 + (1 + kSq q)⁻¹
  simpa only [mul_one, one_pow, one_div] using
    (mul_le_weighted (bracket_pos q) (norm_nonneg (V q)) (zero_le_one : (0:ℝ) ≤ 1))

/-- A real potential has Hermitian matrix elements between any two exchange-sector states. -/
theorem pair_potential_conj {V : Fn 1} (hV : MemHs 1 V) (hr : IsReal V) {a b : Wf N 1}
    {fermionic : Bool} (sa : IsSymm fermionic a) (sb : IsSymm fermionic b)
    (ha : MemL2N a) (hb : MemL2N b) :
    innerN a (potAct V b) = conj (innerN b (potAct V a)) := by
  have hv := summable_norm_H1 hV
  rw [pair_potential hv sa sb ha hb, pair_potential hv sb sa hb ha, Complex.conj_tsum]
  rw [← (Equiv.neg (Mom 1)).tsum_eq (fun q => V q * rhoBil a b (-q))]
  apply tsum_congr
  intro q
  simp only [Equiv.neg_apply, neg_neg, hr q, rhoBil_neg, map_mul, Complex.conj_conj]

/-- Net applied force in the total-momentum equation. -/
theorem momentum_applied_force {V : Fn 1} (hv : MemHs 2 V) (hr : IsReal V)
    {ψ : Wf N 1} {fermionic : Bool} (hs : IsSymm fermionic ψ) (hψ : MemHsN 2 ψ) :
    4 * (innerN (momentum ψ) (potAct V ψ)).im =
      -2 * (appliedForce (density ψ) V 0).re := by
  let dV : Fn 1 := fun q => (kComp q 0 : ℂ) * V q
  have hdV : MemHs 1 dV := by
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hv.mul_left 2)
    · exact mul_nonneg (by have := kSq_nonneg q; positivity) (sq_nonneg _)
    · simp only [dV, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_one]
      have hsq : kSq q = kComp q 0 ^ 2 := by simp [kSq, kComp, mul_pow]
      calc (1 + kSq q) * (kComp q 0 ^ 2 * ‖V q‖ ^ 2) =
          ((1 + kSq q) * kSq q) * ‖V q‖ ^ 2 := by rw [← hsq]; ring
        _ ≤ (2 * (1 + kSq q ^ 2)) * ‖V q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (kSq q - 1)]) (sq_nonneg _)
        _ = _ := by ring
  have hv1 := memHs_mono (show 1 ≤ 2 by decide) hv
  have h1 := (ne_memHsN_one hψ).1
  have hp := (momentum_bound h1).1
  have sp : IsSymm fermionic (momentum ψ) := rg_isSymm_rgMul (fun q => kComp q 0) hs
  have comm : momentum (potAct V ψ) = potAct V (momentum ψ) + potAct dV ψ :=
    momentum_potAct hv1 h1
  obtain ⟨_, _, hprod⟩ := spectral_potAct_h2 (N := N) (D := 1) (by decide)
  have msum := (momentum_bound (ne_memHsN_one (hprod V ψ hv hψ).1).1).1
  have md := ne_potAct_memL2N (by decide) hdV.memL2 hψ
  have mrest : MemL2N (potAct V (momentum ψ)) := by
    rw [comm] at msum
    simpa using msum.sub md
  have e := rg_inner_rgMul (fun q => kComp q 0) ψ (potAct V ψ)
  change innerN (momentum ψ) (potAct V ψ) = innerN ψ (momentum (potAct V ψ)) at e
  rw [comm, ne_inner_add_right (ne_summable_inner hψ.memL2N mrest)
    (ne_summable_inner hψ.memL2N md), pair_potential_conj hv1 hr hs sp hψ.memL2N hp,
    pair_potential (summable_norm_H1 hdV) hs hs hψ.memL2N hψ.memL2N] at e
  have f : (∑' q, dV q * rhoBil ψ ψ (-q)) = -I * appliedForce (density ψ) V 0 := by
    rw [appliedForce, ← tsum_mul_left]
    apply tsum_congr
    intro q
    simp only [zero_sub, density, derivativeSymbol, dV, kComp, ofReal_mul, ofReal_ofNat,
      ofReal_intCast]
    ring_nf
    simp
  have hi := congrArg Complex.im e
  rw [f] at hi
  simp [mul_im] at hi
  linarith

/-- The local paramagnetic current has real spatial values. -/
theorem paramagnetic_real (ψ : Wf N 1) : IsReal (paramagnetic ψ) := by
  intro k
  simp only [paramagnetic, rhoBil_neg, map_mul, map_neg, Complex.conj_I, map_sub]
  ring

/-- The applied force of a real potential and density has real spatial values. -/
theorem appliedForce_real {n V : Fn 1} (hn : IsReal n) (hv : IsReal V) :
    IsReal (appliedForce n V) := by
  intro k
  rw [appliedForce, ← (Equiv.neg (Mom 1)).tsum_eq, appliedForce, Complex.conj_tsum]
  apply tsum_congr
  intro q
  simp only [Equiv.neg_apply, show -k - -q = -(k - q) by abel, hn (k - q), hv q, map_mul]
  congr 2
  simp [derivativeSymbol, mul_assoc, map_ofNat]

private theorem ofReal_zero_mode {f : Fn 1} (hr : IsReal f) : ((f 0).re : ℂ) = f 0 := by
  have h : f 0 = conj (f 0) := by simpa using hr 0
  have hi := congrArg Complex.im h
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, conj_im] at hi ⊢
    linarith

/-- Local momentum balance for the physical scalar evolution on every mode of the ring,
including circulation. The pair force has zero spatial average. -/
theorem scalar_current_balance {w : Fn 1} (hw : VeeAssumption w)
    {W : ℝ → Fn 1} {ψ₀ : Wf N 1} {T : ℝ} {fermionic : Bool} (h0 : IsSymm fermionic ψ₀)
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t)) {ψ : ℝ → Wf N 1}
    (hψ : IsSolution w W ψ₀ T ψ) (k : Mom 1) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hv : MemHs 2 (W t)) :
    HasDerivWithinAt (fun u => paramagnetic (ψ u) k)
      (derivativeSymbol k ^ 3 * density (ψ t) k - internalForce w (ψ t) k -
        2 * appliedForce (density (ψ t)) (W t) k) (Icc 0 T) t := by
  by_cases hk : k = 0
  · subst k
    have h := scalar_current_balance_mean hw h0 hW hψ ht hv
    rw [momentum_applied_force hv (hW t ht).1
      (IsSolution.isSymm (by decide) hw hW h0 hψ t ht) (hψ.1.1 t ht)] at h
    have hr := appliedForce_real (isReal_density (ψ t)) (hW t ht).1
    simpa [derivativeSymbol, internalForce, ofReal_zero_mode hr,
      ofReal_zero_mode (paramagnetic_real _), Function.comp_def] using h.ofReal_comp
  · exact scalar_current_balance_nonzero hw h0 hW hψ k hk ht

end DFT.Continuum.Torus.TDDFT.RingCurrent
