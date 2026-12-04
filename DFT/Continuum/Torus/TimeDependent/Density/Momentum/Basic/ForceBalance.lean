/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.ForceBalance
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.NonlinearPotential

/-!
# The force balance `∂ₜ(-∇·j_Ψ) = -Δ²ρ_Ψ - 2K_{ρ_Ψ}W + Q_Ψ`

For a solution `Ψ ∈ C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` of `i∂ₜΨ = H_W Ψ` with `W(t)` real in `L²`, from
an (anti)symmetric initial state, the coefficient `-∇·j_Ψ(t)(k)` is differentiable in `t` with
derivative `-Δ²ρ_Ψ(k) - 2K_{ρ_Ψ}W(k) + Q_Ψ(k)` ([LLO26a, Prop. 5.1], as used in Lemma 3.10 and
Sec. 3.7 of arXiv:2611.22942). Needs `D ≤ 3` and `V_ee` as in Assumption 2.1.

Uniqueness, exchange symmetry, the product rule and the commutator term by term are in
`QM/ManyBody/Torus/ForceBalance.lean`, which explains the proof; here the terms are collected into
`K_ρ` (`NonlinearPotential.lean`) and `Q_Ψ`.

## Main results

* `fb_W_eq`: the external-potential term is `-2 K_{ρ_Ψ} W`.
* `hasSum_commG_ham`: the commutator with `H_W`.
* `force_balance_eq`: the force balance.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-! ## The force balance, collected -/

section ForceBalance

variable [NeZero N]

/-- **The external-potential term**: `N ∑_{p⃗,q} -2 (k·q) Ŵ(q) conj Ψ̂ Ψ̂(p⃗ + (k - q)e₁)
= -2 K_{ρ_Ψ} W(k)`. -/
theorem fb_W_eq {Ψ : Wf N D} (m : Mom D) (W : Fn D)
    (hS : Summable (fbMulTerm m W Ψ (fun q => Pi.single 0 q))) :
    (N : ℂ) * ∑' x, fbMulTerm m W Ψ (fun q => Pi.single 0 q) x
      = -2 * kAct (density Ψ) W m := by
  have hS' : Summable (fbMulTerm m W Ψ (fun q => Pi.single 0 q) ∘ Equiv.prodComm _ _) :=
    (Equiv.prodComm _ _).summable_iff.mpr hS
  rw [show ∑' x, fbMulTerm m W Ψ (fun q => Pi.single 0 q) x
      = ∑' y, (fbMulTerm m W Ψ (fun q => Pi.single 0 q) ∘ Equiv.prodComm _ _) y from
      ((Equiv.prodComm _ _).tsum_eq _).symm, hS'.tsum_prod]
  have hinner : ∀ q : Mom D, ∑' p, (fbMulTerm m W Ψ (fun q => Pi.single 0 q)
      ∘ Equiv.prodComm _ _) (q, p)
      = ((-2 * kDot m q : ℝ) : ℂ) * W q
        * ∑' p, conj (Ψ p) * Ψ (Function.update p 0 (p 0 + (m - q))) := by
    intro q
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    have harg : p + Pi.single 0 m - Pi.single 0 q = Function.update p 0 (p 0 + (m - q)) := by
      rw [update_zero_add, Pi.single_sub, add_sub_assoc]
    simp only [fbMulTerm, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Pi.single_eq_same, harg]
    ring
  simp only [hinner, kAct, density, rhoBil]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  push_cast
  ring

/-- Contribution of the tagged particle and particle `k` to one current mode. -/
noncomputable def taggedPair (m : Mom D) (Vee : Fn D) (Ψ : Wf N D) (k : Fin N) : ℂ :=
  ∑' x, fbMulTerm m Vee Ψ (fun q => Pi.single 0 q - Pi.single k q) x

/-- Commutator for one tagged particle, before exchange symmetry reduces the pair sum. -/
theorem tagged_commutator (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {Ψ : Wf N D} (hΨ : MemHsN 2 Ψ) {W : Fn D} (hW : IsReal W) (hW2 : MemHs 0 W) (m : Mom D) :
    ∃ v, HasSum (commG m Ψ (hamAct Vee W Ψ)) v ∧
      (N : ℂ) * v = -bilap (density Ψ) m - 2 * kAct (density Ψ) W m + qPsi Vee Ψ m +
        N * ((∑ k : Fin N, if 0 < k then taggedPair m Vee Ψ k else 0) -
          ((N : ℂ) - 1) * taggedPair m Vee Ψ 1) := by
  -- the three kinds of terms
  have hK := hasSum_commG_kin m hΨ
  have hWj : ∀ j : Fin N, Summable (fbMulTerm m W Ψ (fun q => Pi.single j q)) ∧
      HasSum (commG m Ψ (fun p => ∑' q, W q * Ψ (p - Pi.single j q)))
        (∑' x, fbMulTerm m W Ψ (fun q => Pi.single j q) x) := by
    intro j
    have hLneg : ∀ q : Mom D, Pi.single (M := fun _ : Fin N => Mom D) j (-q)
        = -Pi.single j q := fun q => by rw [Pi.single_neg]
    exact hasSum_commG_mul hD m hW hW2.summable_sq hΨ j (fun q => Pi.single j q) hLneg
      (fun q => by simp)
  have hVr : ∀ q, Vee (-q) = conj (Vee q) := fun q => by rw [hVee.even, hVee.real]
  have hVjk : ∀ j k : Fin N, j < k →
      Summable (fbMulTerm m Vee Ψ (fun q => Pi.single j q - Pi.single k q)) ∧
      HasSum (commG m Ψ (fun p => ∑' q, Vee q * Ψ (p - (Pi.single j q - Pi.single k q))))
        (∑' x, fbMulTerm m Vee Ψ (fun q => Pi.single j q - Pi.single k q) x) := by
    intro j k hjk
    have hLneg : ∀ q : Mom D, (Pi.single j (-q) - Pi.single k (-q) : Fin N → Mom D)
        = -(Pi.single j q - Pi.single k q) := fun q => by
      rw [Pi.single_neg, Pi.single_neg]; abel
    exact hasSum_commG_mul hD m hVr hVee.summable_sq hΨ j _ hLneg
      (fun q => by simp [Pi.single_eq_of_ne (ne_of_lt hjk)])
  set Vval : Fin N → Fin N → ℂ := fun j k =>
    ∑' x, fbMulTerm m Vee Ψ (fun q => Pi.single j q - Pi.single k q) x with hVval
  have hVsum : HasSum (fun p => ∑ j, ∑ k,
      if j < k then commG m Ψ (fun p => ∑' q, Vee q * Ψ (p - (Pi.single j q - Pi.single k q))) p
      else 0) (∑ j, ∑ k, if j < k then Vval j k else 0) := by
    refine hasSum_sum fun j _ => hasSum_sum fun k _ => ?_
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]; exact (hVjk j k hjk).2
    · simp only [hjk, ↓reduceIte]; exact hasSum_zero
  have htot := (hK.add (hasSum_sum (s := Finset.univ) fun j _ => (hWj j).2)).add hVsum
  refine ⟨_, htot.congr_fun fun p => ?_, ?_⟩
  · rw [hamAct, potAct_eq_sum, veeAct_eq_sum, commG_add, commG_add, commG_sum, commG_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [commG_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rfl
    · exact commG_zero m Ψ p
  -- the value
  have hW0 : ∑ j : Fin N, ∑' x, fbMulTerm m W Ψ (fun q => Pi.single j q) x
      = ∑' x, fbMulTerm m W Ψ (fun q => Pi.single 0 q) x := by
    refine Finset.sum_eq_single 0 (fun j _ hj => ?_) (by simp)
    have : ∀ x, fbMulTerm m W Ψ (fun q => Pi.single j q) x = 0 :=
      fbMulTerm_eq_zero fun q => by simp [Pi.single_eq_of_ne (Ne.symm hj)]
    simp [this]
  have hV0 : ∑ j : Fin N, ∑ k : Fin N, (if j < k then Vval j k else 0)
      = ∑ k : Fin N, (if 0 < k then Vval 0 k else 0) := by
    refine Finset.sum_eq_single 0 (fun j _ hj => Finset.sum_eq_zero fun k _ => ?_) (by simp)
    split_ifs with hjk
    · have hk : k ≠ 0 := fun h => by
        subst h; exact absurd hjk (Fin.not_lt_zero j)
      have : ∀ x, fbMulTerm m Vee Ψ (fun q => Pi.single j q - Pi.single k q) x = 0 :=
        fbMulTerm_eq_zero fun q => by
          simp [Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_of_ne (Ne.symm hk)]
      simp [hVval, this]
    · rfl
  have hX : (density Ψ) m = (N : ℂ) * ∑' p, conj (Ψ p) * Ψ (p + Pi.single 0 m) := by
    simp only [density, rhoBil, update_zero_add]
  have hQ : qPsi Vee Ψ m = -4 * (N : ℂ) * ∑' p, ((kDot m (p 0) * kDot m (p 0 + m) : ℝ) : ℂ)
        * (conj (Ψ p) * Ψ (p + Pi.single 0 m))
      - 2 * (N : ℂ) * ((N : ℂ) - 1) * ∑' pv, ∑' q, Vee q * (kDot m q : ℂ)
        * (conj (Ψ pv) * Ψ (Function.update (Function.update pv 0 (pv 0 + m - q)) 1
          (pv 1 + q))) := by
    simp only [qPsi, update_zero_add]
  have hWeq := fb_W_eq m W (hWj 0).1
  simp only [bilap]
  rw [hW0, hV0, hQ, hX]
  change _ = _ + (N : ℂ) * ((∑ k : Fin N, if 0 < k then Vval 0 k else 0) -
    ((N : ℂ) - 1) * Vval 0 1)
  by_cases h01 : (1 : Fin N) = 0
  · -- `N = 1`: no interaction
    have hall : ∀ k : Fin N, k = 0 := fun k => by rw [← mul_one k, h01, mul_zero]
    have hN : (N : ℂ) - 1 = 0 := by
      have hc : Fintype.card (Fin N) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
      have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      rw [Fintype.card_fin] at hc
      have : N = 1 := by omega
      simp [this]
    have hzero : ∑ k : Fin N, (if 0 < k then Vval 0 k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hall k]; simp
    rw [hzero, hN]
    linear_combination hWeq
  · have hVeq := fb_Vee_eq m Vee h01 (hVjk 0 1 (Fin.pos_iff_ne_zero.mpr h01)).1
    simp only [hVval]
    linear_combination hWeq + hVeq

/-- **The commutator of `J` with `H_W`**, evaluated: `N ∑ g (conj Ψ̂ (H_WΨ)^∘S - conj (H_WΨ)^ Ψ̂∘S)
= -Δ²ρ_Ψ - 2K_{ρ_Ψ}W + Q_Ψ` at `k`, for (anti)symmetric `Ψ ∈ H²` and real `W ∈ L²`. -/
theorem hasSum_commG_ham (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {fermionic : Bool} {Ψ : Wf N D} (hsym : IsSymm fermionic Ψ) (hΨ : MemHsN 2 Ψ) {W : Fn D}
    (hW : IsReal W) (hW2 : MemHs 0 W) (m : Mom D) :
    ∃ v, HasSum (commG m Ψ (hamAct Vee W Ψ)) v ∧
      (N : ℂ) * v = -bilap (density Ψ) m - 2 * kAct (density Ψ) W m + qPsi Vee Ψ m := by
  obtain ⟨v, hv, hval⟩ := tagged_commutator hD hVee hΨ hW hW2 m
  refine ⟨v, hv, ?_⟩
  set Vval : Fin N → Fin N → ℂ := fun j k =>
    ∑' x, fbMulTerm m Vee Ψ (fun q => Pi.single j q - Pi.single k q) x with hVval
  have hsum : (∑ k : Fin N, if 0 < k then Vval 0 k else 0) = ((N : ℂ) - 1) * Vval 0 1 := by
    by_cases h01 : (1 : Fin N) = 0
    · have hall : ∀ k : Fin N, k = 0 := fun k => by rw [← mul_one k, h01, mul_zero]
      have hc := Fintype.card_le_one_iff.mpr (fun a b : Fin N => (hall a).trans (hall b).symm)
      rw [Fintype.card_fin] at hc
      have hpos := Nat.pos_of_ne_zero (NeZero.ne N)
      have hn : N = 1 := by omega
      rw [Finset.sum_eq_zero (fun k _ => by rw [hall k]; simp)]
      simp [hn]
    · have hswap : ∀ k : Fin N, (if 0 < k then Vval 0 k else 0)
          = if 0 < k then Vval 0 1 else 0 := by
        intro k
        split_ifs with hk
        · have hk0 : k ≠ 0 := Fin.pos_iff_ne_zero.mp hk
          have hred : ∀ l : Fin N, l ≠ 0 → Vval 0 l = ∑' x : (Fin N → Mom D) × Mom D,
              (((-2 * kDot m x.2 : ℝ) : ℂ) * Vee x.2) * (conj (Ψ x.1)
                * Ψ (x.1 + Pi.single 0 m - (Pi.single 0 x.2 - Pi.single l x.2))) := by
            intro l hl
            simp only [hVval]
            refine tsum_congr fun x => ?_
            simp only [fbMulTerm, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hl),
              sub_zero]
            ring
          rw [hred k hk0, hred 1 h01]
          exact fb_tsum_swap hsym m hk0 h01 (fun q => ((-2 * kDot m q : ℝ) : ℂ) * Vee q)
        · rfl
      rw [Finset.sum_congr rfl fun k _ => hswap k, fb_sum_pos_const]
  change (∑ k : Fin N, if 0 < k then taggedPair m Vee Ψ k else 0) = _ at hsum
  change _ = ((N : ℂ) - 1) * taggedPair m Vee Ψ 1 at hsum
  simpa only [hsum, sub_self, mul_zero, add_zero] using hval

end ForceBalance

/-- **The force balance** ([LLO26a, Prop. 5.1]), coefficientwise: for a solution of
`i∂ₜΨ = H_W Ψ` in `C⁰([0,T]; H²) ∩ C¹([0,T]; L²)` from an (anti)symmetric initial state, with
`W(t)` real in `L²` (`D ≤ 3`, `V_ee` as in Assumption 2.1),
`∂ₜ(-∇·j_Ψ)(m) = -Δ²ρ_Ψ(m) - 2 K_{ρ_Ψ}W(m) + Q_Ψ(m)` on `[0,T]` (one-sided at the endpoints). -/
theorem force_balance_eq [NeZero N] (hD : D ≤ 3) {Vee : Fn D} (hVee : VeeAssumption Vee)
    {W : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} {fermionic : Bool} (h0 : IsSymm fermionic Ψ₀)
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t)) {Ψ : ℝ → Wf N D}
    (hsol : IsSolution Vee W Ψ₀ T Ψ) (m : Mom D) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u => -divCurrent (Ψ u) m)
        (-bilap (density (Ψ t)) m - 2 * kAct (density (Ψ t)) (W t) m + qPsi Vee (Ψ t) m)
        (Icc 0 T) t := by
  intro t ht
  have hsymt := IsSolution.isSymm hD hVee hW h0 hsol t ht
  obtain ⟨⟨hH2, hc⟩, -, Ψ', ⟨hΨ'L2, hderiv⟩, -, heq⟩ := hsol
  have hd := (hasDerivWithinAt_pairG m hH2 ht (hΨ'L2 t ht) (hc t ht) (hderiv t ht)).const_mul
    (I * N)
  have hd' := hd.congr (fun u hu => neg_divCurrent_eq_pairG m (hH2 u hu))
    (neg_divCurrent_eq_pairG m (hH2 t ht))
  convert hd' using 1
  obtain ⟨v, hv, hNv⟩ := hasSum_commG_ham hD hVee hsymt (hH2 t ht) (hW t ht).1 (hW t ht).2 m
  have hΨ'p : ∀ p, Ψ' t p = -I * hamAct Vee (W t) (Ψ t) p := fun p => by
    rw [← heq t ht]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc]; simp
  have H₁ := ((summable_pairG_left m (hΨ'L2 t ht) (hH2 t ht)).hasSum.add
    (summable_pairG_right m (hH2 t ht) (hΨ'L2 t ht)).hasSum).mul_left I
  have hval : I * (pairG m (Ψ' t) (Ψ t) + pairG m (Ψ t) (Ψ' t)) = v := by
    refine H₁.unique (hv.congr_fun fun p => ?_)
    simp only [commG, hΨ'p, map_mul, map_neg, Complex.conj_I]
    linear_combination ((fbG m p : ℂ) * conj (hamAct Vee (W t) (Ψ t) p) * Ψ t (p + Pi.single 0 m)
      - (fbG m p : ℂ) * conj (Ψ t p) * hamAct Vee (W t) (Ψ t) (p + Pi.single 0 m)) * I_sq
  rw [← hNv, ← hval]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
