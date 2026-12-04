/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.ForceBalance
import DFT.Continuum.Torus.TimeDependent.Density.Spin.DirectInverse

/-!
# Force balance for a finite spinor

## Main results

* `SpinSolution.force_balance` differentiates the spin-summed current. Simultaneous
  exchange of positions and spins cancels the excess tagged-pair terms.
  Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

private theorem sum_taggedPair {f : (Fin N → σ) → Wf N D} {fermionic : Bool}
    (hsym : SpinExchange fermionic f) (m : Mom D) (Vee : Fn D)
    {k : Fin N} (hk : k ≠ 0) (h1 : (1 : Fin N) ≠ 0) :
    ∑ ξ, taggedPair m Vee (f ξ) k = ∑ ξ, taggedPair m Vee (f ξ) 1 := by
  classical
  set π : Equiv.Perm (Fin N) := Equiv.swap 1 k with hπ
  set ε : ℂ := if fermionic then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1 with hεdef
  have hε : conj ε * ε = 1 := by
    rw [hεdef]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    · simp
  have hsingle : ∀ (a : Fin N) (y : Mom D),
      (Pi.single a y : Fin N → Mom D) ∘ π = Pi.single (π.symm a) y := by
    intro a y
    funext i
    simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]
  have hπ0 : π.symm 0 = 0 := by
    rw [hπ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm hk)]
  have hπ1 : π.symm 1 = k := by rw [hπ, Equiv.symm_swap, Equiv.swap_apply_left]
  let e : ((Fin N → Mom D) × Mom D) ≃ ((Fin N → Mom D) × Mom D) :=
    Equiv.prodCongr (fbPermEquiv π) (Equiv.refl _)
  let d : (Fin N → σ) ≃ (Fin N → σ) :=
    ⟨fun ξ => ξ ∘ π, fun ξ => ξ ∘ π.symm, fun ξ => by ext; simp, fun ξ => by ext; simp⟩
  rw [← d.sum_comp (fun ξ => taggedPair m Vee (f ξ) k)]
  apply Finset.sum_congr rfl
  intro ξ _
  unfold taggedPair
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  obtain ⟨p, q⟩ := x
  have harg : (p ∘ π) + Pi.single 0 m - (Pi.single 0 q - Pi.single k q)
      = (p + Pi.single 0 m - (Pi.single 0 q - Pi.single 1 q)) ∘ π := by
    funext i
    have h0 := congrFun (hsingle 0 m) i
    have h0q := congrFun (hsingle 0 q) i
    have h1q := congrFun (hsingle 1 q) i
    rw [hπ0] at h0 h0q
    rw [hπ1] at h1q
    simp only [Function.comp_apply] at h0 h0q h1q
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, h0, h0q, h1q]
  simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, fbPermEquiv, Equiv.coe_fn_mk]
  change fbMulTerm m Vee (f (ξ ∘ π)) _ (p ∘ π, q) = fbMulTerm m Vee (f ξ) _ (p, q)
  simp only [fbMulTerm, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk),
    Pi.single_eq_of_ne (Ne.symm h1), sub_zero, harg, hsym π, map_mul]
  linear_combination (((-2 * kDot m q : ℝ) : ℂ) * Vee q * (conj (f ξ p) *
    f ξ (p + Pi.single 0 m - (Pi.single 0 q - Pi.single 1 q)))) * hε

private theorem pair_excess_sum {f : (Fin N → σ) → Wf N D} {fermionic : Bool}
    (hsym : SpinExchange fermionic f) (m : Mom D) (v : Fn D) :
    ∑ ξ, (∑ k : Fin N, if 0 < k then taggedPair m v (f ξ) k else 0) =
      ∑ ξ, ((N : ℂ) - 1) * taggedPair m v (f ξ) 1 := by
  rw [Finset.sum_comm, ← Finset.mul_sum]
  convert fb_sum_pos_const (N := N) (∑ ξ, taggedPair m v (f ξ) 1) using 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · have hk0 := Fin.pos_iff_ne_zero.mp hk
    have h1 : (1 : Fin N) ≠ 0 := fun h => hk0 (by rw [← mul_one k, h, mul_zero])
    simpa only [hk, ite_true] using sum_taggedPair hsym m v hk0 h1
  · simp

private theorem tagged_deriv (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {W : ℝ → Fn D} {f : Wf N D} {x : ℝ → Wf N D} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hw : IsReal (W t) ∧ MemHs 0 (W t)) (hsol : IsSolution v W f T x) (m : Mom D) :
    HasDerivWithinAt (fun u => -divCurrent (x u) m)
      (-bilap (density (x t)) m - 2 * kAct (density (x t)) (W t) m + qPsi v (x t) m +
        N * ((∑ k : Fin N, if 0 < k then taggedPair m v (x t) k else 0) -
          ((N : ℂ) - 1) * taggedPair m v (x t) 1)) (Icc 0 T) t := by
  obtain ⟨⟨hH2, hc⟩, -, Ψ', ⟨hΨ'L2, hderiv⟩, -, heq⟩ := hsol
  have hd := (hasDerivWithinAt_pairG m hH2 ht (hΨ'L2 t ht) (hc t ht) (hderiv t ht)).const_mul
    (I * N)
  have hd' := hd.congr (fun u hu => neg_divCurrent_eq_pairG m (hH2 u hu))
    (neg_divCurrent_eq_pairG m (hH2 t ht))
  convert hd' using 1
  obtain ⟨r, hr, hNr⟩ := tagged_commutator hD hv (hH2 t ht) hw.1 hw.2 m
  have hΨ'p : ∀ p, Ψ' t p = -I * hamAct v (W t) (x t) p := fun p => by
    rw [← heq t ht]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc]; simp
  have H₁ := ((summable_pairG_left m (hΨ'L2 t ht) (hH2 t ht)).hasSum.add
    (summable_pairG_right m (hH2 t ht) (hΨ'L2 t ht)).hasSum).mul_left I
  have hval : I * (pairG m (Ψ' t) (x t) + pairG m (x t) (Ψ' t)) = r := by
    refine H₁.unique (hr.congr_fun fun p => ?_)
    simp only [commG, hΨ'p, map_mul, map_neg, Complex.conj_I]
    linear_combination ((fbG m p : ℂ) * conj (hamAct v (W t) (x t) p) * x t (p + Pi.single 0 m)
      - (fbG m p : ℂ) * conj (x t p) * hamAct v (W t) (x t) (p + Pi.single 0 m)) * I_sq
  rw [← hNr, ← hval]
  ring

omit [Fintype σ] [NeZero N] in
/-- Joint fermionic or bosonic exchange is preserved even for an entangled spinor. -/
theorem SpinSolution.exchange_real_L2 {v : Fn D} {f : (Fin N → σ) → Wf N D} {x : ℝ → (Fin N → σ) → Wf N D}
    {V : ℝ → Fn D} {T : ℝ} {fermi : Bool} (h : SpinSolution v V f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hV : ∀ t ∈ Icc 0 T, IsReal (V t) ∧ MemHs 0 (V t)) (hf : SpinExchange fermi f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : SpinExchange fermi (x t) := by
  intro π ξ p
  let e : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  have h₁ := (h (ξ ∘ π)).perm hv.even π
  have hi : permWf π (f (ξ ∘ π)) = e • f ξ := funext (hf π ξ)
  rw [hi] at h₁
  exact congrFun (IsSolution.unique hD hv hV h₁ ((h ξ).smul_const e) t ht) p

/-- For a jointly symmetric or antisymmetric spinor, each mode of the spin-summed
negative current divergence satisfies the force balance with the actual spin-summed density.
The endpoint derivatives are one-sided. -/
theorem SpinSolution.force_balance_L2 {v : Fn D} {f : (Fin N → σ) → Wf N D}
    {x : ℝ → (Fin N → σ) → Wf N D} {W : ℝ → Fn D} {T : ℝ} (h : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t))
    {fermi : Bool} (hs : SpinExchange fermi f)
    (m : Mom D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∑ ξ, -divCurrent (x u ξ) m)
      (-bilap (spinSummedDensity (x t)) m - 2 * kAct (spinSummedDensity (x t)) (W t) m +
        ∑ ξ, qPsi v (x t ξ) m) (Icc 0 T) t := by
  classical
  have hw := (hW t ht).2
  have hx ξ := (h ξ).1.1 t ht
  have hD' : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨_, _, hm⟩ := rhoBil_bound (N := N) (s := 1) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by linarith : (1 : ℝ) + D / 2 < 2 + 2)
  have hsρ ξ : MemHs 1 (density (x t ξ)) :=
    (hm _ _ (ne_totWeight_two_summable (hx ξ)).1 (ne_totWeight_two_summable (hx ξ)).1).1
  have hek : kAct (spinSummedDensity (x t)) (W t) m = ∑ ξ, kAct (density (x t ξ)) (W t) m := by
    simp only [spinSummedDensity, kAct, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact (Summable.tsum_finsetSum (fun ξ _ => summable_kAct (hsρ ξ) hw m))
  have hd := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun ξ _ =>
    tagged_deriv hD hv ht (hW t ht) (h ξ) m)
  rw [hek]
  convert hd using 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
    pair_excess_sum (h.exchange_real_L2 hD hv hW hs ht), sub_self, mul_zero, add_zero,
    bilap, spinSummedDensity, Finset.sum_apply]

/-- For a jointly symmetric or antisymmetric spinor, each mode of the spin-summed
negative current divergence satisfies the force balance with the actual spin-summed density.
The endpoint derivatives are one-sided. -/
theorem SpinSolution.force_balance {v : Fn D} {f : (Fin N → σ) → Wf N D}
    {x : ℝ → (Fin N → σ) → Wf N D} {W : ℝ → Fn D} {T : ℝ} (h : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hW : ContHs 2 W T)
    (hr : ∀ t ∈ Icc 0 T, IsReal (W t)) {fermi : Bool} (hs : SpinExchange fermi f)
    (m : Mom D) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∑ ξ, -divCurrent (x u ξ) m)
      (-bilap (spinSummedDensity (x t)) m - 2 * kAct (spinSummedDensity (x t)) (W t) m +
        ∑ ξ, qPsi v (x t ξ) m) (Icc 0 T) t := by
  exact h.force_balance_L2 hD hv (fun u hu => ⟨hr u hu, memHs_mono (by decide) (hW.1 u hu)⟩) hs m ht

/-- Every spinful competitor reproducing an admissible density has the prescribed
current divergence and satisfies the shared elliptic potential equation at each time. -/
theorem SpinSolution.reproducing_field {v : Fn D} {f : (Fin N → σ) → Wf N D}
    {x : ℝ → (Fin N → σ) → Wf N D} {W ρ ρ' ρ'' : ℝ → Fn D} {T : ℝ}
    (htime : 0 < T) (h : SpinSolution v W f T x) (hD : D ≤ 3) (hv : VeeAssumption v)
    (hW : AdmissiblePot W T) {fermi : Bool} (hs : SpinExchange fermi f)
    (hd : InD ρ ρ' ρ'' T) (he : ∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t) :
    ∀ t ∈ Icc 0 T, ∀ m,
      (∑ ξ, -divCurrent (x t ξ) m) = ρ' t m ∧
      2 * kAct (ρ t) (W t) m = -ρ'' t m - bilap (ρ t) m + ∑ ξ, qPsi v (x t ξ) m := by
  obtain ⟨hc, hd, hc', hd', _⟩ := hd
  have hw : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t) :=
    fun t ht => ⟨(hW.2 t ht).1, memHs_mono (by decide) (hW.1.1 t ht)⟩
  have hj m t (ht : t ∈ Icc 0 T) : (∑ ξ, -divCurrent (x t ξ) m) = ρ' t m := by
    have hρ := hasDerivWithinAt_coeff hd (fun u hu => memHs_mono (by decide) (hc.1 u hu)) m t ht
    exact ((uniqueDiffOn_Icc htime) t ht).eq_deriv _ (h.continuity hD hv hw m ht)
      (hρ.congr (fun s hs => congrFun (he s hs) m) (congrFun (he t ht) m))
  intro t ht m
  refine ⟨hj m t ht, ?_⟩
  have hρ' := hasDerivWithinAt_coeff hd' (fun u hu => memHs_mono (by decide) (hc'.1 u hu)) m t ht
  have hfb := ((uniqueDiffOn_Icc htime) t ht).eq_deriv _ (h.force_balance_L2 hD hv hw hs m ht)
    (hρ'.congr (hj m) (hj m t ht))
  rw [he t ht] at hfb
  linear_combination -hfb

end DFT.Continuum.Torus.TimeDependent.Density
