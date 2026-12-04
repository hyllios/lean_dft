/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.EnergyPropagation
import QM.ManyBody.Torus.SpinComponents

/-!
# First-particle reduction of a spin-traced energy pairing

A simultaneous particle exchange acts on the summation variables for both spin
and momentum. Its sign cancels between the two orbitals in the inner product.

## Main results

* `spin_rgD_tagged` reduces the weighted derivative to first-particle pairings.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ] {fermi : Bool}

private theorem spin_pair {X x : (Fin N → σ) → Wf N D}
    (hX : SpinExchange fermi X) (hx : SpinExchange fermi x) (g : Mom D → ℝ) (W : Fn D)
    (hs : ∀ i, Summable fun p => conj (X i p) * rgMul g (mulOne W (x i)) p) :
    ∑ i, innerN (X i) (rgMul g (potAct W (x i))) =
      N * ∑ i, innerN (X i) (rgMul g (mulOne W (x i))) := by
  classical
  let Y := fun i (j : Fin N) (p : Fin N → Mom D) =>
    ∑' q, W q * x i (Function.update p j (p j - q))
  let f := fun i j p => conj (X i p) * rgMul g (Y i j) p
  let f₀ := fun i p => conj (X i p) * rgMul g (mulOne W (x i)) p
  have hj (j : Fin N) : (∀ i, Summable (f i j)) ∧ (∑ i, ∑' p, f i j p) = ∑ i, ∑' p, f₀ i p := by
    let π := Equiv.swap (0 : Fin N) j
    let s : (Fin N → σ) ≃ (Fin N → σ) :=
      ⟨fun i => i ∘ π, fun i => i ∘ π.symm, fun i => by ext; simp, fun i => by ext; simp⟩
    let e := fbPermEquiv (D := D) π
    let ε : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
    have hY (i p) : Y (s i) j (e p) = ε * mulOne W (x i) p := by
      change (∑' q, W q * x (i ∘ π) (Function.update (p ∘ π) j ((p ∘ π) j - q))) = _
      rw [mulOne, ← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [ne_comp_swap_apply, ← ne_update_swap, hx π]
      ring
    have hp (i p) : f (s i) j (e p) = f₀ i p := by
      simp only [f, f₀, rgMul, hY]
      change conj (X (i ∘ π) (p ∘ π)) * ((g (totalMom (p ∘ π)) : ℂ) * (ε * _)) = _
      rw [ne_totalMom_comp, hX π, map_mul]
      linear_combination (conj (X i p) * ((g (totalMom p) : ℂ) * mulOne W (x i) p))
        * rg_conj_sign_mul fermi π
    constructor
    · intro i
      obtain ⟨k,rfl⟩ := s.surjective i
      rw [← e.summable_iff]
      exact (hs k).congr fun p => (hp k p).symm
    · rw [← s.sum_comp (fun i => ∑' p, f i j p)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← e.tsum_eq (f (s i) j)]
      exact tsum_congr (hp i)
  have hper i : innerN (X i) (rgMul g (potAct W (x i))) = ∑ j, ∑' p, f i j p := by
    unfold innerN
    rw [← Summable.tsum_finsetSum (fun j _ => (hj j).1 i)]
    apply tsum_congr
    intro p
    simp only [f, Y, rgMul, potAct, Finset.mul_sum]
  simp_rw [hper]
  rw [Finset.sum_comm]
  simp_rw [(hj _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

omit [NeZero N] [Fintype σ] in
private theorem spin_ham {Vee : Fn D} (hv : VeeAssumption Vee) (K : ℝ)
    {x : (Fin N → σ) → Wf N D} (hx : SpinExchange fermi x) :
    SpinExchange fermi (fun i => hamK Vee K (x i)) := by
  intro π i p
  let ε : ℂ := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  have hperm : permWf π (x (i ∘ π)) = ε • x i := funext (hx π i)
  have h := congrFun (hamAct_permWf π hv.even 0 (x (i ∘ π))) p
  rw [hperm, hamAct_smul] at h
  change ε * hamAct Vee 0 (x i) p = hamAct Vee 0 (x (i ∘ π)) (p ∘ π) at h
  simp only [hamK, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h, hx π]
  dsimp only [ε]
  ring

omit [NeZero N] [Fintype σ] in
private theorem spin_mul (g : Mom D → ℝ) {x : (Fin N → σ) → Wf N D}
    (hx : SpinExchange fermi x) : SpinExchange fermi (fun i => rgMul g (x i)) := by
  intro π i p
  simp only [rgMul, ne_totalMom_comp, hx π]
  ring

/-- The spin trace of the full energy derivative equals that of the tagged
derivative, including the factor `N` in both terms. -/
theorem spin_rgD_tagged (hD : D ≤ 3) {Vee : Fn D} (hv : VeeAssumption Vee) (K M : ℝ)
    {W : Fn D} (hw : MemHs 2 W) {x : (Fin N → σ) → Wf N D}
    (h2 : ∀ i, MemHsN 2 (x i)) (hx : SpinExchange fermi x) :
    ∑ i, rgD Vee K M W (x i) = ∑ i, rgTaggedD Vee K M W (x i) := by
  classical
  obtain ⟨_, _, hH⟩ := rg_hamK_bound (N := N) hv K
  let b : Mom D → ℝ := rgB M
  have hm i := rg_mulOne_memL2N hD hw (h2 i)
  have h₁ := spin_pair (spin_ham hv K hx) hx (fun _ => 1) W (fun i => by
    rw [rgMul_one]; exact ne_summable_inner (hH _ (h2 i)).1 (hm i))
  simp_rw [rgMul_one] at h₁
  have h₂ := spin_pair (spin_ham hv K (spin_mul b hx)) hx b W (fun i =>
    ne_summable_inner (hH _ (rg_memHsN_rgMul_b 2 M (h2 i))).1 (rg_memL2N_rgMul_b M (hm i)))
  have hi₁ := congrArg Complex.im h₁
  have hi₂ := congrArg Complex.im h₂
  simp only [rg_natCast_mul_im, Complex.im_sum] at hi₁ hi₂
  simp only [rgD, rgTaggedD, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hi₁, hi₂]
  ring

end DFT.Continuum.Torus.TimeDependent.Density
