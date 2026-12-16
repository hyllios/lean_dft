/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Compensation

/-!
# Differentiating the interacting search along weight paths

At a fixed target density the spectral value is a supporting plane.
The explicit rotation bounds the error on the other side by a term
whose first derivative vanishes.

## Main results

* `Dimer.path_deriv` works for both weight directions at once.
* `Dimer.interacting_fixed` gives the hypotheses of the fixed-search
  correction theorem at the asymmetric benchmark.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response Filter Topology
open scoped ComplexOrder

variable {p q : ℝ}

private lemma zero_deriv {f g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g 0 a)
    (hz : g a = 0) (h : ∀ᶠ t in 𝓝 a, 0 ≤ f t ∧ f t ≤ g t) : HasDerivAt f 0 a := by
  have hf := h.self_of_nhds
  have he : f a = 0 := le_antisymm (hf.2.trans hz.le) hf.1
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hg ⊢
  intro ε hε
  filter_upwards [h, hg hε] with t ht ht'
  simp only [he, hz, smul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (ht.1.trans ht.2)] at ht' ⊢
  exact ht.2.trans ht'

theorem path_deriv {P Q : ℝ → ℝ} {a u v : ℝ} (hp : HasDerivAt P u a)
    (hq : HasDerivAt Q v a) (hs : 0 < spread (P a) (Q a)) :
    HasDerivAt (fun z => searchReal singletH (central (P a) (Q a)) (P z) (Q z))
      (2*u + 7/2*v) a := by
  let x := central (P a) (Q a)
  let d := fun z => residual x (P z) (Q z)
  let r := fun z => adjust (d z)
  let c := fun z => cost (P z) (Q z) (r z)
  have hP := hp.differentiableAt
  have hQ := hq.differentiableAt
  have hw : DifferentiableAt ℝ (fun z => spread (P z) (Q z)) a := by
    unfold spread; fun_prop
  have hd : DifferentiableAt ℝ d a := by
    apply DifferentiableAt.div _ hw hs.ne'
    unfold central
    fun_prop
  have h0 : d a = 0 := by simp [d, residual, x]
  have hb : 0 < disc (d a) := by rw [h0]; norm_num [disc]
  have hk : DifferentiableAt ℝ (fun z => disc (d z)) a := by unfold disc; fun_prop
  have hr : DifferentiableAt ℝ r a := by
    have hn : (35 : ℝ) + √(disc (d a)) ≠ 0 := by positivity
    apply DifferentiableAt.div _ ((differentiableAt_const (35 : ℝ)).add (hk.sqrt hb.ne')) hn
    exact hd.const_mul _
  have hr0 : r a = 0 := by simp [r, adjust, h0]
  have hc : HasDerivAt c 0 a := by
    have hsq := hr.hasDerivAt.pow 2
    have hint := (hsq.const_mul 6).div ((hsq.const_mul 3).const_add 7)
      (by simp [hr0])
    have hv := hw.hasDerivAt.mul hint
    simpa only [hr0, Pi.div_apply, Pi.pow_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
      Nat.reduceSub, pow_one, zero_mul, zero_sub, sub_zero, add_zero, zero_add] using! hv
  have hg : HasDerivAt (fun z => searchReal singletH x (P z) (Q z) - slope (P z) (Q z)) 0 a := by
    refine zero_deriv hc (by simp [c, cost, hr0]) ?_
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds hs),
      hk.continuousAt.eventually (lt_mem_nhds hb)] with z hz hz'
    exact squeeze hz hz'
  have hl : HasDerivAt (fun z => slope (P z) (Q z)) (2*u+7/2*v) a :=
    ((hp.const_mul 2).const_add (-1)).add (hq.const_mul (7/2))
  simpa only [sub_add_cancel, zero_add, Pi.add_def] using! hg.add hl

theorem interior (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), Allowed z.1 z.2 ∧ 0 < spread z.1 z.2 ∧
      0 < disc (residual (central p q) z.1 z.2) := by
  have hs : 0 < spread p q := by unfold spread; linarith
  have hd : ContinuousAt (fun z : ℝ × ℝ => disc (residual (central p q) z.1 z.2)) (p,q) := by
    unfold disc residual
    have hw : spread (p,q).1 (p,q).2 ≠ 0 := hs.ne'
    unfold spread central at *
    fun_prop (disch := assumption)
  have hb : 0 < disc (residual (central p q) p q) := by norm_num [disc, residual]
  have hc : Continuous (fun z : ℝ × ℝ => spread z.1 z.2) := by unfold spread; fun_prop
  have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), 0 < spread z.1 z.2 :=
    hc.continuousAt.eventually (lt_mem_nhds hs)
  have hv : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), z.2 < z.1 :=
    continuous_snd.continuousAt.eventually_lt continuous_fst.continuousAt h₂
  have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 (p,q), 0 < z.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds h₃)
  filter_upwards [hu, hd.eventually (lt_mem_nhds hb), hv, ht] with z hz hδ hq hp
  refine ⟨⟨?_,hq.le,hp.le⟩,hz,hδ⟩
  change 0 < spread z.1 z.2 at hz
  unfold spread at hz
  linarith

theorem interacting_fixed (h₁ : p < 1 - p - q) (h₂ : q < p) (h₃ : 0 < q) :
    FixedSearch interacting (constant 0) (constant (central p q))
      (searchReal singletH (central p q)) p q := by
  have hs : 0 < spread p q := by unfold spread; linarith
  constructor
  · filter_upwards [interior h₁ h₂ h₃] with z hz
    refine certificate (S := interacting) rfl hz.1 ⟨_,compensate hz.1 hz.2.1 hz.2.2⟩ _ _ ?_
    intro he
    subst z
    rw [inter_ham]
    exact ⟨rotated 0, central_state hz.1⟩
  · exact (path_deriv (hasDerivAt_id' p) (hasDerivAt_const p q) hs).differentiableAt
  · exact (path_deriv (hasDerivAt_const q p) (hasDerivAt_id' q) hs).differentiableAt

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
