/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.MeshWall

/-!
# Uniform convergence through a moving crossover

Extend the stencil to zero spacing as a continuous function
of spacing and local fraction. Compactness of the entire
fraction interval gives uniformity even in the dilute bond.

## Main results

* `uniform` controls every local fraction by one mesh threshold.
* `all_positions` includes arbitrary translations of the profile.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

noncomputable section
open Real Filter Topology

namespace Mesh

variable {α β p h x : ℝ}

def resolved (α β p h : ℝ) :=
  p*plateau α h + (1-p)*plateau β h + extra α β p h + extra α β p (-h)

def limit (α β p : ℝ) := p*ion α + (1-p)*ion β + p*(1-p)/2*(α+β)^2

lemma secant_continuous (k : ℝ) : Continuous (secant k) := by
  rw [secant,← continuousOn_univ,continuousOn_dslope (by simp)]
  constructor <;> fun_prop

lemma secant_zero (k : ℝ) : secant k 0 = k := by
  rw [secant,dslope_same,(((hasDerivAt_id' (0 : ℝ)).const_mul k).exp).deriv]
  simp

lemma resolved_zero (α β p : ℝ) : resolved α β p 0 = limit α β p := by
  have hr : ratio α β p 0 = 1 := by simp [ratio]
  have ha : average α β p 0 = 1 := by simp [average]
  simp only [resolved,extra,plateau,secant_zero,neg_zero,hr,ha,mul_zero,exp_zero,limit,ion]
  ring

lemma regular (α β p : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => resolved α β z.1 z.2) (p,0) := by
  have fst : Continuous (fun z : ℝ × ℝ => z.1) := continuous_fst
  have snd : Continuous (fun z : ℝ × ℝ => z.2) := continuous_snd
  have hd (h : ℝ) (hh : h = 0) : 2*(ratio α β p h + average α β p h) ≠ 0 := by
    subst h
    norm_num [average,ratio]
  have hp (k : ℝ) : Continuous (plateau k) := by
    exact ((secant_continuous k).pow 2).div
      (continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id)))
      (fun x => (by positivity : 2*exp (k*x) ≠ 0))
  have he : ContinuousAt (fun z : ℝ × ℝ => extra α β z.1 z.2) (p,0) := by
    have h₁ : Continuous (fun z : ℝ × ℝ =>
        z.1*(1-z.1)*(secant (-α) z.2 - secant β z.2)^2) :=
      (fst.mul (continuous_const.sub fst)).mul
        ((((secant_continuous (-α)).comp snd).sub ((secant_continuous β).comp snd)).pow 2)
    have h₂ : Continuous (fun z : ℝ × ℝ =>
        2*(ratio α β z.1 z.2 + average α β z.1 z.2)) := by unfold ratio average; fun_prop
    exact h₁.continuousAt.div h₂.continuousAt (hd 0 rfl)
  have hn : ContinuousAt (fun z : ℝ × ℝ => extra α β z.1 (-z.2)) (p,0) := by
    have hh : ContinuousAt (fun z : ℝ × ℝ => (z.1,-z.2)) (p,0) := by fun_prop
    exact (show ContinuousAt (fun z : ℝ × ℝ => extra α β z.1 z.2) (p,-(0:ℝ))
      by simpa using he).comp (f := fun z : ℝ × ℝ => (z.1,-z.2)) hh
  have hw : Continuous (fun z : ℝ × ℝ => z.1*plateau α z.2 + (1-z.1)*plateau β z.2) :=
    (fst.mul ((hp α).comp snd)).add ((continuous_const.sub fst).mul ((hp β).comp snd))
  exact (hw.continuousAt.add he).add hn

theorem uniform (α β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |stencil α β p h - limit α β p| < ε := by
  let S := {z : ℝ × ℝ | |resolved α β z.1 z.2 - limit α β z.1| < ε}
  have ht : Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨p,h⟩ ⟨_,hh⟩
    change h = 0 at hh
    subst h
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun z : ℝ × ℝ => limit α β z.1) (p,0) := by
      unfold limit; fun_prop
    exact ((regular α β p).sub hc).abs.eventually
      (gt_mem_nhds (by simpa [resolved_zero] using hε))
  obtain ⟨u,v,_,hv,hu,hv',he⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hv' (Set.mem_singleton 0))),
    self_mem_nhdsWithin] with h hh hn p hp
  rw [split α β hp hn]
  exact interior_subset (he (a := (p,h)) ⟨hu hp,hh⟩)

theorem all_positions (α β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ c x,
      |stencil α β (fraction (α+β) c x) h - profile α β c x| < ε := by
  filter_upwards [uniform α β hε] with h hh c x
  rw [profile,wall_eq]
  apply hh
  unfold fraction
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith [exp_pos (2*(α+β)*(x-c))])⟩

end Mesh

end

end DFT.Continuum.General.Inversion.Dissociation
