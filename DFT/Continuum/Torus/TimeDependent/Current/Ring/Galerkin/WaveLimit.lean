/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.LimitFields
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.TimeFeedback
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.FlowWeakSolution

/-!
# The penalized many-body equation on the continuum ring

The spectral multipliers depend on the circulation and displacement of each
individual approximation. The common limit satisfies the weak Schrödinger equation
with the scalar potential computed from its own state and the prescribed data.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter Topology ForMathlib

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable {b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite} {w : Fn 1} {u : ℝ → Inputs}
variable {x₀ : exchangeSector N 1 fermionic} {a₀ τ C : ℝ}
variable (f : CutoffFamily b E hf w u x₀ a₀ τ C)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hw : VeeAssumption w) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
variable (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B)
variable (hn : ContHs 4 (fun t => (u t).n) τ) (hj : ContHs 3 (fun t => (u t).J) τ)
variable (ht : ContHs 1 (fun t => (u t).Jt) τ)

noncomputable def CutoffFamily.scalar (m : ℕ) (t : ℝ) : Fn 1 :=
  let p := f.z m t
  ((u t).translate p.2.2).scalar w p.2.1 p.1.val.val

include he hw hc hB hC hu hn hj ht in
/-- The finite scalar fields are continuous in L² along their coupled trajectories. -/
theorem CutoffFamily.scalar_continuous (m : ℕ) (t : ℝ) (hti : t ∈ Icc 0 τ) :
    Tendsto (fun s => normL2Sq (f.scalar m s - f.scalar m t)) (𝓝[Icc 0 τ] t) (𝓝 0) := by
  let z := f.z m
  obtain ⟨K, _, dom⟩ := spectral_current_control b E hf (f.L m) he (by decide) hw
  have zm s (hs : s ∈ Icc 0 τ) := (f.flow m).state s hs
  have xcont s (hs : s ∈ Icc 0 τ) :
      Tendsto (fun r => normH11Sq (⇑(z r).1.val.val-⇑(z s).1.val.val)) (𝓝[Icc 0 τ] s) (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (zm s hs).continuousWithinAt).pow 2
    apply squeeze_zero (fun r => normH11Sq_nonneg' _) _ (by simpa [mul_assoc] using (h.const_mul K).const_mul 2)
    intro r
    have q := dom ((z r).1-(z s).1)
    exact (nx_H11_le_H12 q.2.1).2.trans (mul_le_mul_of_nonneg_left q.2.2.1 zero_le_two)
  have total := feedback_time_continuous hw hc hB hC hu hn hj ht
    (x := fun s => (z s).1.val.val) (a := fun s => (z s).2.1) (d := fun s => (z s).2.2)
    (fun s hs => ((f.flow m).circulation s hs).continuousWithinAt)
    (fun s hs => ((f.flow m).shift s hs).continuousWithinAt) (fun s hs => by
      have e := (f.norms m s hs).1
      change 1+normH12Sq (z s).1.val.val+(z s).2.1^2 ≤ C at e
      have q := dom (z s).1
      exact ⟨by linarith [normH12Sq_nonneg' q.2.1], q.2.1, q.1, by linarith [sq_nonneg (z s).2.1]⟩)
    xcont t hti
  exact squeeze_zero (fun s => nx_normL2Sq_nonneg _) (fun s => le_add_of_nonneg_left (sq_nonneg _)) total

variable {f}
include he hw hc hB hC hu hn hj ht in
/-- The spectral limit has the projected equations and compactness bounds for its
own sequence of time-dependent multipliers. -/
theorem CutoffLimit.indexed (d : CutoffLimit f) :
    SpectralIndexedFlowLimitData b E hf w (fun m => f.scalar (d.σ m)) τ τ C x₀
      (fun m => f.L (d.σ m)) (fun m t => (f.z (d.σ m) t).1) d.state := by
  obtain ⟨U, hU, field⟩ := scalar_rate_size (N := N) (M := C) hw hc hB
  have dom m := (spectral_current_control b E hf (f.L m) he (by decide) hw).choose_spec.2
  refine ⟨f.cofinal.comp d.increasing.tendsto_atTop, fun m => f.normalized _, fun m => (f.flow _).state,
    ?_, d.initial.1, d.strong, d.uniform, d.state_cont, ?_, ?_, d.h2, d.mixed⟩
  · intro m t hti
    let k := d.σ m
    let x s := (f.z k s).1
    let W := f.scalar k
    have info s (hs : s ∈ Icc 0 τ) := field _ _ (x s).val.val
      ((hu s hs).translate (f.z k s).2.2) (dom k (x s)).2.1 (f.norms k s hs).1
    obtain ⟨A, hA, diff⟩ := spectralLin_sub_le b E hf (f.L k) he hw (by decide)
    have dx := tendsto_iff_norm_sub_tendsto_zero.mp ((f.flow k).state t hti).continuousWithinAt
    have dv := (f.scalar_continuous he hw hc hB hC hu hn hj ht k t hti).sqrt
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
      simpa using ((dx.const_mul (1+Real.sqrt U)).add (dv.mul_const ‖x t‖)).const_mul A)
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply (diff (W s) (W t) (info s hs).1 (info t hti).1 (x s) (x t)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Real.sqrt_le_sqrt (info s hs).2.1)) (norm_nonneg _))
      le_rfl) hA
  · exact fun m t hti => ⟨(dom _ _).1, (f.norms (d.σ m) t hti).2⟩
  · intro m t hti
    let p := f.z (d.σ m) t
    have e := (f.norms (d.σ m) t hti).1
    change 1+normH12Sq p.1.val.val+p.2.1^2 ≤ C at e
    exact ⟨(dom _ _).2.1, by linarith [sq_nonneg p.2.1]⟩

include he hw hc hB hC hu hn hj ht in
/-- The continuum state obeys the weak Schrödinger equation for the penalized
feedback evaluated along the limiting state, circulation and displacement. -/
theorem CutoffLimit.weak_equation (d : CutoffLimit f) (hτ : 0 < τ) :
    SpectralWeakEquation w τ x₀ d.state (fun t => sectorPotentialAction (d.scalar t) (d.state t)) := by
  have indexed := d.indexed he hw hc hB hC hu hn hj ht
  obtain ⟨U, hU, size⟩ := scalar_rate_size (N := N) (M := C) hw hc hB
  have fields m t (hti : t ∈ Icc 0 τ) := size _ _ _
    ((hu t hti).translate (f.z (d.σ m) t).2.2) (indexed.approx_h12 m t hti).1
    (f.norms (d.σ m) t hti).1
  apply spectral_indexed_weak_equation he (by decide) hw ⟨hτ, le_rfl⟩ indexed (d.scalar)
    (fun m t hti => (fields m t hti).1) ⟨U, hU, fun m t hti => (fields m t hti).2.1⟩
    (fun t hti => ((hu t hti).translate (d.coord t).2).scalar_memL2 hw hc hB _ (d.mixed t hti).1)
  intro t hti
  rw [tendsto_order]
  refine ⟨fun r hr => Eventually.of_forall fun _ => hr.trans_le (nx_normL2Sq_nonneg _), ?_⟩
  intro ε hε
  filter_upwards [d.uniform_fields hw he hc hB hC hu ε hε] with m hm
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (hm t hti)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
