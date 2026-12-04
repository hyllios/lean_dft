/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Potential
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.VPsiCont

/-!
# Continuity of a common elliptic field for finite spin

## Main results

* `spin_field_continuous` uses continuity of the spin-summed source on the
  mixed wavefunction domain. Statement pending approval.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus

open Filter Set Topology

variable {D N : ℕ} [NeZero N]

private theorem cont_add {s : ℕ} {T : ℝ} {f g : ℝ → Fn D}
    (hf : ContHs s f T) (hg : ContHs s g T) : ContHs s (fun t => f t + g t) T := by
  refine ⟨fun t ht => (hf.1 t ht).add (hg.1 t ht), fun t ht => ?_⟩
  have hc := ((hf.2 t ht).add (hg.2 t ht)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun m => by
    have := kSq_nonneg (D := D) m
    positivity) ?_ (by simpa using hc)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h := du_normHsSq_sub_le ((hf.1 u hu).sub (hf.1 t ht)) ((hg.1 u hu).sub (hg.1 t ht)).neg
  rw [sub_neg_eq_add, du_normHsSq_neg] at h
  rw [mul_add]
  convert h using 1 <;> congr 1 <;> abel

/-- A difference of Sobolev-continuous curves is Sobolev-continuous. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.ContHs.sub {s : ℕ} {T : ℝ} {f g : ℝ → Fn D}
    (hf : ContHs s f T) (hg : ContHs s g T) : ContHs s (fun t => f t - g t) T := by
  have hn : ContHs s (fun t => -g t) T := by
    refine ⟨fun t ht => (hg.1 t ht).neg,fun t ht => ?_⟩
    have he u : -g u - -g t = -(g u - g t) := by abel
    simpa only [he,du_normHsSq_neg] using hg.2 t ht
  simpa only [sub_eq_add_neg] using cont_add hf hn

/-- Continuity in the Fourier Sobolev norm is closed under finite sums. -/
theorem _root_.DFT.Continuum.Torus.TDDFT.ContHs.finite_sum {ι : Type*} [Fintype ι] {s : ℕ} {T : ℝ}
    (f : ι → ℝ → Fn D) (hf : ∀ i, ContHs s (f i) T) : ContHs s (fun t => ∑ i, f i t) T := by
  classical
  suffices h : ∀ A : Finset ι, ContHs s (fun t => ∑ i ∈ A, f i t) T from h _
  intro A
  induction A using Finset.induction_on with
  | empty => simpa [ContHs, MemHs, normHsSq] using
      (fun (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ T) =>
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Icc 0 T] t) (𝓝 0)))
  | insert i A hi ih => simpa only [Finset.sum_insert hi] using cont_add (hf i) ih

/-- At a continuous mixed-norm spin state the shared potential is strongly H²-continuous. -/
theorem spin_field_continuous {σ : Type*} [Fintype σ] (hD : D ≤ 3) {v : Fn D}
    (hv : VeeAssumption v) {ρ ρ' ρ'' V : ℝ → Fn D} {T τ c : ℝ} (hc : 0 < c)
    (hd : InD ρ ρ' ρ'' T) (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    (hτ : τ ∈ Ioc 0 T) (x : ℝ → (Fin N → σ) → Wf N D) (hx : ∀ ξ, ContH12 (fun t => x t ξ) τ)
    (hV : ∀ t ∈ Icc 0 τ, IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t)) : ContHs 2 V τ :=
  elliptic_field_continuous hD hc hd hp hτ
    (ContHs.finite_sum _ (fun ξ => contHs_zero_qPsi hD hv (hx ξ))) hV

end DFT.Continuum.Torus.TimeDependent.Density
