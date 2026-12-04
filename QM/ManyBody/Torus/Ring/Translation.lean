/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Normed.Lp.Derivative
import ForMathlib.Analysis.Fourier.CircleTranslation
import QM.ManyBody.Torus.Operators

/-!
# Simultaneous translation of an interacting ring

Changing to moving coordinates removes the first order drift produced by a uniform
vector potential. The kinetic and pair parts commute with this transformation; a
one-body potential and the density undergo the same spatial translation.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT DFT.Continuum.Torus.TDDFT.RingCurrent

namespace QM.ManyBody.Torus.Ring

open Complex Set MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ}

/-- Translation acting on all particle coordinates by the same displacement. -/
noncomputable def translateState (b : ℝ) (ψ : Wf N 1) : Wf N 1 :=
  fun p => translationPhase b (totalMom p) * ψ p

/-- Generator of simultaneous spatial translation, with eigenvalues in physical units. -/
noncomputable def momentum (ψ : Wf N 1) : Wf N 1 := rgMul (fun k => kComp k 0) ψ

/-- Translation preserves every many-body Sobolev norm and its finiteness. -/
theorem translateState_sobolev (s : ℕ) (b : ℝ) (ψ : Wf N 1) :
    (MemHsN s (translateState b ψ) ↔ MemHsN s ψ) ∧
      normHsSqN s (translateState b ψ) = normHsSqN s ψ := by
  simp [MemHsN, normHsSqN, translateState, norm_phase]

/-- The mixed Sobolev norm controlling the stress is invariant under the same translation. -/
theorem translateState_mixed (b : ℝ) (ψ : Wf N 1) :
    (MemH12 (translateState b ψ) ↔ MemH12 ψ) ∧
      normH12Sq (translateState b ψ) = normH12Sq ψ := by
  simp [MemH12, normH12Sq, translateState, norm_phase]

/-- Covariance of the scalar many-body Hamiltonian, for the kinetic term, an arbitrary
one-body potential, and translation-invariant pair interactions. -/
theorem hamAct_translate (b : ℝ) (w V : Fn 1) (ψ : Wf N 1) :
    hamAct w (translateField b V) (translateState b ψ) = translateState b (hamAct w V ψ) := by
  have hk : kinAct (translateState b ψ) = translateState b (kinAct ψ) := by
    funext p
    simp only [kinAct, translateState]
    ring
  have hw : veeAct w (translateState b ψ) = translateState b (veeAct w ψ) := by
    funext p
    simp only [veeAct, translateState, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hjl
    · rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [rg_totalMom_pair p (ne_of_lt hjl) q]
      ring
    · simp
  have hv : potAct (translateField b V) (translateState b ψ) = translateState b (potAct V ψ) := by
    funext p
    simp only [potAct, translateState, translateField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    have he : q + totalMom (Function.update p j (p j - q)) = totalMom p := by
      simp only [totalMom, von_sum_update]
      abel
    rw [← he, phase_add]
    ring
  rw [hamAct, hk, hw, hv]
  funext p
  simp [translateState, hamAct, mul_add]

/-- A mixed one-particle marginal transforms as an ordinary translated field. -/
theorem rhoBil_translate [NeZero N] (b : ℝ) (u v : Wf N 1) :
    rhoBil (translateState b u) (translateState b v) = translateField b (rhoBil u v) := by
  funext k
  simp only [rhoBil, translateState, translateField, update_zero_add, totalMom_add_single,
    phase_add, map_mul]
  rw [mul_left_comm (translationPhase b k) (N : ℂ)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  have he : conj (translationPhase b (totalMom p)) * translationPhase b (totalMom p) = 1 := by
    simp [Complex.conj_mul', norm_phase]
  linear_combination conj (u p) * translationPhase b k * v (p + Pi.single 0 k) * he

/-- After translating all particles by a displacement with derivative −2a and removing
the scalar phase with derivative Na², the uniform-vector-gauge equation becomes the
scalar equation. This statement tests the Schrödinger equation at each momentum. -/
theorem moving_frame_equation {S : Set ℝ} {t : ℝ} {a : ℝ} {b θ : ℝ → ℝ}
    (hb : HasDerivWithinAt b (-2 * a) S t)
    (hθ : HasDerivWithinAt θ ((N : ℝ) * a ^ 2) S t)
    (w V : Fn 1) (ψ : ℝ → Wf N 1) (dψ : Wf N 1)
    (hψ : ∀ p, HasDerivWithinAt (fun u => ψ u p) (dψ p) S t)
    (he : ∀ p, I * dψ p = hamAct w V (ψ t) p +
      ((-2 * a * kComp (totalMom p) 0 + N * a ^ 2 : ℝ) : ℂ) * ψ t p)
    (p : Fin N → Mom 1) :
    HasDerivWithinAt
      (fun u => exp ((θ u : ℂ) * I) * translateState (b u) (ψ u) p)
      (-I * hamAct w (translateField (b t) V)
        (exp ((θ t : ℂ) * I) • translateState (b t) (ψ t)) p) S t := by
  let K := kComp (totalMom p) 0
  have hphase := ((hb.mul_const K).ofReal_comp.mul_const I).cexp
  have h := (hθ.ofReal_comp.mul_const I).cexp.mul (hphase.mul (hψ p))
  apply h.congr_deriv
  rw [hamAct_smul, hamAct_translate]
  change _ = -I * (exp ((θ t : ℂ) * I) * (translationPhase (b t) (totalMom p) *
    hamAct w V (ψ t) p))
  rw [show hamAct w V (ψ t) p = I * dψ p -
    ((-2 * a * K + N * a ^ 2 : ℝ) : ℂ) * ψ t p by rw [he p]; ring]
  dsimp only [translationPhase, K, Pi.mul_apply]
  push_cast
  ring_nf
  simp [I_sq]

/-- A strong equation in the moving frame follows from the original mode equations
whenever the transformed scalar Hamiltonian is continuous in L². -/
theorem moving_frame_strong {T : ℝ} {a b θ : ℝ → ℝ} (w : Fn 1) (V : ℝ → Fn 1)
    (ψ dψ : ℝ → Wf N 1) {φ G : ℝ → lp (fun _ : Fin N → Mom 1 => ℂ) 2}
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (-2 * a t) (Icc 0 T) t)
    (hθ : ∀ t ∈ Icc 0 T, HasDerivWithinAt θ ((N : ℝ) * a t ^ 2) (Icc 0 T) t)
    (hd : ∀ t ∈ Icc 0 T, ∀ p, HasDerivWithinAt (fun s => ψ s p) (dψ t p) (Icc 0 T) t)
    (he : ∀ t ∈ Icc 0 T, ∀ p, I * dψ t p = hamAct w (V t) (ψ t) p +
      ((-2 * a t * kComp (totalMom p) 0 + N * a t ^ 2 : ℝ) : ℂ) * ψ t p)
    (hφ : ∀ t ∈ Icc 0 T, ⇑(φ t) = exp ((θ t : ℂ) * I) • translateState (b t) (ψ t))
    (hG : ∀ t ∈ Icc 0 T, ⇑(G t) = -I • hamAct w (translateField (b t) (V t)) (φ t))
    (hc : ContinuousOn G (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt φ (G t) (Icc 0 T) t := by
  apply lp.hasDerivWithinAt_of_apply hc _ ht
  intro p u hu
  have h := moving_frame_equation (hb u hu) (hθ u hu) w (V u) ψ (dψ u) (hd u hu) (he u hu) p
  rw [← hφ u hu] at h
  have val s (hs : s ∈ Icc 0 T) := congrFun (hφ s hs) p
  exact (h.congr val (val u hu)).congr_deriv (congrFun (hG u hu) p).symm

end QM.ManyBody.Torus.Ring
