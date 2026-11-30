/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RegularityOps

/-!
# Simultaneous translation of an interacting ring

Changing to moving coordinates removes the first order drift produced by a uniform
vector potential. The kinetic and pair parts commute with this transformation; a
one-body potential and the density undergo the same spatial translation.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex Set MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ}

/-- The multiplier for translating a Fourier mode by a real displacement. -/
noncomputable def translationPhase (b : ℝ) (k : Mom 1) : ℂ :=
  exp ((b * kComp k 0 : ℝ) * I)

private theorem phase_add (b : ℝ) (k l : Mom 1) :
    translationPhase b (k + l) = translationPhase b k * translationPhase b l := by
  rw [translationPhase, translationPhase, translationPhase, ← exp_add]
  congr 1
  simp only [kComp, Pi.add_apply, Int.cast_add]
  push_cast
  ring

private theorem norm_phase (b : ℝ) (k : Mom 1) : ‖translationPhase b k‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- Translation acting on a one-body field. -/
noncomputable def translateField (b : ℝ) (f : Fn 1) : Fn 1 := fun k => translationPhase b k * f k

/-- Translation acting on all particle coordinates by the same displacement. -/
noncomputable def translateState (b : ℝ) (ψ : Wf N 1) : Wf N 1 :=
  fun p => translationPhase b (totalMom p) * ψ p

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

/-- For a continuous square-summable source, the coordinate equations on the closed
time interval imply the strong Hilbert-space derivative, also at its endpoints. -/
theorem strong_deriv_of_modes {ι : Type*} {T : ℝ}
    {ψ F : ℝ → lp (fun _ : ι => ℂ) 2} (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ p t, t ∈ Icc 0 T → HasDerivWithinAt (fun u => ψ u p) (F t p) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt ψ (F t) (Icc 0 T) t := by
  let g := IccExtend (ht.1.trans ht.2) ((Icc 0 T).domRestrict F)
  have hc : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hF)
  have hg u (hu : u ∈ Icc 0 T) : g u = F u := IccExtend_of_mem _ _ hu
  have sol u (hu : u ∈ Icc 0 T) : ψ u = ψ 0 + ∫ s in (0 : ℝ)..u, g s := by
    apply lp.ext
    funext p
    let ev := lp.evalCLM ℂ (fun _ : ι => ℂ) 2 p
    have sub : Icc (0 : ℝ) u ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
      (show ContinuousOn (fun s => ψ s p) (Icc 0 u) from
        fun s hs => ((hd p s (sub hs)).continuousWithinAt).mono sub)
      (fun s hs => (hd p s (sub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2)))
      (((ev.continuous.comp_continuousOn hF).mono sub).intervalIntegrable_of_Icc hu.1)
    change ψ u p = ψ 0 p + ev (∫ s in (0 : ℝ)..u, g s)
    rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable 0 u)]
    apply eq_add_of_sub_eq'
    refine H.symm.trans (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le hu.1] at hs
    rw [hg s (sub hs)]
    rfl
  have d := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 T)
  rw [hg t ht] at d
  exact (d.const_add (ψ 0)).congr sol (sol t ht)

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
  apply strong_deriv_of_modes hc _ ht
  intro p u hu
  have h := moving_frame_equation (hb u hu) (hθ u hu) w (V u) ψ (dψ u) (hd u hu) (he u hu) p
  rw [← hφ u hu] at h
  have val s (hs : s ∈ Icc 0 T) := congrFun (hφ s hs) p
  exact (h.congr val (val u hu)).congr_deriv (congrFun (hG u hu) p).symm

end DFT.Continuum.Torus.TDDFT.RingCurrent
