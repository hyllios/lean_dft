/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffRate
import ForMathlib.Analysis.ODE.LocalEnergyBarrier

/-!
# A common interval for entangled spin cutoff trajectories

## Main results

* `spin_cutoff_uniform` gives the spatial bounds and time modulus required
  by finite-spin compactness and the integrated potential and current bounds.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set MeasureTheory
open scoped InnerProductSpace

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

omit [NeZero N] in
private theorem speed_lipschitz {S : Finset (Fin N → Mom D)} {ψ v : ℝ → NxE S} {T L : ℝ}
    (hL : 0 ≤ L) (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (v t) (Icc 0 T) t ∧ ‖v t‖ ^ 2 ≤ L) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      normL2SqN (nxExt S (ψ t) - nxExt S (ψ s)) ≤ L * |t-s|^2 := by
  intro s hs t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hv u hu).1)
    (fun u hu => by simpa only [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt (hv u hu).2)
    (convex_Icc (0:ℝ) T) hs ht
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← nxExt_sub, ← nx_norm_sq]
  simpa only [mul_pow,Real.sq_sqrt hL,Real.norm_eq_abs] using hp

/-- The zero-extended plane-wave orbitals as coefficient functions. -/
noncomputable abbrev spinPlaneOrb (ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n))
    (n : ℕ) (t : ℝ) (i : Fin N → σ) : Wf N D := nxExt (nxS n) (ψ n i t)

/-- The sum of the coefficient divergences at a cutoff time. -/
noncomputable abbrev spinPlaneCurrent
    (ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n))
    (n : ℕ) (t : ℝ) : Fn D := ∑ i, divCurrent (spinPlaneOrb ψ n t i)

set_option maxHeartbeats 1000000 in -- Elaborate the dependent cutoff domains and barrier.
/-- The simultaneous spatial and temporal estimates for an actual common-field family.
Only the orbital initial norms and joint mass are used for normalization. -/
theorem spin_cutoff_uniform (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c I : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hd : InD ρ ρ' ρ'' T) (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    (hI : 0 ≤ I) (ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n))
    (V W : ℕ → ℝ → Fn D) (fermi : Bool)
    (h₀ : ∀ n i, normHsSqN 2 (spinPlaneOrb ψ n 0 i) ≤ I ∧ normH12Sq (spinPlaneOrb ψ n 0 i) ≤ I)
    (hm : ∀ n t, t ∈ Icc 0 T → ∀ i, normL2SqN (spinPlaneOrb ψ n t i) ≤ 1)
    (hex : ∀ n t, t ∈ Icc 0 T → SpinExchange fermi (spinPlaneOrb ψ n t))
    (hf : ∀ n t, t ∈ Icc 0 T → IsSpinVPsi v (ρ t) (ρ'' t) (spinPlaneOrb ψ n t) (V n t) ∧
      IsReal (V n t - ρ' t) ∧ W n t = V n t - ρ' t - spinPlaneCurrent ψ n t)
    (hψ : ∀ n i t, t ∈ Icc 0 T → HasDerivWithinAt (ψ n i)
      (nxLin v (nxS n) (W n t) (ψ n i t)) (Icc 0 T) t) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ (0 : ℝ), ∀ n,
      (∀ t ∈ Icc 0 τ, normL2Sq (W n t) ≤ B ∧ ∀ i,
        normHsSqN 2 (spinPlaneOrb ψ n t i) ≤ B ∧ normH12Sq (spinPlaneOrb ψ n t i) ≤ B) ∧
      (∀ i s, s ∈ Icc 0 τ → ∀ t ∈ Icc 0 τ,
        normL2SqN (spinPlaneOrb ψ n t i - spinPlaneOrb ψ n s i) ≤ B*|t-s|^2) ∧
      (let j := fun t => normHsSq 2 (spinPlaneCurrent ψ n t)
       IntervalIntegrable j volume 0 τ → (∫ t in (0:ℝ)..τ, j t) ≤ B ∧
         (IntervalIntegrable (fun t => normHsSq 2 (W n t)) volume 0 τ →
           (∫ t in (0:ℝ)..τ, normHsSq 2 (W n t)) ≤ B)) := by
  classical
  obtain ⟨K,hK,hq⟩ := rg_Qf_bounds (N := N) hv
  obtain ⟨P,hP,hpG⟩ := nx_G_le_H2 (N := N) hv K
  obtain ⟨H,hH,hh⟩ := nx_H2_le_G (N := N) hv K
  let x := spinPlaneOrb ψ
  let E n t i := rgEM v K (nxM N n) (x n t i)
  let G n t i := ‖nxHK hv (nxS n) K (ψ n i t)‖^2
  let Z n t := ∑ i, (E n t i + G n t i)
  let J n t := normHsSq 2 (spinPlaneCurrent ψ n t)
  let d n t := spinCutoffRate v K n (W n t) (x n t)
  have sp n t i : NxSupp (nxS n) (x n t i) := nx_supp_ext _
  have gval n t i : G n t i = normL2SqN (nxProj (nxS n) (hamK v K (x n t i))) :=
    nx_norm_sq_res _
  have gnn n t i : 0 ≤ G n t i := sq_nonneg _
  have ecomp n t i : normH12Sq (x n t i)/2 ≤ E n t i ∧ E n t i ≤ (2+K+K)*normH12Sq (x n t i) := by
    have hs := sp n t i
    have h₁ := hq K le_rfl _ (hs.memHsN 1)
    have h₂ := hq K le_rfl _ (rg_memHsN_rgMul_b 1 (nxM N n) (hs.memHsN 1))
    dsimp only [E]
    rw [← nx_rgEbar_eq hs,rg_EM_eq hv K _ (hs.memHsN 2),rgEbar]
    constructor <;> linarith
  have enn n t i : 0 ≤ E n t i :=
    (div_nonneg (normH12Sq_nonneg' (sp n t i).memH12) zero_le_two).trans
    (ecomp n t i).1
  have znn n t : 0 ≤ Z n t := Finset.sum_nonneg fun i _ => add_nonneg (enn n t i) (gnn n t i)
  let k := (Fintype.card (Fin N → σ) : ℝ)
  let z := k*((2+K+K)*I+P*I)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hz0 n : Z n 0 ≤ z := by
    have hstep i := add_le_add
      ((ecomp n 0 i).2.trans (mul_le_mul_of_nonneg_left (h₀ n i).2 (by positivity)))
      ((gval n 0 i).le.trans ((hpG _ _ (sp n 0 i)).trans (mul_le_mul_of_nonneg_left (h₀ n i).1 hP)))
    simpa only [Z,z,k,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i))
  let A := 3*(z+1)+H*(z+2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have localBounds n t (ht : t ∈ Icc 0 T) (hz' : Z n t ≤ z+1) (i : Fin N → σ) :
      NxSupp (nxS n) (x n t i) ∧ normHsSqN 2 (x n t i) ≤ A ∧ normH12Sq (x n t i) ≤ A ∧
      normL2SqN (nxProj (nxS n) (hamK v K (x n t i))) ≤ A := by
    have h := (Finset.single_le_sum (s := Finset.univ) (f := fun i => E n t i+G n t i)
      (fun j _ => add_nonneg (enn n t j) (gnn n t j)) (Finset.mem_univ i)).trans hz'
    have hG : G n t i ≤ z+1 := by linarith [enn n t i]
    have h2 := hh _ _ (sp n t i)
    rw [← gval] at h2
    have h2' := h2.trans (mul_le_mul_of_nonneg_left (show G n t i+normL2SqN (x n t i) ≤ z+2 by
      linarith [hm n t ht i]) hH)
    have h123 := (ecomp n t i).1
    have hz2 := mul_nonneg hH (by linarith : 0 ≤ z+2)
    dsimp only [A]; rw [← gval]
    exact ⟨sp n t i, by linarith, by linarith [gnn n t i], by linarith⟩
  have hW n t (ht : t ∈ Icc 0 T) : MemHs 2 (W n t) := by
    rw [(hf n t ht).2.2]
    refine ((hf n t ht).1.1.sub (hd.2.2.1.1 t ht)).sub ?_
    exact Finset.sum_induction _ (fun y => MemHs 2 y) (fun _ _ => MemHs.add) (by simp [MemHs])
      (fun i _ => nx_divCurrent_memHs (sp n t i) 2)
  have hder n t (ht : t ∈ Icc 0 T) : HasDerivWithinAt (Z n) (d n t) (Icc 0 T) t := by
    let W' u := if u ∈ Icc 0 T then W n u else 0
    have hw' u : MemHs 2 (W' u) := by
      by_cases hu : u ∈ Icc 0 T
      · simpa only [W',ite_eq_left hu] using hW n u hu
      · rw [show W' u = 0 from ite_eq_right hu]; simp [MemHs]
    apply HasDerivWithinAt.fun_sum (u := Finset.univ)
    intro i _
    have he := nx_E_deriv hv hD (nxS n) K (nxM N n) hw' (ψ := ψ n i)
      (fun u hu => by simpa only [W',ite_eq_left hu] using hψ n i u hu) t ht
    simp only [W', ite_eq_left ht] at he
    exact he.add (plane_graph_deriv hv (hψ n i t ht))
  obtain ⟨C,hC,hrate⟩ := spin_cutoff_rate (N := N) (σ := σ) hD hv hc hd hp hA hK
  have fixed n t (ht : t ∈ Icc 0 T) (hz' : Z n t ≤ z+1) :
      d n t + J n t/2 ≤ C ∧ normHsSq 2 (W n t) ≤ C+2*J n t ∧ normL2Sq (W n t) ≤ C := by
    have hr := hrate n t ht (x n t) (V n t) fermi (localBounds n t ht hz') (hex n t ht)
      (hf n t ht).2.1 (hf n t ht).1
    dsimp only [d,J]
    rw [(hf n t ht).2.2]
    exact hr
  obtain ⟨τ,hτ,B,hB,hbar⟩ := ForMathlib.local_energy_barrier hT hz hC
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have short n := hbar (Z n) (d n) (J n) (hz0 n)
    (fun t ht => ⟨znn n t,nx_normHsSq_nonneg _ _, hder n t ht⟩)
    (fun t ht hs => (fixed n t ht hs).1)
  obtain ⟨Cp,hCp,Cv,hCv,hlin⟩ := nx_lin_norm_le (N := N) hD hv
  let L := 3*(A+Cp*C*A+Cv*(2*A))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let B' := A+C+L+B+C*T+2*B
  have hCT := mul_nonneg hC hT.le
  refine ⟨τ,hτ,B',by dsimp only [B']; positivity,fun n => ?_⟩
  have bounds t (ht : t ∈ Icc 0 τ) := localBounds n t (hsub ht) ((short n).1 t ht)
  have field t (ht : t ∈ Icc 0 τ) := fixed n t (hsub ht) ((short n).1 t ht)
  have hA' : A ≤ B' := by dsimp only [B']; linarith
  have hC' : C ≤ B' := by dsimp only [B']; linarith
  have hL' : L ≤ B' := by dsimp only [B']; linarith
  refine ⟨fun t ht => ⟨(field t ht).2.2.trans hC',fun i =>
    ⟨(bounds t ht i).2.1.trans hA',(bounds t ht i).2.2.1.trans hA'⟩⟩, ?_, ?_⟩
  · intro i s hs t ht
    refine (speed_lipschitz (ψ := ψ n i) hL (fun u hu => ⟨(hψ n i u (hsub hu)).mono hsub,?_⟩)
      s hs t ht).trans (mul_le_mul_of_nonneg_right hL' (sq_nonneg _))
    have h := hlin _ _ (ψ n i u) (hW n u (hsub hu)).memL2
    have hb := (bounds u hu i).2.1
    have hp' := mul_le_mul (mul_le_mul_of_nonneg_left (field u hu).2.2 hCp) hb
      (ne_normHsSqN_nonneg 2 _) (mul_nonneg hCp hC)
    have hs' := mul_le_mul_of_nonneg_left ((ne_memHsN_one ((sp n u i).memHsN 2)).2.trans
      (mul_le_mul_of_nonneg_left hb zero_le_two)) hCv
    dsimp only [L]; linarith
  · dsimp only
    intro hj
    have hJ := (short n).2 hj
    refine ⟨hJ.trans (by dsimp [B']; linarith),fun hu => ?_⟩
    have hi := intervalIntegral.integral_mono_on hτ.1.le hu
      (intervalIntegrable_const.add (hj.const_mul 2)) (fun t ht => (field t ht).2.1)
    rw [intervalIntegral.integral_add intervalIntegrable_const (hj.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hi
    simp only [sub_zero, smul_eq_mul] at hi
    dsimp only [B']; linarith [mul_le_mul_of_nonneg_right hτ.2 hC]

end DFT.Continuum.Torus.TimeDependent.Density
