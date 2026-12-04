/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Solution
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication

/-!
# Ambient graph and multiplication curves before strong regularity

An H²-bounded, H¹₁-continuous wavefunction has an integrable free Hamiltonian
image. Its product with an L²-continuous scalar field is continuous in L².
Neither conclusion requires exchange symmetry.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology
open scoped lp

variable {N D : ℕ}
local notation3 "X" => ℓ²(Fin N → Mom D, ℂ)

private noncomputable def asVector (u : Wf N D) : X := by
  classical
  exact if h : Memℓp u 2 then ⟨u,h⟩ else 0

private theorem asVector_eq {u : Wf N D} (hu : MemL2N u) : ⇑(asVector u) = u := by
  have h : Memℓp u 2 := by rw [memℓp_gen_iff (by norm_num)]; simpa [MemL2N] using hu
  simp [asVector,h]

private theorem vector_norm (x : X) : ‖x‖^2 = normL2SqN x := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x

/-- Coefficient convergence of the full Hamiltonian from strong L² convergence
of the fields and states and a uniform state L² bound. -/
theorem planeWave_hamiltonian_mode_limit {v : Fn D} (hv : VeeAssumption v)
    {α : Type*} {l : Filter α} (W : α → Fn D) (x : α → Wf N D) (u : Fn D)
    (z : Wf N D) (p : Fin N → Mom D) {B : ℝ} (hu : MemL2 u) (hz : MemL2N z)
    (hb : ∀ᶠ n in l, MemL2 (W n) ∧ MemL2N (x n) ∧ normL2SqN (x n) ≤ B)
    (h₁ : Tendsto (fun n => normL2Sq (W n-u)) l (𝓝 0))
    (h₂ : Tendsto (fun n => normL2SqN (x n-z)) l (𝓝 0)) :
    Tendsto (fun n => hamAct v (W n) (x n) p) l (𝓝 (hamAct v u z p)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have a := h₂.sqrt
  have b := h₁.sqrt
  have lim := (((a.const_mul (kSqN p)).add ((b.mul_const (√B)).const_mul (N : ℝ))).add
    ((a.const_mul (√(normL2Sq u))).const_mul (N : ℝ))).add
    ((a.const_mul (√(∑' q, ‖v q‖ ^ 2))).const_mul ((N : ℝ)*N))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa using lim)
  filter_upwards [hb] with n hn
  refine (nx_coeff_ham_le hv hn.1 hu hn.2.1 hz p).trans ?_
  gcongr
  exact hn.2.2

/-- Fourier H¹₁ convergence with memberships implies strong L² convergence. -/
theorem planeWave_l2_of_h11 {α : Type*} {l : Filter α} (x : α → Wf N D) (z : Wf N D)
    (hx : ∀ᶠ n in l, NxH11 (x n)) (hz : NxH11 z)
    (hl : Tendsto (fun n => normH11Sq (x n-z)) l (𝓝 0)) :
    Tendsto (fun n => normL2SqN (x n-z)) l (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) (hx.mono fun _ h =>
    nx_normL2SqN_le_H11 (h.sub hz)) hl

private theorem limit_vector {α : Type*} {l : Filter α} (x : α → X) (z : X)
    (h : Tendsto (fun n => normL2SqN ((x n : Wf N D)- (z : Wf N D))) l (𝓝 0)) : Tendsto x l (𝓝 z) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have eqn n : normL2SqN ((x n : Wf N D)- (z : Wf N D)) = ‖x n-z‖^2 := (vector_norm (x n - z)).symm
  simpa only [eqn,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

variable [NeZero N]

private theorem pot_limit (hD : D ≤ 3) {α : Type*} {l : Filter α}
    (w : α → Fn D) (x : α → Wf N D) (u : Fn D) (z : Wf N D) {B : ℝ}
    (hu : MemL2 u) (hz : MemHsN 2 z) (hz' : NxH11 z)
    (hb : ∀ᶠ n in l, MemL2 (w n) ∧ MemHsN 2 (x n) ∧ NxH11 (x n) ∧ normHsSqN 2 (x n) ≤ B)
    (h₁ : Tendsto (fun n => normL2Sq (w n-u)) l (𝓝 0))
    (h₂ : Tendsto (fun n => normH11Sq (x n-z)) l (𝓝 0)) :
    Tendsto (fun n => asVector (potAct (w n) (x n))) l (𝓝 (asVector (potAct u z))) := by
  obtain ⟨C,hC,h⟩ := nx_potAct_L2 (N := N) hD
  obtain ⟨C',_,h'⟩ := spectral_potAct_h11 (N := N) hD
  apply limit_vector
  have lim := (((h₁.const_mul C).mul_const B).const_mul 2).add ((h₂.const_mul (C' * normL2Sq u)).const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _ => ne_normL2SqN_nonneg _) _ (by simpa using lim)
  filter_upwards [hb] with n hn
  obtain ⟨hwn,hxn,h11,hB⟩ := hn
  rw [asVector_eq (h _ _ hwn hxn).1,asVector_eq (h _ _ hu hz).1]
  have a := h (w n-u) (x n) (qb_memL2_sub hwn hu) hxn
  have e := h' u (x n-z) hu (ne_memHsN_sub hxn hz) (h11.sub hz')
  have b := h u (x n-z) hu (ne_memHsN_sub hxn hz)
  have hdiff : potAct (w n) (x n) - potAct u z = potAct (w n-u) (x n) + potAct u (x n-z) := by
    rw [ne_potAct_sub_left hwn hu hxn.memL2N,potAct_sub hu hxn.memL2N hz.memL2N]; abel
  rw [hdiff]
  exact (normL2SqN_add_le a.1 b.1).trans (add_le_add (mul_le_mul_of_nonneg_left
    (a.2.trans (mul_le_mul_of_nonneg_left hB (mul_nonneg hC (nx_normL2Sq_nonneg _)))) (by norm_num))
    (mul_le_mul_of_nonneg_left e (by norm_num)))

/-- Lift the state, true Hamiltonian image and multiplication term into the full
many-body Hilbert space on the time interval before the regularity upgrade. -/
theorem planeWave_ambient_curves (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {T B : ℝ} (hT : 0 ≤ T) (W : ℝ → Fn D) (x : ℝ → Wf N D)
    (hw : ∀ t ∈ Icc 0 T, MemL2 (W t)) (hx : ∀ t ∈ Icc 0 T, MemHsN 2 (x t) ∧
      NxH11 (x t) ∧ normHsSqN 2 (x t) ≤ B)
    (hcw : ∀ t ∈ Icc 0 T, Tendsto (fun s => normL2Sq (W s-W t)) (𝓝[Icc 0 T] t) (𝓝 0))
    (hcx : ∀ t ∈ Icc 0 T, Tendsto (fun s => normH11Sq (x s-x t)) (𝓝[Icc 0 T] t) (𝓝 0)) :
    ∃ z H F : ℝ → X, (∀ t ∈ Icc 0 T, ⇑(z t) = x t ∧ ⇑(H t) = hamAct v 0 (x t) ∧
      ⇑(F t) = potAct (W t) (x t)) ∧ ContinuousOn z (Icc 0 T) ∧ ContinuousOn F (Icc 0 T) ∧
      IntervalIntegrable H volume 0 T := by
  classical
  obtain ⟨C,hC,h⟩ := nx_ham_sub_L2 (N := N) hD hv
  obtain ⟨A,_,hP⟩ := nx_potAct_L2 (N := N) hD
  let z t := asVector (x t)
  let H t := asVector (hamAct v 0 (x t))
  let F t := asVector (potAct (W t) (x t))
  have zeroHam : hamAct v 0 (0 : Wf N D) = 0 := by
    funext p
    simp [hamAct,kinAct,veeAct,potAct]
  have hin (t : ℝ) : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Icc 0 T := self_mem_nhdsWithin
  have hh t (ht : t ∈ Icc 0 T) : MemL2N (hamAct v 0 (x t)) ∧ normL2SqN (hamAct v 0 (x t)) ≤ C*B := by
    have hh := h 0 0 (x t) 0 (by simp [MemL2]) (by simp [MemL2]) (hx t ht).1 (by simp [MemHsN])
    simpa only [zeroHam,sub_zero] using
      And.intro hh.1 (hh.2.trans (show _ ≤ C*B by simpa [normL2Sq] using mul_le_mul_of_nonneg_left (hx t ht).2.2 hC))
  have spec t (ht : t ∈ Icc 0 T) : ⇑(z t) = x t ∧ ⇑(H t) = hamAct v 0 (x t) ∧ ⇑(F t) = potAct (W t) (x t) :=
    ⟨asVector_eq (hx t ht).1.memL2N,asVector_eq (hh t ht).1,asVector_eq (hP _ _ (hw t ht) (hx t ht).1).1⟩
  have lx t (ht : t ∈ Icc 0 T) := planeWave_l2_of_h11 x (x t)
    ((hin t).mono fun s hs => (hx s hs).2.1) (hx t ht).2.1 (hcx t ht)
  refine ⟨z,H,F,spec,fun t ht => ?_,fun t ht => ?_,?_⟩
  · apply limit_vector
    exact (lx t ht).congr' ((hin t).mono fun s hs => congrArg normL2SqN (congrArg₂ (· - ·) (spec s hs).1.symm (spec t ht).1.symm))
  · exact pot_limit hD W x _ _ (hw t ht) (hx t ht).1 (hx t ht).2.1
      ((hin t).mono fun s hs => ⟨hw s hs,hx s hs⟩) (hcw t ht) (hcx t ht)
  · have hcH p : ContinuousOn (fun t => H t p) (Icc 0 T) := by
      intro t ht
      have h0 : MemL2 (0 : Fn D) := by simp [MemL2]
      have lim := planeWave_hamiltonian_mode_limit hv (fun _ : ℝ => 0) x 0 (x t) p h0 (hx t ht).1.memL2N
        ((hin t).mono fun s hs => ⟨h0,(hx s hs).1.memL2N,(ne_normL2SqN_le_H2 (hx s hs).1).trans (hx s hs).2.2⟩)
        (by simpa [normL2Sq] using (tendsto_const_nhds (x := (0 : ℝ)))) (lx t ht)
      rw [← (spec t ht).2.1] at lim
      exact lim.congr' ((hin t).mono fun s hs => (congrFun (spec s hs).2.1 p).symm)
    have hm : AEStronglyMeasurable H (volume.restrict (Icc 0 T)) := by
      apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin N → Mom D)))
        (f := fun s t => ∑ p ∈ s, lp.single 2 p (H t p))
      · intro s
        exact Finset.aestronglyMeasurable_fun_sum s fun p _ => (lp.isometry_single (p := 2) p).continuous.comp_aestronglyMeasurable
          ((hcH p).aestronglyMeasurable measurableSet_Icc)
      · exact Eventually.of_forall fun t => lp.hasSum_single (by norm_num) (H t)
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    apply Integrable.mono' (g := fun _ => √(C*B)) (integrableOn_const isCompact_Icc.measure_lt_top.ne) hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply Real.le_sqrt_of_sq_le
    rw [vector_norm,(spec t ht).2.1]
    exact (hh t ht).2

end DFT.Continuum.Torus.TimeDependent.Density
