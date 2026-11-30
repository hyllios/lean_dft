/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingFlowData

/-!
# Variations of the laboratory data in the moving frame

The right hand side involves three derivatives of the density and the laboratory
time derivative of the current. Comparing two coordinate shifts in L² costs one
further spatial derivative. At fixed shift, time continuity follows in the same
metric from the original Sobolev histories.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Set Filter Topology

/-- The data norms that enter differences of the force and the penalty. -/
structure Inputs.Difference (u v : Inputs) (e : ℝ) : Prop where
  density : (∑' k, ‖(u.n-v.n) k‖)^2 ≤ e
  third : normL2Sq (dx (dx (dx u.n)) - dx (dx (dx v.n))) ≤ e
  acceleration : normL2Sq (u.Jt-v.Jt) ≤ e
  currentGrad : normL2Sq (dx u.J - dx v.J) ≤ e
  densityGrad : normL2Sq (dx u.n - dx v.n) ≤ e

theorem Inputs.Difference.mono {u v : Inputs} {e f : ℝ} (h : u.Difference v e) (hf : e ≤ f) :
    u.Difference v f :=
  ⟨h.density.trans hf, h.third.trans hf, h.acceleration.trans hf, h.currentGrad.trans hf,
    h.densityGrad.trans hf⟩

theorem dx_translate (s : ℝ) (f : Fn 1) : dx (translateField s f) = translateField s (dx f) := by
  funext k
  simp only [dx, translateField]
  ring

theorem dx_sub (f g : Fn 1) : dx (f-g) = dx f - dx g := by
  funext k
  simp only [dx, Pi.sub_apply, mul_sub]

theorem translate_sub (s : ℝ) (f g : Fn 1) :
    translateField s (f-g) = translateField s f - translateField s g := by
  funext k
  simp only [translateField, Pi.sub_apply, mul_sub]

theorem Inputs.Regular.gradients {u : Inputs} {c B : ℝ} (hu : u.Regular c B) :
    (MemHs 1 (dx (dx (dx u.n))) ∧ normHsSq 1 (dx (dx (dx u.n))) ≤ 8*B) ∧
    (MemHs 1 (dx u.J) ∧ normHsSq 1 (dx u.J) ≤ 4*B) ∧
    (MemHs 1 (dx u.n) ∧ normHsSq 1 (dx u.n) ≤ 4*B) := by
  have h3 := dx_bound 3 hu.n_hs
  have h2 := dx_bound 2 h3.1
  have h1 := dx_bound 1 h2.1
  have j := dx_bound 1 (memHs_mono (show 2 ≤ 3 by decide) hu.j_hs)
  have n := dx_bound 1 (memHs_mono (show 2 ≤ 4 by decide) hu.n_hs)
  refine ⟨⟨h1.1, ?_⟩, ⟨j.1, ?_⟩, n.1, ?_⟩
  · linarith [h1.2, h2.2, h3.2, hu.n_bound]
  · linarith [j.2, du_normHsSq_le_of_le (show 2 ≤ 3 by decide) hu.j_hs, hu.j_bound]
  · linarith [n.2, du_normHsSq_le_of_le (show 2 ≤ 4 by decide) hu.n_hs, hu.n_bound]

/-- Uniform squared Lipschitz estimate in the displacement using the physical data bounds. -/
theorem inputs_shift_difference {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {u : Inputs} {c : ℝ}, u.Regular c B → ∀ s t : ℝ,
      (u.translate s).Difference (u.translate t) (C * (s-t)^2) := by
  obtain ⟨K, hK, density⟩ := ke_l1_le_H4 (D := 1) (by decide)
  refine ⟨(K+8)*B, by positivity, ?_⟩
  intro u c hu s t
  obtain ⟨n3, j, n⟩ := hu.gradients
  have hb : 8*B ≤ (K+8)*B := by nlinarith [mul_nonneg hK hB]
  have shift {f : Fn 1} (hf : MemHs 1 f) (h : normHsSq 1 f ≤ 8*B) :
      normL2Sq (translateField s f - translateField t f) ≤ ((K+8)*B)*(s-t)^2 :=
    (translateField_L2_displacement s t hf).trans
      ((mul_le_mul_of_nonneg_left (h.trans hb) (sq_nonneg _)).trans_eq (mul_comm ..))
  constructor
  · have p := pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _))
      (translateField_l1_displacement s t hu.n_hs) 2
    rw [mul_pow, sq_abs] at p
    have z := (density _ hu.n_hs).2.trans (mul_le_mul_of_nonneg_left hu.n_bound hK)
    exact p.trans ((mul_le_mul_of_nonneg_left (z.trans (by nlinarith)) (sq_nonneg _)).trans_eq
      (mul_comm ..))
  · simpa only [Inputs.translate, dx_translate] using shift n3.1 n3.2
  · exact shift hu.jt_hs (by linarith [hu.jt_bound])
  · simpa only [Inputs.translate, dx_translate] using shift j.1 (by linarith [j.2])
  · simpa only [Inputs.translate, dx_translate] using shift n.1 (by linarith [n.2])

/-- At one displacement the same comparison uses only differences of the original histories. -/
theorem inputs_time_difference :
    ∃ C ≥ 0, ∀ (u v : Inputs) {c B : ℝ}, u.Regular c B → v.Regular c B → ∀ s : ℝ,
      (u.translate s).Difference (v.translate s)
        (C * (normHsSq 4 (u.n-v.n) + normHsSq 3 (u.J-v.J) + normHsSq 1 (u.Jt-v.Jt))) := by
  obtain ⟨K, hK, density⟩ := du_l1_le_H2 (D := 1) (by decide)
  refine ⟨2*K+8, by positivity, ?_⟩
  intro u v c B hu hv s
  let A := normHsSq 4 (u.n-v.n)
  let D := normHsSq 3 (u.J-v.J)
  let H := normHsSq 1 (u.Jt-v.Jt)
  have pa : 0 ≤ A := nx_normHsSq_nonneg 4 _
  have pd : 0 ≤ D := nx_normHsSq_nonneg 3 _
  have ph : 0 ≤ H := nx_normHsSq_nonneg 1 _
  have hn := hu.n_hs.sub hv.n_hs
  have hj := hu.j_hs.sub hv.j_hs
  have ht := hu.jt_hs.sub hv.jt_hs
  have h3 := dx_bound 3 hn
  have h2 := dx_bound 2 h3.1
  have h1 := dx_bound 1 h2.1
  have jj := dx_bound 1 (memHs_mono (show 2 ≤ 3 by decide) hj)
  have nn := dx_bound 1 (memHs_mono (show 2 ≤ 4 by decide) hn)
  have bd : 8*(A+D+H) ≤ (2*K+8)*(A+D+H) := by
    nlinarith [mul_nonneg hK (add_nonneg (add_nonneg pa pd) ph)]
  have tr (f : Fn 1) (hf : MemHs 1 f) :
      normL2Sq (translateField s f) ≤ normHsSq 1 f :=
    (nx_normL2Sq_le_H1 ((translateField_sobolev 1 s f).1.mpr hf)).trans_eq
      (translateField_sobolev 1 s f).2
  constructor
  · let f := translateField s (u.n-v.n)
    have h := (density f ((translateField_sobolev 2 s _).1.mpr (memHs_mono (by decide) hn))).2
    rw [(translateField_sobolev 2 s _).2] at h
    change (∑' k, ‖(translateField s u.n - translateField s v.n) k‖)^2 ≤ _
    rw [← translate_sub]
    have q := du_normHsSq_le_of_le (show 2 ≤ 4 by decide) hn
    apply h.trans
    change K * _ ≤ (2*K+8)*(A+D+H)
    change _ ≤ 2*A at q
    nlinarith only [mul_le_mul_of_nonneg_left q hK, pa, pd, ph, mul_nonneg hK pd, mul_nonneg hK ph]
  · simp only [Inputs.translate, dx_translate, ← translate_sub, ← dx_sub]
    apply (tr _ h1.1).trans
    apply le_trans _ bd
    dsimp only [A, D, H] at *
    linarith [h1.2, h2.2, h3.2]
  · change normL2Sq (translateField s u.Jt - translateField s v.Jt) ≤ _
    rw [← translate_sub]
    exact (tr _ ht).trans ((show H ≤ 8*(A+D+H) by linarith).trans bd)
  · simp only [Inputs.translate, dx_translate, ← translate_sub, ← dx_sub]
    apply (tr _ jj.1).trans
    apply le_trans _ bd
    dsimp only [A, D, H] at *
    linarith [jj.2, du_normHsSq_le_of_le (show 2 ≤ 3 by decide) hj]
  · simp only [Inputs.translate, dx_translate, ← translate_sub, ← dx_sub]
    apply (tr _ nn.1).trans
    apply le_trans _ bd
    dsimp only [A, D, H] at *
    linarith [nn.2, du_normHsSq_le_of_le (show 2 ≤ 4 by decide) hn]

end DFT.Continuum.Torus.TDDFT.RingCurrent
