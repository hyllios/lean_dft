/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.TransportRadial

/-! # Separating the pair almost surely by a common scalar coordinate -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

/-- A common coordinate with Lipschitz constant at most one in Euclidean distance. -/
structure Axis (d : ℕ) where
  f : Site d →L[ℝ] ℝ
  ne : f ≠ 0
  bound : ∀ x y, |f x - f y| ≤ radius (x - y)

private def dot (w : Site d) : Site d →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousLinearMap.proj i

private lemma dot_eq (w x : Site d) : dot w x = ∑ i, w i * x i := by
  simp [dot]

private lemma dot_ne {w : Site d} (h : w ≠ 0) : dot w ≠ 0 := by
  intro he
  apply h
  funext i
  have hh := DFunLike.congr_fun he (Pi.single i (1 : ℝ))
  simpa [dot_eq, Pi.single_apply, mul_ite] using hh

private lemma generic (f : Site d →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume f.toLinearMap.ker (fun h ↦ hf
    (by ext x; exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x))

theorem axis (p : Plan ρ) : ∃ a : Axis d, ∀ᵐ z ∂p.law, a.f (z 0) ≠ a.f (z 1) := by
  let _ := p.prob
  have hh : ∀ᵐ w : Site d ∂volume, ∀ᵐ z ∂p.law, dot w (z 0) ≠ dot w (z 1) := by
    refine (Measure.ae_ae_comm ?_).mpr ?_
    · simp only [dot_eq, ne_eq]
      exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    filter_upwards [p.distinct] with z hz
    filter_upwards [generic _ (dot_ne (sub_ne_zero.mpr hz))] with w hw
    have e (x : Site d) : dot w x = dot x w := by simp [dot_eq, mul_comm]
    rw [e, e (z 1), Ne, ← sub_eq_zero]
    simpa [dot_eq, sub_mul, sum_sub_distrib] using hw
  obtain ⟨w, hw⟩ := hh.exists
  let g := dot w
  have hg : g ≠ 0 := by
    obtain ⟨z, hz⟩ := hw.exists
    intro he
    exact hz (by change g _ = g _; rw [he]; rfl)
  have hn := norm_pos_iff.mpr hg
  refine ⟨⟨‖g‖⁻¹ • g, smul_ne_zero (inv_ne_zero hn.ne') hg, ?_⟩, ?_⟩
  swap
  · filter_upwards [hw] with z hz
    exact fun e ↦ hz (mul_left_cancel₀ (inv_ne_zero hn.ne') e)
  intro x y
  rw [← map_sub, smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_norm, ← Real.norm_eq_abs, inv_mul_le_iff₀ hn]
  exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) i) hn.le)


/-- Marginal measure written using the given amplitude. -/
def marginal (φ : Site d → ℝ) : Measure (Site d) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (φ x ^ 2)

theorem marginal_apply (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) : HalfLaw ρ (marginal φ) := by
  intro s hs
  have hi : Integrable (fun x ↦ φ x ^ 2) := (hc.pow 2).integrable_of_hasCompactSupport
    (by simpa only [sq] using (show HasCompactSupport (φ * φ) from hk.mul_right))
  rw [marginal, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
    hi.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp [hρ]

theorem coord (p : Plan ρ) (h : HalfLaw ρ (marginal φ)) (i : Fin 2) :
    MeasurePreserving (fun z ↦ z i) p.law (marginal φ) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, h s hs]
  exact p.marginal i s hs

theorem prob (p : Plan ρ) (h : HalfLaw ρ (marginal φ)) :
    IsProbabilityMeasure (marginal φ) := by
  let _ := p.prob
  constructor
  rw [← (coord p h 0).map_eq, Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ]
  simp

theorem Axis.diff (a : Axis d) (φ : Site d → ℝ) (y : Site d) :
    ∀ᵐ x ∂marginal φ, a.f x ≠ a.f y := by
  refine Eventually.filter_mono (Measure.AbsolutelyContinuous.ae_le
    (withDensity_absolutelyContinuous _ _)) ?_
  filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae
    (generic _ a.ne)] with x hx
  simpa [map_sub, sub_ne_zero] using hx

/-- A shrinking exceptional set where two continuous observations nearly agree. -/
theorem thin {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (hne : ∀ᵐ x ∂μ, f x ≠ g x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ μ.real {x | |f x - g x| ≤ r} < ε := by
  let S := fun r : ℝ ↦ {x | |f x - g x| ≤ r}
  have ht := tendsto_measure_biInter_gt (a := 0) (μ := μ) (s := S)
    (fun _ _ ↦ (measurableSet_le
      (continuous_abs.measurable.comp (hf.sub hg)) measurable_const).nullMeasurableSet)
    (fun _ _ _ hij _ hx ↦ le_trans hx hij) ⟨1, one_pos, measure_ne_top _ _⟩
  have hz : μ (⋂ r, ⋂ (_ : r > 0), S r) = 0 := by
    rw [ae_iff] at hne
    refine measure_mono_null ?_ hne
    intro x hx hne'
    have hp := abs_pos.mpr (sub_ne_zero.mpr hne')
    have h : |f x - g x| ≤ |f x - g x| / 2 :=
      mem_iInter.mp (mem_iInter.mp hx _) (half_pos hp)
    linarith
  rw [hz] at ht
  have hv := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp.and
    (hv.eventually (gt_mem_nhds (by simpa using he : ENNReal.toReal 0 < ε)))).exists

theorem Axis.slabs (a : Axis d) (φ : Site d → ℝ) [IsFiniteMeasure (marginal φ)] :
    ∃ r : ℝ, 0 < r ∧ ∀ y, (marginal φ).real {x | |a.f x - a.f y| ≤ 2 * r} < 1 / 2 := by
  let μ := marginal φ
  have hd : ∀ᵐ z ∂μ.prod μ, a.f z.1 ≠ a.f z.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (a.f.continuous.measurable.comp measurable_fst)
        (a.f.continuous.measurable.comp measurable_snd)).compl).2
    exact ae_of_all _ fun x ↦ (a.diff φ x).mono fun _ h ↦ h.symm
  obtain ⟨r, hr, h⟩ := thin (a.f.continuous.measurable.comp measurable_fst)
    (a.f.continuous.measurable.comp measurable_snd) hd (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨r / 4, by positivity, fun y ↦ ?_⟩
  let S := {x | |a.f x - a.f y| ≤ 2 * (r / 4)}
  have sub : S ×ˢ S ⊆ {z : Site d × Site d | |a.f z.1 - a.f z.2| ≤ r} := by
    intro z hz
    exact (abs_sub_le _ (a.f y) _).trans (by
      rw [abs_sub_comm (a.f y)]
      linarith [(show |a.f z.1 - a.f y| ≤ 2 * (r / 4) from hz.1),
        (show |a.f z.2 - a.f y| ≤ 2 * (r / 4) from hz.2)])
  have ht : (μ.prod μ).real (S ×ˢ S) < 1 / 4 := (measureReal_mono sub).trans_lt h
  rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul] at ht
  change (μ S).toReal < 1 / 2
  nlinarith

end
end DFT.Continuum.General.Scaling.Recovery
