/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.KohnSham.Basic
import DFT.Continuum.Line.KohnSham.Prim
import ForMathlib.Topology.Baire.NowhereDense

/-!
# Second differences of densities and tents

The tools for the Baire-category arguments of `Line/KohnSham/Meagre`, `Line/KohnSham/MeagreC1` and
`Line/MeasurePotential/{Meagre,MeagreN}`.

* `D2`: the second difference `F(t + h) - 2 F(t) + F(t - h)`; `continuous_prim_at`.
* `sq_prim_sub_le`, `integral_sq_le_mu1`: Cauchy–Schwarz for the primitive.
* `tentF` and its lemmas; `exists_tent_L2`, `exists_tent_L2'`: the tent as a primitive.
* `D2_perturb`: the second difference at the apex of a tent added to a density.
* `D2Set ω h₀`: densities with second differences at most `ω h` for `h ≤ h₀`, closed
  (`isClosed_D2Set`); **`exists_not_D2Set`**, `isNowhereDense_D2Set`: empty interior in `SN n` as
  soon as `ω(h) = o(√h)` (`tendsto_mul_rpow_div_sqrt` covers `ω(h) = L hᵖ`, `p > 1/2`).
* `prim_sq_eq_of_profile`: a density with a continuous profile `K` has `(prim x)² = K`.
-/

namespace DFT.Continuum.Line

open MeasureTheory Set Box SturmLiouville Real Filter Topology

/-- The second difference `F(t + h) - 2 F(t) + F(t - h)`. -/
def D2 (F : ℝ → ℝ) (t h : ℝ) : ℝ := F (t + h) - 2 * F t + F (t - h)

/-! ### Continuity of the primitive -/

lemma continuous_prim_at {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Continuous fun f : L2I => prim f s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f f' => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact abs_prim_sub_le f f' hs).continuous

/-! ### Cauchy–Schwarz for the primitive -/

lemma sq_prim_sub_le (f : L2I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (prim f b - prim f a) ^ 2 ≤ (b - a) * ∫ s in a..b, (f : ℝ → ℝ) s ^ 2 := by
  have hii : ∀ {k : ℝ → ℝ}, Integrable k vol01 → IntervalIntegrable k volume a b := fun hk =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      ((show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from hk).mono_set (Ioo_subset_Ioo ha hb))
  have e : prim f b - prim f a = ∫ s in a..b, (f : ℝ → ℝ) s :=
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_mu1 (integrable_L2I f) ⟨le_trans ha hab, hb⟩)
      (intervalIntegrable_of_mu1 (integrable_L2I f) ⟨ha, hab.trans hb⟩)
  rw [e]
  set I := ∫ s in a..b, (f : ℝ → ℝ) s
  set J := ∫ s in a..b, (f : ℝ → ℝ) s ^ 2
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp [I]
  · have hpos : 0 < b - a := sub_pos.2 h
    set m := I / (b - a)
    have h0 : 0 ≤ ∫ s in a..b, ((f : ℝ → ℝ) s - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg _)
    have i1 : IntervalIntegrable (fun s => (f : ℝ → ℝ) s ^ 2 - 2 * m * (f : ℝ → ℝ) s) volume a b :=
      (hii (integrable_sq_L2I f)).sub ((hii (integrable_L2I f)).const_mul _)
    have hexp : ∫ s in a..b, ((f : ℝ → ℝ) s - m) ^ 2 = J - 2 * m * I + m ^ 2 * (b - a) := by
      have : (fun s => ((f : ℝ → ℝ) s - m) ^ 2) =
          fun s => ((f : ℝ → ℝ) s ^ 2 - 2 * m * (f : ℝ → ℝ) s) + m ^ 2 := by
        funext s; ring
      rw [this, intervalIntegral.integral_add i1 intervalIntegrable_const,
        intervalIntegral.integral_sub (hii (integrable_sq_L2I f))
          ((hii (integrable_L2I f)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have e2 : J - 2 * m * I + m ^ 2 * (b - a) = J - I ^ 2 / (b - a) := by
      simp only [m]; field_simp; ring
    rw [hexp, e2] at h0
    have h3 : I ^ 2 / (b - a) ≤ J := by linarith
    rw [div_le_iff₀ hpos] at h3
    linarith

/-! ### Tents -/

/-- The tent of height `1` and half-width `w` centred at `t₀`. -/
noncomputable def tentF (t0 w t : ℝ) : ℝ := max 0 (1 - |t - t0| / w)

lemma tentF_nonneg (t0 w t : ℝ) : 0 ≤ tentF t0 w t := le_max_left _ _

lemma tentF_le_one {t0 w t : ℝ} (hw : 0 < w) : tentF t0 w t ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ |t - t0| / w := by positivity
                         linarith)

lemma lipschitz_tent {t0 w : ℝ} (hw : 0 < w) :
    LipschitzWith ⟨1 / w, by positivity⟩ (tentF t0 w) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [tentF, Real.dist_eq]
    calc |max 0 (1 - |x - t0| / w) - max 0 (1 - |y - t0| / w)|
        ≤ |(1 - |x - t0| / w) - (1 - |y - t0| / w)| := by
          rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
      _ = |(|y - t0| - |x - t0|)| / w := by
          rw [show (1 - |x - t0| / w) - (1 - |y - t0| / w) = (|y - t0| - |x - t0|) / w by ring,
            abs_div, abs_of_pos hw]
      _ ≤ |x - y| / w := by
          refine div_le_div_of_nonneg_right ?_ hw.le
          have := abs_abs_sub_abs_le_abs_sub (y - t0) (x - t0)
          rw [show y - t0 - (x - t0) = y - x by ring] at this
          rw [abs_sub_comm x y]; exact this
      _ = 1 / w * |x - y| := by ring

lemma tent_center (t0 w : ℝ) : tentF t0 w t0 = 1 := by
  simp [tentF]

lemma tent_side {t0 w h : ℝ} (hw : 0 < w) (h0 : 0 ≤ h) (hhw : h ≤ w) :
    tentF t0 w (t0 + h) = 1 - h / w ∧ tentF t0 w (t0 - h) = 1 - h / w := by
  have hle : h / w ≤ 1 := by rw [div_le_one hw]; exact hhw
  constructor
  · simp only [tentF, add_sub_cancel_left, abs_of_nonneg h0]
    exact max_eq_right (by linarith)
  · simp only [tentF, sub_sub_cancel_left, abs_neg, abs_of_nonneg h0]
    exact max_eq_right (by linarith)

lemma tent_far {t0 w t : ℝ} (hw : 0 < w) (ht : w ≤ |t - t0|) : tentF t0 w t = 0 := by
  simp only [tentF]
  refine max_eq_left ?_
  have : 1 ≤ |t - t0| / w := by rw [le_div_iff₀ hw, one_mul]; exact ht
  linarith

/-- The tent as the primitive of an `L²` function. -/
lemma exists_tent_L2 {t0 w : ℝ} (hw : 0 < w) (hw0 : w ≤ t0) (hw1 : w ≤ 1 - t0) :
    ∃ q : L2I, prim q 1 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, prim q t = tentF t0 w t := by
  have hl := lipschitz_tent (t0 := t0) hw
  have hb : ∀ t, ‖deriv (tentF t0 w) t‖ ≤ 1 / w := fun t => norm_deriv_le_of_lipschitz hl
  have hm : MemLp (deriv (tentF t0 w)) 2 vol01 :=
    MemLp.of_bound (measurable_deriv _).aestronglyMeasurable (1 / w) (ae_of_all _ hb)
  set q : L2I := hm.toLp _
  have h0 : tentF t0 w 0 = 0 := by
    refine tent_far hw ?_
    rw [zero_sub, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < t0)]
    exact hw0
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, prim q t = tentF t0 w t := fun t ht => by
    rw [prim, integral_congr_mu1 (MemLp.coeFn_toLp hm) ht,
      (hl.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      h0, sub_zero]
  refine ⟨q, ?_, hp⟩
  rw [hp 1 ⟨zero_le_one, le_rfl⟩]
  exact tent_far hw (by rw [abs_of_pos (by linarith)]; exact hw1)

/-! ### The perturbation estimate -/

/-- **The second difference at the apex of a tent.** For `y = λ (x + δ q)`, `q` the derivative of a
tent of width `w` at `t₀`, `λ² ≥ 1/2`, and `|Δ²_h ρ_x(t₀)| ≤ E₀`:
`|Δ²_h ρ_y(t₀)| ≥ (4δ g(t₀) h / w - E₀ - |δ| (E₀ + 2h ∫_{t₀-h}^{t₀+h} g'²) / |g(t₀)|) / 2`. -/
theorem D2_perturb {x q : L2I} {t0 w δ lam h E0 : ℝ} (hw : 0 < w) (hh0 : 0 < h) (hhw : h ≤ w)
    (ht1 : 0 ≤ t0 - h) (ht2 : t0 + h ≤ 1)
    (hqp : ∀ t ∈ Icc (0 : ℝ) 1, prim q t = tentF t0 w t) (hg0 : prim x t0 ≠ 0)
    (hlam : 1 / 2 ≤ lam ^ 2)
    (hD : |D2 (fun s => prim x s ^ 2) t0 h| ≤ E0) :
    (4 * (δ * prim x t0) / w * h - E0 -
        |δ| * (E0 + 2 * (h * ∫ s in (t0 - h)..(t0 + h), (x : ℝ → ℝ) s ^ 2)) / |prim x t0|) / 2
      ≤ |D2 (fun s => prim (lam • (x + δ • q)) s ^ 2) t0 h| := by
  set g := prim x
  set γ := g t0
  have hγabs : 0 < |γ| := abs_pos.2 hg0
  have m1 : t0 + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, ht2⟩
  have m2 : t0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m3 : t0 - h ∈ Icc (0 : ℝ) 1 := ⟨ht1, by linarith⟩
  have hyp : ∀ t ∈ Icc (0 : ℝ) 1, prim (lam • (x + δ • q)) t = lam * (g t + δ * tentF t0 w t) :=
    fun t ht => by rw [prim_smul _ _ ht, prim_add _ _ ht, prim_smul _ _ ht, hqp t ht]
  obtain ⟨tp, tm⟩ := tent_side (t0 := t0) hw hh0.le hhw
  simp only [D2]
  rw [hyp _ m1, hyp _ m2, hyp _ m3, tp, tm, tent_center t0 w]
  simp only [D2] at hD
  set P := g (t0 + h)
  set R := g (t0 - h)
  set a := 1 - h / w
  have ha0 : 0 ≤ a := by simp only [a]; rw [sub_nonneg, div_le_one hw]; exact hhw
  have ha1 : a ≤ 1 := by
    simp only [a]; have : 0 ≤ h / w := by positivity
    linarith
  have h1a : 1 - a = h / w := by simp only [a]; ring
  set S := ∫ s in (t0 - h)..(t0 + h), (x : ℝ → ℝ) s ^ 2
  have hii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (fun s => (x : ℝ → ℝ) s ^ 2) volume u v := fun hu huv hv =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).2
      ((show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from integrable_sq_L2I x).mono_set
        (Ioo_subset_Ioo hu hv))
  have hsplit : S = (∫ s in (t0 - h)..t0, (x : ℝ → ℝ) s ^ 2) +
      ∫ s in t0..(t0 + h), (x : ℝ → ℝ) s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (hii ht1 (by linarith) m2.2)
      (hii m2.1 (by linarith) ht2)).symm
  have hnn1 : 0 ≤ ∫ s in (t0 - h)..t0, (x : ℝ → ℝ) s ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ s in t0..(t0 + h), (x : ℝ → ℝ) s ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => sq_nonneg _
  have hdP : (P - γ) ^ 2 ≤ h * S := by
    have := sq_prim_sub_le x m2.1 (by linarith : t0 ≤ t0 + h) ht2
    rw [show t0 + h - t0 = h by ring] at this
    exact this.trans (by gcongr; linarith)
  have hdR : (R - γ) ^ 2 ≤ h * S := by
    have := sq_prim_sub_le x ht1 (by linarith : t0 - h ≤ t0) m2.2
    rw [show t0 - (t0 - h) = h by ring] at this
    calc (R - γ) ^ 2 = (γ - R) ^ 2 := by ring
      _ ≤ _ := this
      _ ≤ h * S := by gcongr; linarith
  set T := (P + δ * a) ^ 2 - 2 * (γ + δ * 1) ^ 2 + (R + δ * a) ^ 2
  have hid : 2 * γ * ((P - γ) + (R - γ)) =
      (P ^ 2 - 2 * γ ^ 2 + R ^ 2) - (P - γ) ^ 2 - (R - γ) ^ 2 := by ring
  have hcross : |2 * δ * a * ((P - γ) + (R - γ))| ≤ |δ| * (E0 + 2 * (h * S)) / |γ| := by
    rw [le_div_iff₀ hγabs]
    have e3 : |2 * δ * a * ((P - γ) + (R - γ))| * |γ| =
        |δ| * a * |2 * γ * ((P - γ) + (R - γ))| := by
      simp only [abs_mul, abs_of_nonneg ha0]; ring
    rw [e3, hid]
    have hb : |(P ^ 2 - 2 * γ ^ 2 + R ^ 2) - (P - γ) ^ 2 - (R - γ) ^ 2| ≤ E0 + 2 * (h * S) := by
      have := abs_sub (P ^ 2 - 2 * γ ^ 2 + R ^ 2 - (P - γ) ^ 2) ((R - γ) ^ 2)
      have := abs_sub (P ^ 2 - 2 * γ ^ 2 + R ^ 2) ((P - γ) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (P - γ))] at this
      have := abs_of_nonneg (sq_nonneg (R - γ))
      linarith
    calc |δ| * a * |P ^ 2 - 2 * γ ^ 2 + R ^ 2 - (P - γ) ^ 2 - (R - γ) ^ 2|
        ≤ |δ| * 1 * (E0 + 2 * (h * S)) := by gcongr
      _ = _ := by ring
  have hT : -T ≥ 4 * (δ * γ) / w * h - E0 - |δ| * (E0 + 2 * (h * S)) / |γ| := by
    have e4 : -T = -(P ^ 2 - 2 * γ ^ 2 + R ^ 2) + 4 * (δ * γ) * (1 - a)
        - 2 * δ * a * ((P - γ) + (R - γ)) + 2 * δ ^ 2 * (1 - a ^ 2) := by
      simp only [T]; ring
    have hA' : 4 * (δ * γ) * (1 - a) = 4 * (δ * γ) / w * h := by
      rw [h1a]; field_simp
    have h5 : 0 ≤ 2 * δ ^ 2 * (1 - a ^ 2) := by
      have : 0 ≤ 1 - a ^ 2 := by
        rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
        exact mul_nonneg (sub_nonneg.2 ha1) (by linarith)
      positivity
    have h6 := le_abs_self (2 * δ * a * ((P - γ) + (R - γ)))
    have h7 := le_abs_self (P ^ 2 - 2 * γ ^ 2 + R ^ 2)
    rw [e4, hA']
    linarith only [h5, h6, h7, hD, hcross]
  have hkey : (lam * (P + δ * a)) ^ 2 - 2 * (lam * (γ + δ * 1)) ^ 2 +
      (lam * (R + δ * a)) ^ 2 = lam ^ 2 * T := by simp only [T]; ring
  rw [hkey, abs_mul, abs_of_nonneg (sq_nonneg lam)]
  rcases le_or_gt 0 (-T) with hT0 | hT0
  · have h9 : 1 / 2 * -T ≤ lam ^ 2 * -T := mul_le_mul_of_nonneg_right hlam hT0
    have : -T ≤ |T| := neg_le_abs T
    have : lam ^ 2 * -T ≤ lam ^ 2 * |T| := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · have : 0 ≤ lam ^ 2 * |T| := by positivity
    linarith

/-! ### Quantitative facts about the tent -/

lemma tent_le_indicator {t0 w : ℝ} (hw : 0 < w) (t : ℝ) :
    tentF t0 w t ≤ (Icc (t0 - w) (t0 + w)).indicator 1 t := by
  by_cases ht : t ∈ Icc (t0 - w) (t0 + w)
  · rw [indicator_of_mem ht]; exact tentF_le_one hw
  · rw [indicator_of_notMem ht, tent_far hw]
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma integral_indicator_Icc_le {a b : ℝ} (hab : a ≤ b) :
    ∫ t, (Icc a b).indicator (1 : ℝ → ℝ) t ∂vol01 ≤ b - a := by
  rw [integral_indicator_one measurableSet_Icc]
  have h1 : vol01 (Icc a b) ≤ volume (Icc a b) := Measure.restrict_le_self _
  rw [Real.volume_Icc] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

lemma integral_tent_le {t0 w : ℝ} (hw : 0 < w) : ∫ t, tentF t0 w t ∂vol01 ≤ 2 * w := by
  have hc : Continuous (tentF t0 w) := (lipschitz_tent (t0 := t0) hw).continuous
  have hi : Integrable ((Icc (t0 - w) (t0 + w)).indicator (1 : ℝ → ℝ)) vol01 :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  calc ∫ t, tentF t0 w t ∂vol01 ≤ ∫ t, (Icc (t0 - w) (t0 + w)).indicator 1 t ∂vol01 :=
        integral_mono_of_nonneg (ae_of_all _ fun t => tentF_nonneg _ _ _) hi
          (ae_of_all _ fun t => tent_le_indicator hw t)
    _ ≤ t0 + w - (t0 - w) := integral_indicator_Icc_le (by linarith)
    _ = 2 * w := by ring

lemma deriv_tent_eq_zero {t0 w t : ℝ} (hw : 0 < w) (ht : w < |t - t0|) :
    deriv (tentF t0 w) t = 0 := by
  have hev : tentF t0 w =ᶠ[𝓝 t] fun _ => 0 := by
    have hU : IsOpen {s : ℝ | w < |s - t0|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    filter_upwards [hU.mem_nhds ht] with s hs
    exact tent_far hw hs.le
  rw [hev.deriv_eq, deriv_const]

/-- The tent as the primitive of an `L²` function of norm `‖q‖² ≤ 2/w`. -/
lemma exists_tent_L2' {t0 w : ℝ} (hw : 0 < w) (hw0 : w ≤ t0) (hw1 : w ≤ 1 - t0) :
    ∃ q : L2I, prim q 1 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, prim q t = tentF t0 w t) ∧
      ‖q‖ ^ 2 ≤ 2 / w := by
  have hl := lipschitz_tent (t0 := t0) hw
  have hb : ∀ t, ‖deriv (tentF t0 w) t‖ ≤ 1 / w := fun t => norm_deriv_le_of_lipschitz hl
  have hm : MemLp (deriv (tentF t0 w)) 2 vol01 :=
    MemLp.of_bound (measurable_deriv _).aestronglyMeasurable (1 / w) (ae_of_all _ hb)
  set q : L2I := hm.toLp _
  have h0 : tentF t0 w 0 = 0 := by
    refine tent_far hw ?_
    rw [zero_sub, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < t0)]
    exact hw0
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, prim q t = tentF t0 w t := fun t ht => by
    rw [prim, integral_congr_mu1 (MemLp.coeFn_toLp hm) ht,
      (hl.lipschitzOnWith (s := uIcc 0 t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      h0, sub_zero]
  refine ⟨q, ?_, hp, ?_⟩
  · rw [hp 1 ⟨zero_le_one, le_rfl⟩]
    exact tent_far hw (by rw [abs_of_pos (by linarith)]; exact hw1)
  · have hbd : ∀ t, deriv (tentF t0 w) t ^ 2 ≤
        (1 / w) ^ 2 * (Icc (t0 - w) (t0 + w)).indicator 1 t :=
      fun t => by
        by_cases ht : t ∈ Icc (t0 - w) (t0 + w)
        · rw [indicator_of_mem ht, Pi.one_apply, mul_one, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hb t) 2
        · rw [indicator_of_notMem ht, mul_zero, deriv_tent_eq_zero hw]
          · simp
          · simp only [mem_Icc, not_and_or, not_le] at ht
            rcases ht with ht | ht
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
    have hi : Integrable ((Icc (t0 - w) (t0 + w)).indicator (1 : ℝ → ℝ)) vol01 :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    rw [norm_sq_L2I]
    calc ∫ t, (q : ℝ → ℝ) t ^ 2 ∂vol01 = ∫ t, deriv (tentF t0 w) t ^ 2 ∂vol01 :=
          integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hm] with t ht; rw [ht])
      _ ≤ ∫ t, (1 / w) ^ 2 * (Icc (t0 - w) (t0 + w)).indicator 1 t ∂vol01 :=
          integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _) (hi.const_mul _)
            (ae_of_all _ hbd)
      _ ≤ (1 / w) ^ 2 * (t0 + w - (t0 - w)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_indicator_Icc_le (by linarith))
            (by positivity)
      _ = 2 / w := by field_simp; ring

lemma integral_sq_le_mu1 (x : L2I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, (x : ℝ → ℝ) s ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_L2I, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set (show IntegrableOn _ (Ioo (0 : ℝ) 1) volume from integrable_sq_L2I x)
    (ae_of_all _ fun s => sq_nonneg _) (LE.le.eventuallySubset (Ioo_subset_Ioo ha hb))

/-! ### The closed sets `D2Set ω h₀` -/

/-- Densities `ρ_f = (prim f)²` whose second differences are at most `ω h` for `0 ≤ h ≤ h₀`. -/
def D2Set (ω : ℝ → ℝ) (h₀ : ℝ) : Set L2I :=
  {f | ∀ t h : ℝ, 0 ≤ h → h ≤ h₀ → 0 ≤ t - h → t + h ≤ 1 →
    |D2 (fun s => prim f s ^ 2) t h| ≤ ω h}

lemma isClosed_D2Set (ω : ℝ → ℝ) (h₀ : ℝ) : IsClosed (D2Set ω h₀) := by
  have e : D2Set ω h₀ = ⋂ t : ℝ, ⋂ h : ℝ, {f : L2I | 0 ≤ h → h ≤ h₀ → 0 ≤ t - h →
      t + h ≤ 1 → |D2 (fun s => prim f s ^ 2) t h| ≤ ω h} := by
    ext f; simp [D2Set]
  rw [e]
  refine isClosed_iInter fun t => isClosed_iInter fun h => ?_
  by_cases hc : 0 ≤ h ∧ h ≤ h₀ ∧ 0 ≤ t - h ∧ t + h ≤ 1
  · obtain ⟨h0, hk, h1, h2⟩ := hc
    have m1 : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h2⟩
    have m2 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have m3 : t - h ∈ Icc (0 : ℝ) 1 := ⟨h1, by linarith⟩
    have e2 : {f : L2I | 0 ≤ h → h ≤ h₀ → 0 ≤ t - h → t + h ≤ 1 →
        |D2 (fun s => prim f s ^ 2) t h| ≤ ω h} =
        {f : L2I | |D2 (fun s => prim f s ^ 2) t h| ≤ ω h} := by
      ext f; exact ⟨fun H => H h0 hk h1 h2, fun H _ _ _ _ => H⟩
    rw [e2]
    refine isClosed_le ?_ continuous_const
    simp only [D2]
    exact continuous_abs.comp ((((continuous_prim_at m1).pow 2).sub
      (((continuous_prim_at m2).pow 2).const_mul 2)).add ((continuous_prim_at m3).pow 2))
  · have e2 : {f : L2I | 0 ≤ h → h ≤ h₀ → 0 ≤ t - h → t + h ≤ 1 →
        |D2 (fun s => prim f s ^ 2) t h| ≤ ω h} = univ := by
      ext f
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h0 hk h1 h2
      exact absurd ⟨h0, hk, h1, h2⟩ hc
    rw [e2]; exact isClosed_univ

/-- `L hᵖ / √h → 0` as `h → 0⁺` for `p > 1/2`. -/
lemma tendsto_mul_rpow_div_sqrt {L p : ℝ} (hp : 1 / 2 < p) :
    Tendsto (fun h => L * h ^ p / √h) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun h : ℝ => L * h ^ (p - 1 / 2)) (𝓝 0) (𝓝 (L * 0 ^ (p - 1 / 2))) :=
    ((Real.continuousAt_rpow_const 0 (p - 1 / 2) (Or.inr (by linarith))).tendsto).const_mul L
  rw [Real.zero_rpow (by linarith), mul_zero] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Real.sqrt_eq_rpow, mul_div_assoc, Real.rpow_sub hh]

/-! ### Empty interior -/

/-- **Empty interior** as soon as `ω(h) = o(√h)`: a tent of width `w` and height
`δ = √w (√m + √w)`, `m = max (ω w / √w) 0`, beats `ω(w)` at its apex and costs `O(δ/√w)` in
`L²`. -/
theorem exists_not_D2Set {n : ℕ} {ω : ℝ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hω : Tendsto (fun h => ω h / √h) (𝓝[>] 0) (𝓝 0))
    {x : L2I} (hx : x ∈ SN n) (hxB : x ∈ D2Set ω h₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ D2Set ω h₀ := by
  set g := prim x
  have hN : ∫ t, g t ^ 2 ∂vol01 = n + 1 := hx.2
  set N : ℝ := n + 1
  have hNp : 0 < N := by positivity
  obtain ⟨t0, ht0, hg0⟩ : ∃ t0 ∈ Ioo (0 : ℝ) 1, g t0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∫ t, g t ^ 2 ∂vol01 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [hcon t ht]
    linarith
  set γ := g t0
  have hγ : 0 < |γ| := abs_pos.2 hg0
  set M := ‖x‖
  set c2 := min t0 (1 - t0) / 2
  have hmin : 0 < min t0 (1 - t0) := lt_min ht0.1 (by linarith [ht0.2])
  have hc2 : 0 < c2 := by simp only [c2]; positivity
  have hc2t : c2 ≤ t0 := by simp only [c2]; linarith [min_le_left t0 (1 - t0)]
  have hc2s : c2 ≤ 1 - t0 := by simp only [c2]; linarith [min_le_right t0 (1 - t0)]
  -- the normalised perturbation `z ↦ √(N / J(x + z)) (x + z)` is continuous at `0`
  have hJc : Continuous fun z : L2I => ∫ t, prim (x + z) t ^ 2 ∂vol01 :=
    continuous_int_prim_sq.comp (continuous_const.add continuous_id)
  have hJ0 : ∫ t, prim (x + 0) t ^ 2 ∂vol01 = N := by rw [add_zero]; exact hN
  have hYc : ContinuousAt
      (fun z : L2I => √(N / ∫ t, prim (x + z) t ^ 2 ∂vol01) • (x + z)) 0 :=
    ((continuous_const.continuousAt.div hJc.continuousAt (by rw [hJ0]; exact hNp.ne')).sqrt).smul
      (continuous_const.add continuous_id).continuousAt
  have hev : ∀ᶠ z in 𝓝 (0 : L2I), N / 2 < ∫ t, prim (x + z) t ^ 2 ∂vol01 ∧
      ∫ t, prim (x + z) t ^ 2 ∂vol01 < 2 * N ∧
      ‖√(N / ∫ t, prim (x + z) t ^ 2 ∂vol01) • (x + z) - x‖ < ε := by
    have h1 := hJc.continuousAt (x := 0)
    rw [ContinuousAt, hJ0] at h1
    have hY0 : √(N / ∫ t, prim (x + 0) t ^ 2 ∂vol01) • (x + 0) = x := by
      rw [hJ0, div_self hNp.ne', Real.sqrt_one, one_smul, add_zero]
    have h2 : Tendsto (fun z : L2I => √(N / ∫ t, prim (x + z) t ^ 2 ∂vol01) • (x + z)) (𝓝 0)
        (𝓝 x) := by
      convert hYc.tendsto using 2
      exact hY0.symm
    have hN2 : N / 2 < N := by linarith
    have hN3 : N < 2 * N := by linarith
    filter_upwards [h1.eventually (Ioo_mem_nhds hN2 hN3),
      h2.eventually (Metric.ball_mem_nhds x hε)] with z hz1 hz2
    exact ⟨hz1.1, hz1.2, by rwa [dist_eq_norm] at hz2⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- the width `w`
  set m : ℝ → ℝ := fun w => max (ω w / √w) 0
  have hm : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    simpa using hω.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hs : Tendsto (fun w : ℝ => √w) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsm : Tendsto (fun w => √(m w)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hm
    rwa [Real.sqrt_zero] at this
  have hA : Tendsto (fun w => √2 * (√(m w) + √w)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hsm.add hs).const_mul √2
  have hid : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hB : Tendsto (fun w => √w * m w + 2 * w * M ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hs.mul hm).add ((hid.const_mul 2).mul_const (M ^ 2))
  have hev2 : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < c2 ∧ w < h₀ ∧ √2 * (√(m w) + √w) < η ∧
      √(m w) < 2 * |γ| / 3 ∧ √w * m w + 2 * w * M ^ 2 < |γ| ^ 2 :=
    (hid.eventually (gt_mem_nhds hc2)).and ((hid.eventually (gt_mem_nhds hh₀)).and
      ((hA.eventually (gt_mem_nhds hη)).and ((hsm.eventually (gt_mem_nhds (by positivity))).and
        (hB.eventually (gt_mem_nhds (by positivity))))))
  obtain ⟨w, ⟨hwc, hwh, hwη, hw3, hwB⟩, hw⟩ := (hev2.and self_mem_nhdsWithin).exists
  have hw : 0 < w := hw
  have hsw : 0 < √w := Real.sqrt_pos.2 hw
  have hm0 : 0 ≤ m w := le_max_right _ _
  have hwt0 : w ≤ t0 := by linarith
  have hw1 : w ≤ 1 - t0 := by linarith
  obtain ⟨q, hq1, hqp, hqn⟩ := exists_tent_L2' hw hwt0 hw1
  -- the height `δ`
  set sg : ℝ := if 0 < γ then 1 else -1
  have hsg : |sg| = 1 := by simp only [sg]; split_ifs <;> simp
  have hsgγ : sg * γ = |γ| := by
    simp only [sg]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · have : γ < 0 := lt_of_le_of_ne (not_lt.1 h) hg0
      rw [abs_of_neg this]; ring
  set da := √w * (√(m w) + √w)
  have hda : 0 < da := by positivity
  set δ := sg * da
  have hδabs : |δ| = da := by simp only [δ]; rw [abs_mul, hsg, one_mul, abs_of_pos hda]
  have hδγ : δ * γ = da * |γ| := by simp only [δ]; rw [← hsgγ]; ring
  have hq : ‖q‖ ≤ √2 / √w := by
    have : ‖q‖ ^ 2 ≤ (√2 / √w) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hw.le]; exact hqn
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hz : dist (δ • q) 0 < η := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, hδabs]
    calc da * ‖q‖ ≤ da * (√2 / √w) := mul_le_mul_of_nonneg_left hq hda.le
      _ = √2 * (√(m w) + √w) := by simp only [da]; field_simp
      _ < η := hwη
  obtain ⟨hJl, hJu, hclose⟩ := hball hz
  set J := ∫ t, prim (x + δ • q) t ^ 2 ∂vol01
  have hJpos : 0 < J := by linarith
  set lam := √(N / J)
  have hlam2 : lam ^ 2 = N / J := Real.sq_sqrt (by positivity)
  have hlam2' : 1 / 2 ≤ lam ^ 2 := by rw [hlam2, le_div_iff₀ hJpos]; linarith
  set y : L2I := lam • (x + δ • q)
  have hySN : y ∈ SN n := by
    refine ⟨?_, ?_⟩
    · simp only [y]
      rw [prim_smul _ _ ⟨zero_le_one, le_rfl⟩, prim_add _ _ ⟨zero_le_one, le_rfl⟩,
        prim_smul _ _ ⟨zero_le_one, le_rfl⟩, hx.1, hq1]
      ring
    · have : ∫ t, prim y t ^ 2 ∂vol01 = lam ^ 2 * J := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only [y]
        rw [prim_smul _ _ (Ioo_subset_Icc_self ht)]
        ring
      rw [this, hlam2, div_mul_cancel₀ _ hJpos.ne']
  refine ⟨y, hySN, hclose, fun hyB => ?_⟩
  -- the violation at the apex, `h = w`
  have ht1 : 0 ≤ t0 - w := by linarith
  have ht2 : t0 + w ≤ 1 := by linarith
  have hD := hxB t0 w hw.le hwh.le ht1 ht2
  have hyD := hyB t0 w hw.le hwh.le ht1 ht2
  have key := D2_perturb (lam := lam) (δ := δ) hw hw le_rfl ht1 ht2 hqp hg0 hlam2' hD
  set S := ∫ s in (t0 - w)..(t0 + w), (x : ℝ → ℝ) s ^ 2
  have hS : S ≤ M ^ 2 := integral_sq_le_mu1 x ht1 (by linarith) ht2
  have hωm : ω w ≤ √w * m w := by
    have : ω w / √w ≤ m w := le_max_left _ _
    rw [div_le_iff₀ hsw] at this; linarith
  have hsmall : ω w + 2 * (w * S) ≤ |γ| ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS hw.le
    linarith
  have hviol : 3 * ω w < 2 * |γ| * da := by
    have hsm0 : 0 ≤ √(m w) := Real.sqrt_nonneg _
    have hsq : √(m w) * √(m w) = m w := Real.mul_self_sqrt hm0
    have e : 3 * (√w * m w) = √w * √(m w) * (3 * √(m w)) := by
      linear_combination (-3 * √w) * hsq
    have h1 : 3 * (√w * m w) ≤ 2 * |γ| * (√w * √(m w)) := by
      rw [e]
      calc √w * √(m w) * (3 * √(m w)) ≤ √w * √(m w) * (2 * |γ|) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hsw.le hsm0)
        _ = 2 * |γ| * (√w * √(m w)) := by ring
    have h2 : 2 * |γ| * (√w * √(m w)) < 2 * |γ| * da := by
      have h3 : √w * √(m w) < √w * (√(m w) + √w) := mul_lt_mul_of_pos_left (by linarith) hsw
      exact mul_lt_mul_of_pos_left h3 (by positivity)
    linarith
  have hA4 : 4 * (δ * prim x t0) / w * w = 4 * (da * |γ|) := by
    change 4 * (δ * γ) / w * w = _
    rw [hδγ]; field_simp
  rw [hA4, hδabs] at key
  have herr : da * (ω w + 2 * (w * S)) / |prim x t0| ≤ da * |γ| := by
    change da * (ω w + 2 * (w * S)) / |γ| ≤ _
    rw [div_le_iff₀ hγ]
    have := mul_le_mul_of_nonneg_left hsmall hda.le
    nlinarith
  change |D2 (fun s => prim (lam • (x + δ • q)) s ^ 2) t0 w| ≤ ω w at hyD
  have hpos : 0 < da * |γ| := mul_pos hda hγ
  linarith

/-- **The sets `D2Set ω h₀` are nowhere dense in `SN n`** when `ω(h) = o(√h)`. -/
lemma isNowhereDense_D2Set {n : ℕ} {ω : ℝ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hω : Tendsto (fun h => ω h / √h) (𝓝[>] 0) (𝓝 0)) :
    IsNowhereDense (Subtype.val ⁻¹' D2Set ω h₀ : Set (SN n)) :=
  ((isClosed_D2Set ω h₀).preimage continuous_subtype_val).isNowhereDense_of_forall_exists_notMem
    fun x hx ε hε => by
      obtain ⟨y, hy, hyx, hyB⟩ := exists_not_D2Set hh₀ hω x.2 hx hε
      exact ⟨⟨y, hy⟩, by rw [Subtype.dist_eq, dist_eq_norm]; exact hyx, hyB⟩

/-- A density given by a continuous profile `K` vanishing at the walls has `(prim x)² = K` on
`[0,1]`. -/
lemma prim_sq_eq_of_profile {n : ℕ} (x : SN n) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 1))
    (hK0 : K 0 = 0) (hK1 : K 1 = 0) (hρ : rhoF x = fun u => ∫ t, iccExt u t * K t ∂vol01) :
    ∀ t ∈ Icc (0 : ℝ) 1, prim (x : L2I) t ^ 2 = K t := by
  set Kc : ℝ → ℝ := fun t => K (projIcc (0 : ℝ) 1 zero_le_one t)
  have hKcc : Continuous Kc :=
    hK.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc _ _ _ t).2
  have hc := H10.continuous_clamp (h10_prim x.2.1)
  have he := eqOn_of_integral_pot (f := fun t => H10.clamp (prim (x : L2I)) t ^ 2) (g := Kc)
    (hc.pow 2) hKcc fun u => by
      have h1 := congrFun hρ u
      change ∫ t, iccExt u t * prim (x : L2I) t ^ 2 ∂vol01 = ∫ t, iccExt u t * K t ∂vol01 at h1
      have h2 : ∫ t in Ioo (0 : ℝ) 1, iccExt u t * H10.clamp (prim (x : L2I)) t ^ 2 =
          ∫ t, iccExt u t * prim (x : L2I) t ^ 2 ∂vol01 :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht => by
          simp only [H10.clamp_eq (Ioo_subset_Icc_self ht)]
      have h3 : ∫ t in Ioo (0 : ℝ) 1, iccExt u t * Kc t = ∫ t, iccExt u t * K t ∂vol01 :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht => by
          simp only [Kc, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
      rw [h2, h3, h1]
  intro t ⟨h0, h1⟩
  rcases eq_or_lt_of_le h0 with rfl | h0
  · rw [prim_zero, hK0]; ring
  rcases eq_or_lt_of_le h1 with rfl | h1
  · rw [x.2.1, hK1]; ring
  have := he ⟨h0, h1⟩
  simp only [H10.clamp_eq (⟨h0.le, h1.le⟩ : t ∈ Icc (0 : ℝ) 1), Kc,
    projIcc_of_mem _ (⟨h0.le, h1.le⟩ : t ∈ Icc (0 : ℝ) 1)] at this
  exact this

end DFT.Continuum.Line
