/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Slope
import DFT.Continuum.General.HK
import ForMathlib.Analysis.SturmLiouville.Basic

/-!
# An unconditional continuum Hohenberg–Kohn theorem: one particle in a box

One particle on `[0, 1]` with hard walls (`ψ(0) = ψ(1) = 0`), kinetic energy `∫ ψ'²` and a
continuous potential `v`. States in the form domain are `C²`. Every hypothesis of `hk_of_ucp` is
proved:

* `sep_box`: separation, from the fundamental lemma of the calculus of variations.
* `rigidL_box`: a continuous potential that is a.e. constant on `(0, 1)` is constant on `[0, 1]`.
* `ode_of_isGS`: a ground state solves `ψ'' = (v - E) ψ` on `(0, 1)` (integration by parts and the
  fundamental lemma).
* `ucp_of_isGS`: **unique continuation.** A ground state vanishes only on a null set. If its zeros
  accumulated inside `(0, 1)`, then `ψ = ψ' = 0` there, and uniqueness for the ODE would force
  `ψ ≡ 0`; so its zeros are countable.
* `hk_box`: **Hohenberg–Kohn in a box.** Two continuous potentials whose ground states have the same
  density `ψ²` differ by a constant.
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState.Box

open MeasureTheory Set Filter Topology SturmLiouville

/-- The coupling of potentials: multiplication by the extended potential. -/
noncomputable def Lbox : C01 →ₗ[ℝ] (ℝ → ℝ) where
  toFun := iccExt
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kinetic energy form `∫ ψ' φ'`. -/
noncomputable def kin (ψ φ : ℝ → ℝ) : ℝ := ∫ x, deriv ψ x * deriv φ x ∂vol01

/-- One particle in a box as a Hohenberg–Kohn setting. -/
noncomputable def setting : Setting vol01 C01 where
  D := Dom
  h0 := kin
  h0_add a ha b hb c hc := by
    simp only [kin, deriv_add (diff_of_mem ha _) (diff_of_mem hb _), add_mul]
    exact integral_add
      (integrable_of_continuous ((cont_deriv_of_mem ha).mul (cont_deriv_of_mem hc)))
      (integrable_of_continuous ((cont_deriv_of_mem hb).mul (cont_deriv_of_mem hc)))
  h0_smul r a ha c hc := by
    simp only [kin, deriv_const_smul r (diff_of_mem ha _), smul_eq_mul, mul_assoc]
    exact integral_const_mul r _
  h0_symm ψ _ φ _ := by simp only [kin, mul_comm]
  L := Lbox
  int_L w ψ φ hψ hφ := integrable_of_continuous
    ((continuous_iccExt w).mul (hψ.1.continuous.mul hφ.1.continuous))
  int_sq ψ φ hψ hφ := integrable_of_continuous (hψ.1.continuous.mul hφ.1.continuous)

/-- Separation holds in the box. -/
theorem sep_box : Sep setting := by
  intro w c ψ hψ h
  have hc : Continuous fun x => (iccExt w x - c) * ψ x :=
    ((continuous_iccExt w).sub continuous_const).mul hψ.1.continuous
  have := eq_zero_of_integral hc h
  exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ this)

/-- The constant potential `1`. -/
def one : C01 := ContinuousMap.const _ 1

/-- Rigidity in the box: a continuous potential that is a.e. constant on `(0, 1)` is constant. -/
theorem rigidL_box : RigidL setting one := by
  intro w c h
  have hO : EqOn (iccExt w) (fun _ => c) (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq h isOpen_Ioo (continuous_iccExt w).continuousOn continuousOn_const
  have hC : EqOn (iccExt w) (fun _ => c) (Icc 0 1) :=
    hO.of_subset_closure (continuous_iccExt w).continuousOn continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  refine ⟨c, ?_⟩
  ext t
  have := hC t.2
  simp only [SturmLiouville.iccExt, projIcc_val] at this
  simp [one, this]

/-- The ground-state energy. -/
noncomputable def energy (v : C01) (ψ : ℝ → ℝ) : ℝ := Q setting v ψ / ip (μ := vol01) ψ ψ

/-- **A ground state solves the Schrödinger equation** `ψ'' = (v - E) ψ` on `(0, 1)`. -/
theorem ode_of_isGS {v : C01} {ψ : ℝ → ℝ} (hψ : IsGS setting v ψ) :
    ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv ψ) x = (iccExt v x - energy v ψ) * ψ x := by
  have hD : ψ ∈ Dom := hψ.1
  have hd1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hD.1).2.2
  have hdd : Continuous (deriv (deriv ψ)) := hd1.continuous_deriv le_rfl
  set E := energy v ψ
  have hg : Continuous fun x => -deriv (deriv ψ) x + (iccExt v x - E) * ψ x :=
    hdd.neg.add (((continuous_iccExt v).sub continuous_const).mul hD.1.continuous)
  have key := eq_zero_of_integral hg (fun φ hφ => ?_)
  · intro x hx
    have := key x hx
    linarith
  -- integration by parts: `∫ ψ' φ' = -∫ ψ'' φ`
  have hφd := diff_of_mem hφ
  have hibp : kin ψ φ = -∫ x, deriv (deriv ψ) x * φ x ∂vol01 := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := deriv ψ) (u' := deriv (deriv ψ)) (v := φ) (v' := deriv φ)
      (fun x _ => (hd1.differentiable one_ne_zero x).hasDerivAt) (fun x _ => (hφd x).hasDerivAt)
      (hdd.intervalIntegrable _ _) ((cont_deriv_of_mem hφ).intervalIntegrable _ _)
    rw [hφ.2.1, hφ.2.2, mul_zero, mul_zero, sub_zero, zero_sub,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
    exact h
  have hel := euler_lagrange hψ hφ
  change kin ψ φ + ∫ x, iccExt v x * (ψ x * φ x) ∂vol01 = E * ∫ x, ψ x * φ x ∂vol01 at hel
  rw [hibp] at hel
  have i1 := integrable_of_continuous (hdd.mul hφ.1.continuous)
  have i2 := integrable_of_continuous ((continuous_iccExt v).mul (hD.1.continuous.mul hφ.1.continuous))
  have i3 := integrable_of_continuous (hD.1.continuous.mul hφ.1.continuous)
  have hsplit : ∫ x, (-deriv (deriv ψ) x + (iccExt v x - E) * ψ x) * φ x ∂vol01 =
      -∫ x, deriv (deriv ψ) x * φ x ∂vol01 + ∫ x, iccExt v x * (ψ x * φ x) ∂vol01 -
        E * ∫ x, ψ x * φ x ∂vol01 := by
    have hpt : (fun x => (-deriv (deriv ψ) x + (iccExt v x - E) * ψ x) * φ x) = fun x =>
        (-(deriv (deriv ψ) x * φ x) + iccExt v x * (ψ x * φ x)) - E * (ψ x * φ x) := by
      funext x; ring
    rw [hpt, integral_sub (f := fun x => -(deriv (deriv ψ) x * φ x) + iccExt v x * (ψ x * φ x))
      (g := fun x => E * (ψ x * φ x)) (i1.neg.add i2) (i3.const_mul E),
      integral_add (f := fun x => -(deriv (deriv ψ) x * φ x))
        (g := fun x => iccExt v x * (ψ x * φ x)) i1.neg i2, integral_neg,
      integral_const_mul]
  rw [hsplit]
  linarith

/-- **Isolated zeros.** If the zeros of a ground state accumulate at a point of `(0, 1)`, the
ground state vanishes on all of `(0, 1)`. -/
theorem eq_zero_of_accPt {v : C01} {ψ : ℝ → ℝ} (hψ : IsGS setting v ψ) {x0 : ℝ}
    (hx0 : x0 ∈ Ioo (0 : ℝ) 1) (hacc : AccPt x0 (𝓟 {x | ψ x = 0})) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ψ t = 0 := by
  have hD : ψ ∈ Dom := hψ.1
  have hd1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hD.1).2.2
  have hode := ode_of_isGS hψ
  set V : ℝ → ℝ := fun x => iccExt v x - energy v ψ
  -- `ψ(x₀) = 0` and `ψ'(x₀) = 0`
  have hcl : IsClosed {x | ψ x = 0} := isClosed_eq hD.1.continuous continuous_const
  have hψ0 : ψ x0 = 0 := hcl.closure_subset (hacc.clusterPt.mem_closure)
  have hdψ0 : deriv ψ x0 = 0 :=
    deriv_eq_zero_of_accPt ((diff_of_mem hD x0).hasDerivAt) hacc hψ0
  -- a bound for `V` on `[0, 1]`
  obtain ⟨B, hB⟩ : ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, |V t| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_iccExt v).sub continuous_const).continuousOn
    exact ⟨B, fun t ht => by simpa [Real.norm_eq_abs] using hB t ht⟩
  intro t ht
  set ε := min (min x0 t) (min (1 - x0) (1 - t)) / 2
  have hε : 0 < ε := by
    simp only [ε]
    have := hx0.1; have := hx0.2; have := ht.1; have := ht.2
    positivity
  have hm : 0 < min (min x0 t) (min (1 - x0) (1 - t)) := by
    have := hx0.1; have := hx0.2; have := ht.1; have := ht.2
    simp only [lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hεx : ε < min (min x0 t) (min (1 - x0) (1 - t)) := half_lt_self hm
  have h1 : ε < x0 := lt_of_lt_of_le hεx ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε < t := lt_of_lt_of_le hεx ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ε < 1 - x0 := lt_of_lt_of_le hεx ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ε < 1 - t := lt_of_lt_of_le hεx ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : Ioo ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set Y : ℝ → ℝ × ℝ := fun s => (ψ s, deriv ψ s)
  have hY : ContinuousOn Y (Icc ε (1 - ε)) :=
    (hD.1.continuous.prodMk (cont_deriv_of_mem hD)).continuousOn
  have hY' : ∀ s ∈ Ioo ε (1 - ε), HasDerivAt Y (field V s (Y s)) s := by
    intro s hs
    have e1 := (diff_of_mem hD s).hasDerivAt
    have e2 := (hd1.differentiable one_ne_zero s).hasDerivAt
    rw [hode s (hsub hs)] at e2
    exact e1.prodMk e2
  have heq := ODE_solution_unique_of_mem_Icc (v := field V) (s := fun _ => univ)
    (K := Real.toNNReal (1 + B)) (f := Y) (g := fun _ => (0, 0))
    (fun s hs => lipschitz_field hB ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    ⟨h1, by linarith⟩ hY hY' (fun _ _ => mem_univ _) continuousOn_const
    (fun s _ => by
      have := hasDerivAt_const s ((0 : ℝ), (0 : ℝ))
      convert this using 1
      simp [field])
    (fun _ _ => mem_univ _) (by simp [Y, hψ0, hdψ0])
  have := heq ⟨h2.le, by linarith⟩
  simpa [Y] using congrArg Prod.fst this

/-- **Unique continuation in the box.** A ground state vanishes only on a null set. -/
theorem ucp_of_isGS {v : C01} {ψ : ℝ → ℝ} (hψ : IsGS setting v ψ) : ∀ᵐ x ∂vol01, ψ x ≠ 0 := by
  have hD : ψ ∈ Dom := hψ.1
  -- `ψ` does not vanish on all of `(0, 1)`
  have hne : ¬ ∀ t ∈ Ioo (0 : ℝ) 1, ψ t = 0 := by
    intro h
    have hpos := hψ.2.1
    have : ip (μ := vol01) ψ ψ = 0 := by
      simp only [ip]
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))
        (fun x hx => by simp [h x hx])]
      simp
    linarith
  -- so its zeros in each `[1/(k+2), 1 - 1/(k+2)]` are finite
  have hfin : ∀ k : ℕ,
      ({x | ψ x = 0} ∩ Icc (1 / ((k : ℝ) + 2)) (1 - 1 / ((k : ℝ) + 2))).Finite := by
    intro k
    by_contra hinf
    obtain ⟨x0, hx0, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      inter_subset_right
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hx0' : x0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
    exact hne (eq_zero_of_accPt hψ hx0' (hacc.mono (principal_mono.2 inter_subset_left)))
  have hcount : ({x | ψ x = 0} ∩ Ioo (0 : ℝ) 1).Countable := by
    refine (countable_iUnion fun k => (hfin k).countable).mono ?_
    rintro x ⟨hx, hx0, hx1⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / x) (1 / (1 - x)))
    refine mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
    · have h1 : 1 / x < (k : ℝ) + 2 := by linarith [le_max_left (1 / x) (1 / (1 - x))]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hx0] at h1
      linarith
    · have h1 : 1 / (1 - x) < (k : ℝ) + 2 := by linarith [le_max_right (1 / x) (1 / (1 - x))]
      have hpos : 0 < 1 - x := by linarith
      rw [div_lt_iff₀ hpos] at h1
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have : 1 / ((k : ℝ) + 2) < 1 - x := by rw [div_lt_iff₀ hk2]; linarith
      linarith
  rw [ae_restrict_iff' measurableSet_Ioo]
  have h0 : volume ({x | ψ x = 0} ∩ Ioo (0 : ℝ) 1) = 0 := hcount.measure_zero _
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hx
  exact ⟨hx.2, hx.1⟩

/-- **Hohenberg–Kohn for one particle in a box.** Let `ψ` and `ψ'` be ground states (in the `C²`
form domain with hard walls) of continuous potentials `v` and `v'` with the same density
`ψ² = ψ'²` on `(0, 1)`. Then `v - v'` is constant. -/
theorem hk_box {v v' : C01} {ψ ψ' : ℝ → ℝ} (hψ : IsGS setting v ψ) (hψ' : IsGS setting v' ψ')
    (hρ : ∀ x ∈ Ioo (0 : ℝ) 1, ψ x ^ 2 = ψ' x ^ 2) : ∃ k : ℝ, v - v' = k • one := by
  have hρ' : ∀ x ∈ Ioo (0 : ℝ) 1, ψ x * ψ x = ψ' x * ψ' x := fun x hx => by
    simpa [sq] using hρ x hx
  have hn : ip (μ := vol01) ψ ψ = ip (μ := vol01) ψ' ψ' :=
    setIntegral_congr_fun measurableSet_Ioo hρ'
  have hd : dens setting ψ = dens setting ψ' := by
    funext w
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by
      rw [hρ' x hx]
  exact hk_of_ucp sep_box rigidL_box hψ hψ' hn hd (ucp_of_isGS hψ)

end DFT.Continuum.Line.GroundState.Box
