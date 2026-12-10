/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform mesh integration on the positive half-line

## Main results

* `MeasureTheory.tendsto_halfLineRiemann` proves convergence of uniform left-endpoint
  quadrature for continuous profiles bounded by a decaying exponential.
-/

open Filter Set Real Topology

namespace MeasureTheory

private noncomputable def node (h x : ℝ) : ℝ := h * ⌊x / h⌋₊

private lemma node_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    0 ≤ node h x ∧ node h x ≤ x ∧ x - h ≤ node h x := by
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))
  unfold node
  exact ⟨by positivity, by linarith, by linarith⟩

private lemma integral_nodes {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hi : IntegrableOn (fun x => f (node h x)) (Ici 0)) :
    ∫ x in Ici (0 : ℝ), f (node h x) = h * ∑' n : ℕ, f (h * n) := by
  let cell (n : ℕ) := Ico (h * n) (h * ((n:ℝ) + 1))
  have mem (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ∈ cell n ↔ ⌊x / h⌋₊ = n := by
    rw [Nat.floor_eq_iff (div_nonneg hx hh.le)]
    change _ ≤ x ∧ x < _ ↔ _
    rw [le_div_iff₀ hh, div_lt_iff₀ hh]
    simp only [mul_comm h]
  have hu : ⋃ n, cell n = Ici 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact (mul_nonneg hh.le n.cast_nonneg).trans hn.1
    · intro hx
      exact mem_iUnion.mpr ⟨_, (mem _ hx).2 rfl⟩
  have hd : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have hx := (mul_nonneg hh.le i.cast_nonneg).trans hxi.1
    exact hij (((mem i hx).mp hxi).symm.trans ((mem j hx).mp hxj))
  rw [← hu] at hi ⊢
  rw [integral_iUnion (fun _ => measurableSet_Ico) hd hi, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hcell : (∫ x in cell n, f (node h x)) = ∫ _ in cell n, f (h * n) :=
    setIntegral_congr_fun measurableSet_Ico (fun x hx => by
      simp only [node, (mem n ((mul_nonneg hh.le n.cast_nonneg).trans hx.1)).mp hx])
  rw [hcell, setIntegral_const]
  simp [cell, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal, mul_add, add_sub_cancel_left,
    hh.le, smul_eq_mul]

/-- The exponentially bounded left-endpoint Riemann sum on the half-line. -/
theorem tendsto_halfLineRiemann {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : ∀ x ∈ Ici 0, ‖f x‖ ≤ C * exp (-a * x)) :
    Tendsto (fun h : ℝ => h * ∑' n : ℕ, f (h * n)) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, f x)) := by
  let B (x : ℝ) := C * exp a * exp (-a * x)
  have hi : IntegrableOn B (Ici 0) := (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)).const_mul _
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hm (h : ℝ) : Measurable (fun x => f (node h x)) := by
    unfold node
    exact (measurable_of_countable (f := fun n : ℕ => f (h * n))).comp (by fun_prop)
  have bound {h : ℝ} (hh : 0 < h ∧ h < 1) {x : ℝ} (hx : 0 ≤ x) :
      ‖f (node h x)‖ ≤ B x := by
    obtain ⟨hn, _, hl⟩ := node_bounds hh.1 hx
    apply (hb _ hn).trans
    unfold B
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hl ha.le, mul_le_mul_of_nonneg_left hh.2.le ha.le]
  have hlim {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun h => node h x) (𝓝[>] 0) (𝓝[Ici 0] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hl : Tendsto (fun h : ℝ => x - h) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (small.mono fun h hh => (node_bounds hh.1 hx).2.2)
      (small.mono fun h hh => (node_bounds hh.1 hx).2.1),
      small.mono fun h hh => (node_bounds hh.1 hx).1⟩
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ici 0))
    (F := fun h x => f (node h x)) B (Eventually.of_forall fun h => (hm h).aestronglyMeasurable)
    (small.mono fun h hh => (ae_restrict_mem measurableSet_Ici).mono fun _ hx => bound hh hx)
    hi ((ae_restrict_mem measurableSet_Ici).mono fun _ hx => (hf _ hx).tendsto.comp (hlim hx))
  rw [integral_Ici_eq_integral_Ioi] at ht
  apply ht.congr'
  filter_upwards [small] with h hh
  exact integral_nodes hh.1 (hi.mono' (hm h).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ici).mono fun _ hx => bound hh hx))

end MeasureTheory
