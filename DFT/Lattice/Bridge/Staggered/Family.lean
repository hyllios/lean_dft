/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Pinning

/-!
# An interval separating three notions of representability

Every interior staggered amplitude occurs in an interacting simple
ground state. An unrestricted vacuum and a local ground ensemble
both work. No simple local quadratic ground state works.

## Main results

* `interacting` inverts the staggered amplitude.
* `separation` puts all three comparisons at the same data.
* `benchmark` specializes to repulsion three.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder

lemma amplitude_range {d : ℝ} (hd : 1 < d) :
    0 < amplitude d ∧ amplitude d < 1 / 2 := by
  have hp : 0 < d := by linarith
  unfold amplitude
  constructor
  · positivity
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hd)]

theorem interacting {r : ℝ} (hr : 0 < r) (hs : r < 1 / 2) :
    ∃ d : ℝ, 1 < d ∧ SimpleBottom (system d) (-(d^2+1)) (state d) ∧ Data (state d) r := by
  let s := Real.sqrt (1-4*r^2)
  have he : s^2 = 1-4*r^2 := Real.sq_sqrt (by nlinarith)
  let d := (1+s)/(2*r)
  have hd : 1 < d := by
    unfold d
    rw [one_lt_div (by positivity : 0 < 2*r)]
    linarith [show 0 ≤ s from Real.sqrt_nonneg _]
  have ha : amplitude d = r := by
    rw [amplitude,div_eq_iff (by positivity)]
    unfold d
    field_simp
    linear_combination -he
  exact ⟨d,hd,simple d hd,ha ▸ observations d⟩

theorem unrestricted {r : ℝ} (hr : 0 < r) (hs : r < 1 / 2) :
    ∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧ Data Ψ r := by
  have h : Region (1/2) (1/2) r (-(r : ℂ)) := by
    left
    simp [radius,Real.sqrt_sq_eq_abs,abs_of_pos hr]
    simpa using hs.le
  obtain ⟨Ψ,U,hv,hf⟩ := site_vacuum.mpr h
  refine ⟨Ψ,U,hv,?_,?_,hf.leftPair,hf.rightPair⟩
  · rw [siteA,hf.leftCharge]; norm_num
  rw [siteB,hf.rightCharge]; norm_num

theorem separation {r : ℝ} (hr : 0 < r) (hs : r < 1 / 2) :
    (∃ d : ℝ, 1 < d ∧ SimpleBottom (system d) (-(d^2+1)) (state d) ∧ Data (state d) r) ∧
    (∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧ Data Ψ r) ∧
    (QuadraticFermion (shifted 1) ∧ (shifted 1).PosSemidef ∧
      Fit (mix r) r ∧ shifted 1 * mix r = 0) ∧
    ¬ ∃ (v w : ℝ) (a b : ℂ) (e : ℝ) (Ψ : Fock 4),
      SimpleBottom (reference v w a b) e Ψ ∧ Data Ψ r := by
  refine ⟨interacting hr hs,unrestricted hr hs,
    ⟨endpoint_quad,positive le_rfl,mixture_fit hr.le hs.le,mixture_ground _⟩,?_⟩
  rintro ⟨v,w,a,b,e,Ψ,hg,h⟩
  exact no_simple hr hs h hg

theorem benchmark : SimpleBottom (system 2) (-5) (state 2) ∧ Data (state 2) (2/5) := by
  have h := simple 2 (by norm_num)
  have g := observations 2
  norm_num [amplitude] at h g
  exact ⟨h,g⟩

end

end DFT.Lattice.Bridge.Staggered
