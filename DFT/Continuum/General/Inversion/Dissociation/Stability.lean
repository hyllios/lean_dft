/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Fragments

/-!
# Stability of the inverse potential under relative density errors

## Main results

* `relative_identity` evaluates the change using the density ratio.
* `stable` bounds it without a lower bound on the reference density.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open Filter Topology QM.Schrodinger.Basis
noncomputable section

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def correctedOrbital (u r : X → ℝ) := u * (fun x => √(r x))

variable {u v r : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}

lemma corrected_density (u : X → ℝ) (hr : 0 ≤ r x) :
    density (correctedOrbital u r) x = density u x * r x := by
  simp only [density, correctedOrbital, Pi.mul_apply, mul_pow, Real.sq_sqrt hr, mul_assoc]

lemma twice_product (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i : Fin d) :
    D i (D i (u*v)) x = u x * D i (D i v) x + v x * D i (D i u) x +
      2 * D i u x * D i v x := by
  have he : D i (u*v) =ᶠ[𝓝 x] u * D i v + v * D i u := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y h k
    exact product (h.differentiableAt (by decide)) (k.differentiableAt (by decide)) i
  have hd {f : X → ℝ} (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (D i f) x :=
    ((h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have du := hu.differentiableAt (by decide)
  have dv := hv.differentiableAt (by decide)
  have e : D i (D i (u*v)) x = D i (u * D i v) x + D i (v * D i u) x := by
    rw [D, D, D, he.fderiv_eq, fderiv_add (du.mul (hd hv)) (dv.mul (hd hu)), add_apply]
  rw [e, product du (hd hv), product dv (hd hu)]
  ring

lemma root_identities (hr : ContDiffAt ℝ 2 r x) (hp : 0 < r x) (i : Fin d) :
    let v := fun y => √(r y)
    drift v i x = D i r x / (2 * r x) ∧
    curvature v i x = D i (D i r) x / (2 * r x) - (D i r x)^2 / (4 * r x ^ 2) := by
  let v := fun y => √(r y)
  have hv : ContDiffAt ℝ 2 v x := hr.sqrt hp.ne'
  have he : v * v =ᶠ[𝓝 x] r := by
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact Real.mul_self_sqrt (le_of_lt hy)
  have h1 : D i r x = v x * D i v x + v x * D i v x := by
    rw [← product (hv.differentiableAt (by decide)) (hv.differentiableAt (by decide)),
      D, D, he.fderiv_eq]
  have h2 : D i (D i r) x =
      v x * D i (D i v) x + v x * D i (D i v) x + 2 * D i v x * D i v x := by
    have hh : D i (v * v) =ᶠ[𝓝 x] D i r := by
      filter_upwards [eventually_eventually_nhds.mpr he] with y hy
      rw [D, D, Filter.EventuallyEq.fderiv_eq hy]
    rw [← twice_product hv hv, D, D, hh.fderiv_eq]
  have h0 : r x = v x ^ 2 := (Real.sq_sqrt hp.le).symm
  have hx : 0 < v x := Real.sqrt_pos.mpr hp
  change drift v i x = _ ∧ curvature v i x = _
  rw [drift, curvature, Pi.div_apply, Pi.div_apply, h2, h1, h0]
  constructor <;> field_simp <;> ring

def changeTerm (u r : X → ℝ) (i : Fin d) (x : X) :=
  D i (D i r) x / (4 * r x) + drift u i x * D i r x / (2 * r x) -
    D i r x ^ 2 / (8 * r x ^ 2)

theorem relative_identity (hu : ContDiffAt ℝ 2 u x) (hr : ContDiffAt ℝ 2 r x)
    (hu' : 0 < u x) (hr' : 0 < r x) :
    potential (correctedOrbital u r) x - potential u x = ∑ i, changeTerm u r i x := by
  let v := fun y => √(r y)
  have hv : ContDiffAt ℝ 2 v x := hr.sqrt hr'.ne'
  have hv' : 0 < v x := Real.sqrt_pos.mpr hr'
  rw [potential, potential, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : curvature (u * v) i x =
      curvature u i x + curvature v i x + 2 * drift u i x * drift v i x := by
    simp only [curvature, drift, Pi.div_apply, Pi.mul_apply, twice_product hu hv]
    field_simp
    ring
  obtain ⟨hd, hc⟩ := root_identities hr hr' i
  change (curvature (u * v) i x - curvature u i x) / 2 = _
  rw [h, hd, hc, changeTerm]
  ring

/-- A componentwise relative error estimate. No small reference density
appears in the denominator of the bound. -/
theorem stable (hu : ContDiffAt ℝ 2 u x) (hr : ContDiffAt ℝ 2 r x)
    (hu' : 0 < u x) (hr' : |r x - 1| ≤ 1 / 2)
    {L B C : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hl : ∀ i, |drift u i x| ≤ L) (hb : ∀ i, |D i r x| ≤ B)
    (hc : ∀ i, |D i (D i r) x| ≤ C) :
    |potential (correctedOrbital u r) x - potential u x| ≤ d * (C/2 + L*B + B^2/2) := by
  have hp : 1 / 2 ≤ r x := by linarith [(abs_le.mp hr').1]
  have h : 0 < r x := by linarith
  rw [relative_identity hu hr hu' h]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have each (i : Fin d) : |changeTerm u r i x| ≤ C/2 + L*B + B^2/2 := by
    unfold changeTerm
    apply (abs_sub ..).trans
    apply add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_
    · rw [abs_div, abs_of_pos (show 0 < 4 * r x by positivity)]
      exact div_le_div₀ hC (hc i) (by norm_num) (by linarith)
    · rw [abs_div, abs_of_pos (show 0 < 2 * r x by positivity), abs_mul]
      exact (div_le_self (by positivity) (by linarith)).trans
        (mul_le_mul (hl i) (hb i) (abs_nonneg _) hL)
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div₀ (sq_nonneg B)
        (by nlinarith [sq_abs (D i r x), hb i, abs_nonneg (D i r x)]) (by norm_num) (by nlinarith)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => each i

end

end DFT.Continuum.General.Inversion.Dissociation
