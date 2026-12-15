/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Equilibrium

/-!
# Strict positivity by comparison with small neutral atoms

Dilation by `t` gives nuclear charge of order `t³`, but the electronic
field has a uniform bound of order `t⁴`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c : ℝ} {V U ρ σ : X → ℝ} {K L : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}
  {W : Fin L → ℝ} {P : Fin L → X}
variable {t : ℝ}

private theorem unit_atom (hc : 0 < c) : ∃ ρ, Equilibrium c point ρ := by
  let z : Fin 1 → ℝ := fun _ => 1
  let y : Fin 1 → X := fun _ => 0
  have he : nuclear z y = point := by
    funext x
    simp [nuclear, z, y]
  obtain ⟨ρ, h⟩ := relaxed hc (molecule (Z := z) (fun _ => zero_le_one) y)
    (show 0 ≤ ∑ i, z i by simp [z])
  exact ⟨ρ, he ▸ h.equilibrium hc (fun _ => one_pos)⟩

private def atom (t : ℝ) (y : X) (ρ : X → ℝ) (x : X) := t ^ 6 * ρ (t • (x - y))

private theorem atom_trial (h : Trial ρ) (ht : 0 < t) (y : X) : Trial (atom t y ρ) := by
  have hm := h.meas
  have hp := measurePreserving_sub_right volume y
  have hi := hp.integrable_comp_of_integrable (h.mass.comp_smul ht.ne')
  have hk := hp.integrable_comp_of_integrable (h.kin.comp_smul ht.ne')
  simp only [Function.comp_def] at hi hk
  have he : Trial (fun x => ρ (t • (x - y))) :=
    ⟨h.meas.comp (show Measurable (fun x : X => t • (x - y)) by fun_prop),
      fun x => h.nn (t • (x - y)), hi, hk⟩
  exact he.scale (pow_nonneg ht.le 6)

private theorem atom_field (ht : 0 < t) (y : X) (ρ : X → ℝ) (x : X) :
    field (atom t y ρ) x = t ^ 4 * field ρ (t • (x - y)) := by
  let f (z : X) := point (z - t • (x - y)) * ρ z
  have he (z : X) : point (z - x) * atom t y ρ z = t ^ 7 * f (t • (z - y)) := by
    unfold atom f point
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht.le, mul_inv]
    field_simp
  unfold field
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => f (t • z)),
    volume.integral_comp_smul_of_nonneg f (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul]
  change t ^ 7 * (_ * ∫ z, f z) = t ^ 4 * ∫ z, f z
  field_simp

private theorem scale_filling (ht : 0 < t) (hc : 0 < c) (u : ℝ) :
    t ^ 6 * filling c u = filling c (t ^ 4 * u) := by
  have hp := pow_nonneg ht.le 4
  have he : max (t ^ 4 * u) 0 = t ^ 4 * max u 0 := by
    rw [mul_max_of_nonneg _ _ hp, mul_zero]
  unfold filling
  rw [he, mul_left_comm _ (t ^ 4), Real.mul_rpow hp (by positivity),
    ← Real.rpow_natCast_mul ht.le, show ((4 : ℕ) : ℝ) * (3 / 2) = 6 by norm_num]
  norm_cast

private theorem scaled (h : Equilibrium c point ρ) (hc : 0 < c) (ht : 0 < t) (y : X) :
    Equilibrium c (fun x => t ^ 3 * point (x - y)) (atom t y ρ) := by
  refine ⟨atom_trial h.toTrial ht y, ?_⟩
  have hp := (volume.quasiMeasurePreserving_smul ht.ne').comp
    (measurePreserving_sub_right volume y).quasiMeasurePreserving
  filter_upwards [hp.ae h.equation] with x hx
  simp only [Function.comp_apply] at hx
  rw [atom_field ht, atom, hx, scale_filling ht hc]
  apply congrArg (filling c)
  rw [point, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, point]
  field_simp

theorem Equilibrium.positive [Nonempty (Fin K)] (h : Equilibrium c (nuclear Z Y) ρ)
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) {x : X} (hx : ∀ i, x ≠ Y i) :
    field ρ x < nuclear Z Y x := by
  classical
  obtain ⟨i⟩ := ‹Nonempty (Fin K)›
  obtain ⟨u, hu⟩ := unit_atom hc
  obtain ⟨C, hC⟩ := hu.toTrial.field_bdd
  have hp : 0 < point (x - Y i) := inv_pos.mpr (norm_sub_pos_iff.mpr (hx i))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨t, ht', hq, hh⟩ := (eventually_mem_nhdsWithin.and
    (((ht.pow 3).eventually (gt_mem_nhds (show (0 : ℝ) ^ 3 < Z i by simpa using hZ i))).and
      ((ht.mul_const C).eventually (gt_mem_nhds
        (show 0 * C < point (x - Y i) by simpa using hp))))).exists
  have ht₀ : 0 < t := ht'
  let W := fun j => Z j - if j = i then t ^ 3 else 0
  have hw (j) : 0 < W j := by
    unfold W
    split_ifs with hj
    · exact sub_pos.mpr (hj.symm ▸ hq)
    · simpa using hZ j
  have he (y) : nuclear Z Y y = t ^ 3 * point (y - Y i) + nuclear W Y y := by
    simp [nuclear, W, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hl := (scaled hu hc ht₀ (Y i)).compare h hc hw he hx
  rw [atom_field ht₀] at hl
  have hn := mul_le_mul_of_nonneg_left (hC (t • (x - Y i))) ht₀.le
  have hs := mul_lt_mul_of_pos_left (hn.trans_lt hh) (pow_pos ht₀ 3)
  linarith only [hs, hl, he x]

end
end DFT.Continuum.ThomasFermi
