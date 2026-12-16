/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Transform
import DFT.Continuum.Coulomb.DensityPairing

/-!
# Nuclear singularities of the two-electron inverse

Factoring out the linear radial term in the logarithm isolates the
Coulomb pole. Boundedness of the remaining gradient and divergence
suffices, even if the bounded part has direction-dependent limits.

## Main results

* `remove_pole` gives the exact separation.
* `cancellation` bounds the difference from the full nuclear field.
-/

namespace DFT.Continuum.General.Inversion.Molecular

open Filter Topology QM.Schrodinger.Basis DFT.Continuum.Coulomb
noncomputable section

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {K : ℕ} {R : Fin K → X} {u : X → ℝ} {a x : X}

/-- Gradient of the logarithm after removing the factor exp(-z |x-a|). -/
def corrected (u : X → ℝ) (a : X) (z : ℝ) (i : Fin 3) (x : X) :=
  drift u i x + z * radial i (x - a)

/-- Divergence in the Cartesian frame. -/
def divergence (b : Fin 3 → X → ℝ) (x : X) := ∑ i, D i (b i) x

private lemma D_corrected (hu : Orbital R u) (hx : x ∉ Set.range R)
    (ha : x ≠ a) (z : ℝ) (i : Fin 3) :
    D i (corrected u a z i) x = curvature u i x - drift u i x ^ 2 +
      z * ((1 - radial i (x - a) ^ 2) / ‖x - a‖) := by
  let t := fun y : X => y - a
  have ht : DifferentiableAt ℝ t x := differentiableAt_id.sub_const _
  have hr : DifferentiableAt ℝ (radial i) (t x) := radial_diff (sub_ne_zero.mpr ha) i
  have hd := hr.comp x ht
  change D i (fun y => drift u i y + z * (radial i ∘ t) y) x = _
  rw [← drift_deriv hu i hx, ← D_radial (sub_ne_zero.mpr ha) i]
  unfold D
  rw [fderiv_fun_add (hu.drift_diff i hx) (hd.const_mul z), fderiv_const_mul hd,
    fderiv_comp x hr ht, show fderiv ℝ t x = ContinuousLinearMap.id ℝ X by
      unfold t; rw [fderiv_sub_const, fderiv_fun_id]]
  rfl

/-- Exact separation of a Coulomb pole from the inverse. -/
theorem remove_pole (hu : Orbital R u) (hx : x ∉ Set.range R) (ha : x ≠ a) (z : ℝ) :
    potential u x = -z / ‖x - a‖ +
      (divergence (corrected u a z) x + ∑ i, drift u i x ^ 2) / 2 := by
  simp only [divergence, D_corrected hu hx ha, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    radial_sum (sub_ne_zero.mpr ha), potential]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Local regularity of the logarithmic gradient with the cusp removed. -/
def CuspBound (u : X → ℝ) (a : X) (z : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] a, |divergence (corrected u a z) x| ≤ C ∧
    ∀ i, |corrected u a z i x| ≤ C

private lemma away (hR : Function.Injective R) (k : Fin K) :
    ∀ᶠ x in 𝓝[≠] R k, x ∉ Set.range R := by
  have h : ∀ᶠ x in 𝓝[≠] R k, ∀ j, x ≠ R j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : k = j
    · subst j
      exact self_mem_nhdsWithin
    exact (continuousAt_id.eventually_ne (hR.ne hj)).filter_mono nhdsWithin_le_nhds
  exact h.mono fun _ hx ⟨j, hj⟩ => hx j hj.symm

/-- The canonical inverse minus the external potential stays bounded near
each centre satisfying the corrected logarithmic derivative bounds. -/
theorem cancellation (hu : Orbital R u) (hR : Function.Injective R) (Z : Fin K → ℝ)
    (k : Fin K) (hc : CuspBound u (R k) (Z k)) (E : ℝ) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] R k, |potential u x + E - nuclearPotential R Z x| ≤ B := by
  let rest (x : X) := ∑ j ∈ Finset.univ.erase k, -Z j / ‖x - R j‖
  have hr : ContinuousAt rest (R k) := by
    apply tendsto_finsetSum
    intro j hj
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hR.ne (Finset.mem_erase.mp hj).1.symm)))
  obtain ⟨C, hC⟩ := hc
  refine ⟨(C + ∑ _i : Fin 3, (C + |Z k|) ^ 2) / 2 + |E| + (|rest (R k)| + 1), ?_⟩
  have hb := hr.abs.eventually (gt_mem_nhds (lt_add_one |rest (R k)|))
  filter_upwards [hC, away hR k, hb.filter_mono nhdsWithin_le_nhds] with x hx hreg hrest
  have hd (i : Fin 3) : |drift u i x| ≤ C + |Z k| := by
    have h := abs_sub (corrected u (R k) (Z k) i x) (Z k * radial i (x - R k))
    rw [corrected, add_sub_cancel_right, abs_mul] at h
    exact h.trans (add_le_add (hx.2 i) (mul_le_of_le_one_right (abs_nonneg _) (radial_bound _ _)))
  have hs : |∑ i, drift u i x ^ 2| ≤ ∑ _i : Fin 3, (C + |Z k|) ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  have hn : nuclearPotential R Z x = rest x + -Z k / ‖x - R k‖ :=
    (Finset.sum_erase_add _ (fun j => -Z j / ‖x - R j‖) (Finset.mem_univ k)).symm
  rw [hn, remove_pole hu hreg (show x ≠ R k from fun h => hreg ⟨k, h.symm⟩) (Z k),
    show ∀ p q : ℝ, p + q + E - (rest x + p) = q + E - rest x by intros; ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add_left ?_ _)) hrest.le)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add hx.1 hs)) (by norm_num)

end

end DFT.Continuum.General.Inversion.Molecular
