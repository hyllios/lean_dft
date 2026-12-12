/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.AtomicThreshold
import QM.Schrodinger.HVZ.FormRellich

/-!
# First-order ground-state equations on the full atomic form domain

The hydrogen form shifted by one half is a sum of squares. Its zero set
consists of the states satisfying all three first-order equations in L².
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section

private def cosine (i : Fin 3) (x : Space 3) : ℝ := inner ℝ (Space.basis i) x / ‖x‖

private lemma cosine_bound (i : Fin 3) : MemLp (fun x => (cosine i x : ℂ)) ⊤ volume := by
  have hm : Measurable (cosine i) := ((continuous_const.inner continuous_id).measurable.div continuous_norm.measurable)
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable 1
  filter_upwards with x
  change ‖(cosine i x : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,cosine,abs_div,abs_norm]
  by_cases hx : x = 0
  · simp [hx]
  rw [div_le_one (norm_pos_iff.mpr hx)]
  simpa only [Space.basis.norm_eq_one,one_mul] using abs_real_inner_le_norm (Space.basis i) x

/-- Multiplication by the ith component of the radial unit vector. -/
def atomicRadialMultiplier (i : Fin 3) : SpaceDHilbertSpace 3 →L[ℂ] SpaceDHilbertSpace 3 :=
  boundedMultiplier (cosine_bound i)

lemma atomicRadialMultiplier_ae (i : Fin 3) (u : SpaceDHilbertSpace 3) :
    ⇑(atomicRadialMultiplier i u) =ᵐ[volume] fun x => ((inner ℝ (Space.basis i) x / ‖x‖ : ℝ) : ℂ) * u x :=
  boundedMultiplier_ae (cosine_bound i) u

private lemma norm_square_schwartz (f : 𝓢(Space 3,ℂ)) :
    ∑ i, ‖atomicRadialMultiplier i (schwartzIncl volume f) + schwartzIncl volume (dB i f)‖^2 =
      ‖schwartzIncl volume f‖^2 +
        2*(kinForm f + potForm (molecule 1 ![0] (fun _ => 1)).potential f) := by
  let v (i : Fin 3) := atomicRadialMultiplier i (schwartzIncl volume f) + schwartzIncl volume (dB i f)
  have he (i : Fin 3) : (fun x => ‖v i x‖^2) =ᵐ[volume]
      (fun x => ‖cosine i x • f x + dB i f x‖^2) := by
    filter_upwards [Lp.coeFn_add (atomicRadialMultiplier i (schwartzIncl volume f))
      (schwartzIncl volume (dB i f)),atomicRadialMultiplier_ae i (schwartzIncl volume f),
      schwartzIncl_coe_ae f,schwartzIncl_coe_ae (dB i f)] with x ha hb hc hd
    change ‖(_ + _ : SpaceDHilbertSpace 3) x‖^2 = _
    rw [ha,Pi.add_apply,hb,hc,hd]
    rfl
  have iv (i : Fin 3) : Integrable fun x => ‖v i x‖^2 := (Lp.memLp (v i)).integrable_norm_pow (by norm_num)
  change ∑ i, ‖v i‖^2 = _
  simp_rw [norm_sq_eq_integral (v _)]
  rw [← integral_finsetSum _ (fun i _ => iv i)]
  have sumEq : (fun x => ∑ i, ‖v i x‖^2) =ᵐ[volume] (fun x => ∑ i, ‖cosine i x • f x + dB i f x‖^2) := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [integral_congr_ae sumEq]
  have h := hydrogen_ground_form_identity_basis Space.basis f
  simp only [← dB_apply] at h
  unfold cosine
  rw [h, norm_schwartzIncl_sq,kinForm,potForm,integral_finsetSum _ (fun i _ => integrable_norm_sq_schwartz (dB i f))]
  simp only [hydrogen_atomic_potential,neg_mul,integral_neg,div_eq_inv_mul]
  ring

private lemma factorization_limit {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1)
    (f : ℕ → 𝓢(Space 3,ℂ)) (hx : Tendsto (fun n => schwartzIncl volume (f n)) atTop (𝓝 u))
    (hd : ∀ i, Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop (𝓝 (formDerivative hu i))) :
    ∑ i, ‖atomicRadialMultiplier i u + formDerivative hu i‖^2 =
      ‖u‖^2 + 2*(formKinetic hu + ∫ x, (molecule 1 ![0] (fun _ => 1)).potential x * ‖u x‖^2) := by
  have component (i : Fin 3) : Tendsto (fun n => ‖atomicRadialMultiplier i (schwartzIncl volume (f n)) +
      schwartzIncl volume (dB i (f n))‖^2) atTop (𝓝 (‖atomicRadialMultiplier i u + formDerivative hu i‖^2)) :=
    (((atomicRadialMultiplier i).continuous.tendsto u |>.comp hx).add (hd i)).norm.pow 2
  let m n := ∑ i, ‖atomicRadialMultiplier i (schwartzIncl volume (f n)) + schwartzIncl volume (dB i (f n))‖^2
  have left : Tendsto m atTop (𝓝 (∑ i, ‖atomicRadialMultiplier i u + formDerivative hu i‖^2)) :=
    tendsto_finsetSum _ (fun i _ => component i)
  have formLim : Tendsto (fun n => kinForm (f n) + potForm (molecule 1 ![0] (fun _ => 1)).potential (f n))
      atTop (𝓝 (formKinetic hu + ∫ x, (molecule 1 ![0] (fun _ => 1)).potential x * ‖u x‖^2)) :=
    tendsto_molecular_form (N := 1) ![0] (fun _ => 1) hu hx hd
  have right := (hx.norm.pow 2).add (formLim.const_mul 2)
  have eq (n : ℕ) : m n = ‖schwartzIncl volume (f n)‖^2 +
      2*(kinForm (f n) + potForm (molecule 1 ![0] (fun _ => 1)).potential (f n)) :=
    norm_square_schwartz (f n)
  exact tendsto_nhds_unique (left.congr eq) right

/-- Exact factorization of the hydrogen ground-state energy form for every H¹ state. -/
theorem atomic_ground_form_identity {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1) :
    ∑ i, ‖atomicRadialMultiplier i u + formDerivative hu i‖^2 =
      ‖u‖^2 + 2*(formKinetic hu + ∫ x, (molecule 1 ![0] (fun _ => 1)).potential x * ‖u x‖^2) := by
  obtain ⟨g,b,hg,hx⟩ := exists_formSmooth_tendsto hu
  let f n := formSmooth (g n)
  have hd i : Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop (𝓝 (formDerivative hu i)) := by
    obtain ⟨v,hv,hl⟩ := smooth_derivatives hg hx i
    rwa [hv.unique (exists_formDerivative hu i).choose_spec] at hl
  exact factorization_limit hu f hx hd

/-- Each first-order ground-state equation holds for a state attaining the atomic threshold. -/
theorem atomic_ground_equations {u : SpaceDHilbertSpace 3} (hu : u ∈ SobolevSubmodule 3 1)
    (h : formKinetic hu + (∫ x, (molecule 1 ![0] (fun _ => 1)).potential x * ‖u x‖^2) = -(1/2)*‖u‖^2)
    (i : Fin 3) : formDerivative hu i = -atomicRadialMultiplier i u := by
  have sum := atomic_ground_form_identity hu
  rw [h] at sum
  have single : ‖atomicRadialMultiplier i u + formDerivative hu i‖^2 ≤
      ∑ j, ‖atomicRadialMultiplier j u + formDerivative hu j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖atomicRadialMultiplier j u + formDerivative hu j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [sum] at single
  have hz : atomicRadialMultiplier i u + formDerivative hu i = 0 :=
    norm_eq_zero.mp (by nlinarith only [single])
  exact eq_neg_of_add_eq_zero_right hz

end
end QM.Dispersion
