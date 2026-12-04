/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SturmLiouville.FormDomain
import ForMathlib.Analysis.SturmLiouville.Oscillation

/-!
# Courant's nodal domain theorem for the Dirichlet form on the unit interval

A weak eigenfunction for a continuous potential has a classical representative with the same
values on the closed interval. Sturm oscillation then gives its number of interior zeros.
Different components of the nonzero set have different numbers of zeros to their left.

## Main results

* `SturmLiouville.IsWeakDirichletEigen.exists_classical` identifies weak eigenfunctions with
  classical solutions on the interval.
* `SturmLiouville.exists_eigenvalues_courant` bounds the number of nodal domains at index
  `n` by `n + 1` for the whole weak Dirichlet spectrum.
-/

namespace SturmLiouville

open Set MeasureTheory Filter Topology
open Sobolev (MemH10)

/-- Dirichlet eigenpair in the variational formulation on the real space `H¹₀(0,1)`. -/
def IsWeakDirichletEigen (W : C01) (e : ℝ) (y : ℝ → ℝ) : Prop :=
  MemH10 y ∧ (∃ x ∈ Ioo (0 : ℝ) 1, y x ≠ 0) ∧ ∀ φ, MemH10 φ →
    ∫ t, deriv y t * deriv φ t ∂vol01 = ∫ t, (e - iccExt W t) * y t * φ t ∂vol01

private lemma formDomain_of_mem_Dom {y : ℝ → ℝ} (hy : y ∈ Dom) : MemH10 y :=
  ⟨ContDiffOn.absolutelyContinuousOnInterval
    ((hy.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn),
    hy.2.1, hy.2.2, integrable_of_continuous ((cont_deriv_of_mem hy).pow 2)⟩

private lemma form_ibp {u v : ℝ → ℝ} (hu : MemH10 u) (hv : v ∈ Dom) :
    ∫ t, deriv u t * deriv v t ∂vol01 = -∫ t, u t * deriv (deriv v) t ∂vol01 := by
  have hc : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp hv.1).2.2
  have h := hu.1.integral_mul_deriv_eq_deriv_mul
    (ContDiffOn.absolutelyContinuousOnInterval hc.contDiffOn)
  rw [hu.2.1, hu.2.2.1, zero_mul, zero_mul, sub_zero, zero_sub] at h
  rw [integral_vol01, integral_vol01]
  linarith

private lemma poisson_dirichlet {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ z ∈ Dom, deriv (deriv z) = f := by
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have dF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun x => (dF x).differentiableAt, (funext fun x => (dF x).deriv) ▸ hf⟩
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, F t
  have dP (x : ℝ) : HasDerivAt P (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hF.continuous.intervalIntegrable _ _)
      hF.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuous.continuousAt
  let z (x : ℝ) := P x - x * P 1
  have dz (x : ℝ) : HasDerivAt z (F x - P 1) x := by
    simpa [z, Pi.sub_def, id_def] using (dP x).sub ((hasDerivAt_id x).mul_const (P 1))
  have dz' : deriv z = fun x => F x - P 1 := funext fun x => (dz x).deriv
  have hz : ContDiff ℝ 2 z := by
    rw [two_eq_one_add_one, contDiff_succ_iff_deriv, dz']
    exact ⟨fun x => (dz x).differentiableAt, by norm_num, hF.sub contDiff_const⟩
  refine ⟨z, ⟨hz, by simp [z, P], by simp [z]⟩, ?_⟩
  rw [dz']
  exact funext fun x => ((dF x).sub_const (P 1)).deriv

/-- Integration by parts gives the weak equation for every classical eigenfunction. -/
theorem IsDirichletEigen.weak {W : C01} {e : ℝ} {y : ℝ → ℝ} (hy : IsDirichletEigen W e y) :
    IsWeakDirichletEigen W e y := by
  refine ⟨formDomain_of_mem_Dom hy.1, hy.2.1, fun φ hφ => ?_⟩
  rw [show (fun t => deriv y t * deriv φ t) = (fun t => deriv φ t * deriv y t) by
    funext; ring, form_ibp hφ hy.1, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  have h := hy.2.2 t (Ioo_subset_Icc_self ht)
  nlinarith [congrArg (· * φ t) h]

/-- Every weak eigenfunction agrees on the closed interval with a classical eigenfunction. -/
theorem IsWeakDirichletEigen.exists_classical {W : C01} {e : ℝ} {y : ℝ → ℝ}
    (hy : IsWeakDirichletEigen W e y) :
    ∃ z, IsDirichletEigen W e z ∧ EqOn y z (Icc 0 1) := by
  obtain ⟨hform, hnonzero, hweak⟩ := hy
  have hcont : ContinuousOn y (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using hform.1.continuousOn
  let Y : C01 := ⟨_, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : iccExt Y t = y t := by
    simp [iccExt, projIcc_of_mem _ ht, Y]
  let f (t : ℝ) := (iccExt W t - e) * iccExt Y t
  obtain ⟨z, hz, hzz⟩ := poisson_dirichlet (((continuous_iccExt W).sub continuous_const).mul
    (continuous_iccExt Y) : Continuous f)
  have heq : EqOn (iccExt Y) z (Ioo 0 1) := by
    -- A Dirichlet test with prescribed second derivative detects the residual.
    have hh := eq_zero_of_integral ((continuous_iccExt Y).sub hz.1.continuous) (fun φ hφ => ?_)
    · exact fun t ht => sub_eq_zero.mp (hh t ht)
    obtain ⟨v, hv, hvv⟩ := poisson_dirichlet hφ.1.continuous
    have hytest := hweak v (formDomain_of_mem_Dom hv)
    rw [form_ibp hform hv, hvv] at hytest
    have hztest := form_ibp (formDomain_of_mem_Dom hv) hz
    rw [hzz] at hztest
    simp_rw [mul_comm (deriv v _) (deriv z _)] at hztest
    rw [form_ibp (formDomain_of_mem_Dom hz) hv, hvv, neg_inj] at hztest
    have hright : (∫ t, (e - iccExt W t) * y t * v t ∂vol01) =
        -(∫ t, v t * f t ∂vol01) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [show f t = (iccExt W t - e) * y t by simp only [f, hY t (Ioo_subset_Icc_self ht)]]
      ring
    have hleft : (∫ t, iccExt Y t * φ t ∂vol01) = ∫ t, y t * φ t ∂vol01 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [hY t (Ioo_subset_Icc_self ht)]
    simp_rw [Pi.sub_apply, sub_mul]
    rw [integral_sub (f := fun t => iccExt Y t * φ t) (g := fun t => z t * φ t)
      (integrable_of_continuous ((continuous_iccExt Y).mul hφ.1.continuous))
      (integrable_of_continuous (hz.1.continuous.mul hφ.1.continuous)), hleft]
    change (∫ t, z t * φ t ∂vol01) = ∫ t, v t * f t ∂vol01 at hztest
    linarith
  have hall := heq.closure (continuous_iccExt Y) hz.1.continuous
  rw [closure_Ioo zero_ne_one] at hall
  have hyz : EqOn y z (Icc 0 1) := fun t ht => (hY t ht).symm.trans (hall ht)
  refine ⟨z, ⟨hz, ?_, fun t ht => ?_⟩, hyz⟩
  · obtain ⟨t, ht, h⟩ := hnonzero
    exact ⟨t, ht, hyz (Ioo_subset_Icc_self ht) ▸ h⟩
  · rw [hzz]
    change -((iccExt W t - e) * iccExt Y t) + _ = _
    rw [hall ht]
    ring

/-- Nodal domains of a real function on the open unit interval. -/
noncomputable def nodalDomains (y : ℝ → ℝ) : Set (Set ℝ) :=
  (fun x => connectedComponentIn {t ∈ Ioo (0 : ℝ) 1 | y t ≠ 0} x) ''
    {t ∈ Ioo (0 : ℝ) 1 | y t ≠ 0}

/-- Count components by the number of interior zeros to their left. -/
private lemma nodalDomains_encard_le {y : ℝ → ℝ} {n : ℕ}
    (hn : {t ∈ Ioo (0 : ℝ) 1 | y t = 0}.encard = n) :
    (nodalDomains y).encard ≤ (n + 1 : ℕ) := by
  classical
  let U := {t ∈ Ioo (0 : ℝ) 1 | y t ≠ 0}
  let Z := {t ∈ Ioo (0 : ℝ) 1 | y t = 0}
  have hfin : Z.Finite := finite_of_encard_eq_coe hn
  let zeros := hfin.toFinset
  have hc : zeros.card = n := by
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hn
  let left (x : ℝ) := zeros.filter (· < x)
  have same {x z : ℝ} (hx : x ∈ U) (hz : z ∈ U) (hxz : x ≤ z)
      (heq : (left x).card = (left z).card) :
      connectedComponentIn U x = connectedComponentIn U z := by
    have hsub : left x ⊆ left z :=
      Finset.monotone_filter_right zeros fun a _ (ha : a < x) => ha.trans_le hxz
    have he : left x = left z := Finset.eq_of_subset_of_card_le hsub heq.ge
    have hseg : Icc x z ⊆ U := by
      intro t ht
      refine ⟨⟨hx.1.1.trans_le ht.1, ht.2.trans_lt hz.1.2⟩, fun hzero => ?_⟩
      have htZ : t ∈ Z := ⟨⟨hx.1.1.trans_le ht.1, ht.2.trans_lt hz.1.2⟩, hzero⟩
      have htz : t < z := lt_of_le_of_ne ht.2 (by rintro rfl; exact hz.2 hzero)
      have hr : t ∈ left z := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr htZ, htz⟩
      rw [← he] at hr
      exact (not_lt_of_ge ht.1) (Finset.mem_filter.mp hr).2
    exact connectedComponentIn_eq
      (isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, hxz⟩ hseg ⟨hxz, le_rfl⟩)
  choose rep hrep using fun D : nodalDomains y => D.property
  let idx (D : nodalDomains y) : Fin (n + 1) :=
    ⟨(left (rep D)).card, Nat.lt_succ_of_le ((Finset.card_filter_le zeros (· < rep D)).trans hc.le)⟩
  have inj : Function.Injective idx := by
    intro D F h
    have heq : (left (rep D)).card = (left (rep F)).card := congrArg Fin.val h
    apply Subtype.ext
    rw [← (hrep D).2, ← (hrep F).2]
    rcases le_total (rep D) (rep F) with hle | hle
    · exact same (hrep D).1 (hrep F).1 hle heq
    · exact (same (hrep F).1 (hrep D).1 hle heq.symm).symm
  simpa only [ENat.card_eq_coe_fintype_card (α := Fin (n + 1)), Fintype.card_fin,
    ENat.card_coe_set_eq] using ENat.card_le_card_of_injective inj

/-- **Courant's nodal domain theorem on the interval.** The increasing enumeration of the
weak Dirichlet spectrum starts at index zero. Each eigenfunction at index `n` has at most
`n + 1` connected components of its nonzero set inside the walls. -/
theorem exists_eigenvalues_courant (W : C01) :
    ∃ E : ℕ → ℝ, StrictMono E ∧ Tendsto E atTop atTop ∧
      (∀ e, (∃ y, IsWeakDirichletEigen W e y) ↔ ∃ n, e = E n) ∧
      ∀ n y, IsWeakDirichletEigen W (E n) y → (nodalDomains y).encard ≤ (n + 1 : ℕ) := by
  obtain ⟨E, hmono, htop, hspectrum, hzeros⟩ := exists_eigenvalues_oscillation W
  refine ⟨E, hmono, htop, fun e => ?_, fun n y hy => ?_⟩
  · rw [← hspectrum]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, _⟩ := hy.exists_classical
      exact ⟨z, hz⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, hy.weak⟩
  · obtain ⟨z, hz, heq⟩ := hy.exists_classical
    apply nodalDomains_encard_le
    have hset : {t ∈ Ioo (0 : ℝ) 1 | y t = 0} = {t ∈ Ioo (0 : ℝ) 1 | z t = 0} := by
      ext t
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro ht
      rw [heq (Ioo_subset_Icc_self ht)]
    rw [hset]
    exact hzeros n z hz

end SturmLiouville
