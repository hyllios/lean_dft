/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.AtomicGroundUniqueness
import QM.Schrodinger.HVZ.MinMaxEigen
import QM.Schrodinger.HVZ.Zhislin
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# A uniform gap above the hydrogen 1s orbital

A positive rank-one perturbation lifts the 1s ground energy and preserves the
essential spectrum. A variational level at the original energy would have to
be attained, contradicting uniqueness.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "R" => (![(0 : EuclideanSpace ℝ (Fin 3))])
local notation "Q" => (molecule 1 R (fun _ => 1))
private noncomputable abbrev atomicOperator := (Q).hamiltonianOperator.closure

private lemma domain_h1 (x : atomicOperator.domain) : (x : (Q).HS) ∈ SobolevSubmodule 3 1 := by
  apply SobolevSubmodule.antitone 3 (show (1:ℝ) ≤ 2 by norm_num)
  rw [← (Q).coulombSumHamiltonian_closure_domain _ (molecule_potential R (fun _ => 1) 1)]
  exact x.property

private lemma lifted_formula (w : (Q).HS) (x : atomicOperator.domain) :
    (inner ℂ (x : (Q).HS) (atomicOperator.shiftOne w 1 x)).re =
      (inner ℂ (x : (Q).HS) (atomicOperator x)).re + ‖inner ℂ w (x : (Q).HS)‖^2 := by
  rw [LinearPMap.shiftOne_apply,inner_add_right,Complex.add_re,inner_smul_right,inner_smul_right,
    ← inner_conj_symm (x : (Q).HS) w,Complex.mul_conj]
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private lemma lifted_strict (w : (Q).HS) (hw : ⇑w =ᵐ[volume] fun x => (slater 0 x : ℂ))
    (hw0 : w ≠ 0) (x : atomicOperator.domain) (hx : ‖(x : (Q).HS)‖ = 1) :
    -(1/2) < (inner ℂ (x : (Q).HS) (atomicOperator.shiftOne w 1 x)).re := by
  have low := formEnergy_mul_le (molecule_formValues_bddBelow R (fun _ => 1) 1) x
  change molEnergy 1 R (fun _ => 1) * _ ≤ _ at low
  rw [hydrogen_atomic_ground_energy,hx,one_pow,mul_one] at low
  rw [lifted_formula]
  by_contra! hle
  have hz : inner ℂ w (x : (Q).HS) = 0 := norm_eq_zero.mp (by nlinarith only [hle,low])
  have ht := molecular_form_eq_expectation R (fun _ => 1) x (domain_h1 x)
  obtain ⟨c,hc⟩ := atomic_ground_form_unique (domain_h1 x) (ht.trans (by
    rw [hx,one_pow,mul_one]; linarith only [hle,low,sq_nonneg ‖inner ℂ w (x : (Q).HS)‖]))
  have xc : (x : (Q).HS) = c • w := by
    apply Lp.ext
    filter_upwards [hc,hw,Lp.coeFn_smul c w] with y he hwy hs
    rw [hs,Pi.smul_apply,hwy,he,smul_eq_mul]
  rw [xc,inner_smul_right,mul_eq_zero] at hz
  have cz := hz.resolve_right (mt inner_self_eq_zero.mp hw0)
  rw [xc,cz,zero_smul,norm_zero] at hx
  exact zero_ne_one hx

private lemma lifted_gap_domain (w : (Q).HS) (hw : ⇑w =ᵐ[volume] fun x => (slater 0 x : ℂ))
    (hw0 : w ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : atomicOperator.domain, (-(1/2)+δ)*‖(x : (Q).HS)‖^2 ≤
      (inner ℂ (x : (Q).HS) (atomicOperator x)).re + ‖inner ℂ w (x : (Q).HS)‖^2 := by
  let B := atomicOperator.shiftOne w 1
  let s := molEnergy 0 R (fun _ => 1)
  have sa := isSelfAdjoint_molecule R (fun _ => 1) 1
  have sb := atomicOperator.isSelfAdjoint_shiftOne w 1 sa
  have hs : PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum sb ⊆ Set.Ici s := by
    rw [atomicOperator.essSpectrum_shiftOne w 1 sa]
    exact essSpectrum_subset_Ici R (fun _ => 1) 0
  have se : -(1/2) < s := by
    have h := molEnergy_one_lt_zero R (fun _ => (1:ℝ)) (by simp)
    rwa [hydrogen_atomic_ground_energy] at h
  have strict (x : B.domain) (hx : ‖(x : (Q).HS)‖ = 1) : -(1/2) < (inner ℂ (x : (Q).HS) (B x)).re :=
    lifted_strict w hw hw0 x hx
  obtain ⟨d⟩ := LinearPMap.exists_variationalStep 0 sb hs (fun x hx => (strict x hx).le)
  have gt : -(1/2) < d.level := by
    by_cases h : d.level < s
    · obtain ⟨_,x,hx,_,he⟩ := d.next h
      have hh := strict x hx
      rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hx] at hh
      simpa using hh
    · exact se.trans_le (le_of_not_gt h)
  refine ⟨d.level-(-(1/2)),sub_pos.mpr gt,fun x => ?_⟩
  have lo (y : B.domain) (hy : ‖(y : (Q).HS)‖ = 1) := d.lower y hy (fun i => by have := i.isLt; have := d.count_le; omega)
  have out := LinearPMap.mul_norm_sq_le_of_unit lo x
  rw [← lifted_formula]
  convert out using 1
  ring

private lemma slater_norm_sq (w : (Q).HS) (hw : ⇑w =ᵐ[volume] fun x => (slater 0 x : ℂ)) :
    ‖w‖ ^ 2 = Real.pi := by
  let b := Space.basis (d := 3)
  have he : (fun x => ‖w x‖^2) =ᵐ[volume] fun x => Real.exp (-2*‖b.repr x‖) := by
    filter_upwards [hw] with x hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs,slater,abs_of_pos (Real.exp_pos _)]
    simp only [sub_zero,LinearIsometryEquiv.norm_map,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [norm_sq_eq_integral,integral_congr_ae he,b.measurePreserving_repr.integral_comp
    b.repr.toHomeomorph.measurableEmbedding (fun y => Real.exp (-2*‖y‖))]
  have h := Kato.integral_exp_neg_mul_norm (by norm_num : (0:ℝ) < 2)
  simpa only [neg_mul] using h.trans (show 8*Real.pi/2^3 = Real.pi by ring)

/-- A positive separation from −1/2 on the orthogonal complement of the 1s
orbital, expressed as a quadratic-form estimate for every H¹ wavefunction. -/
theorem hydrogen_atomic_form_gap :
    ∃ (w : SpaceDHilbertSpace 3) (δ : ℝ), ‖w‖ = 1 ∧
      (⇑w =ᵐ[volume] fun x => ((slater 0 x / Real.sqrt Real.pi : ℝ) : ℂ)) ∧ 0 < δ ∧
      ∀ (u : SpaceDHilbertSpace 3) (hu : u ∈ SobolevSubmodule 3 1),
        (-(1/2)+δ)*‖u‖^2 ≤ formKinetic hu +
          (∫ x, (Q).potential x * ‖u x‖^2) + δ*‖inner ℂ w u‖^2 := by
  obtain ⟨w,hw0,hw,he⟩ := atomic_ground_eigenvector
  obtain ⟨δ,hδ,base⟩ := lifted_gap_domain (w : (Q).HS) hw hw0
  let r := ‖(w : (Q).HS)‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hrπ : r = Real.sqrt Real.pi := by
    rw [← slater_norm_sq _ hw, Real.sqrt_sq (norm_nonneg _)]
  let v : atomicOperator.domain := ((r⁻¹ : ℝ) : ℂ) • w
  have hv : ‖(v : (Q).HS)‖ = 1 := by
    simp only [v,Submodule.coe_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv]
    rw [abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hr]
  have hve : atomicOperator v = ((-(1/2) : ℝ) : ℂ) • (v : (Q).HS) := by
    simp only [v,LinearPMap.map_smul,Submodule.coe_smul,he,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    exact smul_comm _ _ _
  have low (x : atomicOperator.domain) (hx : inner ℂ (v : (Q).HS) (x : (Q).HS) = 0) :
      (-(1/2)+δ)*‖(x : (Q).HS)‖^2 ≤ (inner ℂ (x : (Q).HS) (atomicOperator x)).re := by
    simp only [v,Submodule.coe_smul,inner_smul_left,Complex.conj_ofReal,mul_eq_zero] at hx
    have hz := hx.resolve_left (by exact_mod_cast inv_ne_zero hr)
    simpa only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using base x
  have lower := atomicOperator.form_gap_of_orthogonal
    (LinearPMap.IsSelfAdjoint.isSymmetric (isSelfAdjoint_molecule R (fun _ => 1) 1)) v hv hve low
  refine ⟨v,δ,hv,?_,hδ,fun u hu => ?_⟩
  · filter_upwards [hw,Lp.coeFn_smul ((r⁻¹ : ℝ) : ℂ) (w : (Q).HS)] with x hwx hx
    change (((r⁻¹ : ℝ) : ℂ) • (w : (Q).HS)) x = _
    rw [hx,Pi.smul_apply,hwx,hrπ,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_inv,div_eq_inv_mul]
  obtain ⟨g,b,hg,hx⟩ := exists_formSmooth_tendsto hu
  let f n := formSmooth (g n)
  change Tendsto (fun n => schwartzIncl volume (f n)) atTop (𝓝 u) at hx
  have hd i : Tendsto (fun n => schwartzIncl volume (dB i (f n))) atTop (𝓝 (formDerivative hu i)) := by
    obtain ⟨v,hv,hl⟩ := smooth_derivatives hg hx i
    rwa [hv.unique (exists_formDerivative hu i).choose_spec] at hl
  have hf := tendsto_molecular_form (N := 1) R (fun _ => 1) hu hx hd
  apply le_of_tendsto_of_tendsto' ((hx.norm.pow 2).const_mul _) (hf.add (((tendsto_const_nhds (x := (v : (Q).HS))).inner hx).norm.pow 2 |>.const_mul δ))
  intro n
  let y := (Q).schwartzDom _ (molecule_potential R (fun _ => 1) 1) (f n)
  let x : atomicOperator.domain := ⟨y.val,(Q).hamiltonianOperator.le_closure.1 y.property⟩
  have h := lower x
  have he : atomicOperator x = (Q).hamiltonianOperator y := ((Q).hamiltonianOperator.le_closure.2 rfl).symm
  rw [he] at h
  change _ ≤ (inner ℂ (schwartzIncl volume (f n)) ((Q).hamiltonianOperator ((Q).schwartzDom _ (molecule_potential ..) (f n)))).re + _ at h
  rw [(Q).form_schwartz _ (molecule_m ..) (molecule_potential ..) (f n)] at h
  exact h

end QM.Dispersion
