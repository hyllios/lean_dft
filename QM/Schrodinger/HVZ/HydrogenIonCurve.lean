/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Real.Pi.Bounds
import QM.Schrodinger.HVZ.HydrogenIon
import QM.Schrodinger.HVZ.HydrogenIonBarta
import QM.Schrodinger.HVZ.SchwartzCore

/-!
# Equilibrium of the hydrogen molecular ion

Hardy's inequality controls displacements of the two Coulomb singularities
uniformly on low-energy trials. Two-centre square completion controls both
ends of the curve and confines every minimizer to (1, 5) bohr.
-/

namespace QM.Schrodinger.HVZ
open MeasureTheory Filter Set SchwartzMap QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace
local notation "X" => Space 3
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "F" => 𝓢(X,ℂ)

private noncomputable def axis (a : ℝ) : E := EuclideanSpace.single 0 a
private noncomputable def site (a : ℝ) : X := Space.basis.repr.symm (axis a)
private noncomputable def nuclei (R : ℝ) : Fin 2 → E := ![axis (-(R/2)),axis (R/2)]
private noncomputable abbrev ion (R : ℝ) := molecule 1 (nuclei R) (fun _ => 1)
private noncomputable def electronic (R : ℝ) := molEnergy 1 (nuclei R) (fun _ => 1)

/-- Clamped-proton energy of H₂⁺ for a positive separation in bohr. -/
noncomputable def hydrogenIonEnergy (R : ℝ) : ℝ := electronic R + 1/R

private lemma site_dist (a b : ℝ) : ‖site a-site b‖ = |a-b| := by
  rw [site,site,← map_sub,LinearIsometryEquiv.norm_map,axis,axis,← PiLp.single_sub]
  simp

private lemma one_pos (x : X) : pos (0 : Fin 1) x = Space.basis.repr x := by
  ext j
  fin_cases j <;> simp [pos,coord,idx,Space.basis_inner] <;> rfl

private lemma potential_eq (R : ℝ) (x : X) :
    (ion R).potential x = -(‖x-site (-(R/2))‖⁻¹ + ‖x-site (R/2)‖⁻¹) := by
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun p =>
    (lt_irrefl p.1.1) ((Subsingleton.elim p.1.2 p.1.1) ▸ p.2)⟩
  have d (a : ℝ) : ‖Space.basis.repr x-axis a‖ = ‖x-site a‖ := by
    rw [← Space.basis.repr.norm_map (x-site a),map_sub,site,LinearIsometryEquiv.apply_symm_apply]
  simp only [ion,molecule_potential_eq,molecularPotential,Fin.sum_univ_one,Fin.sum_univ_two,
    Finset.sum_empty,Finset.univ_eq_empty,add_zero,one_pos,nuclei,Matrix.cons_val_zero,Matrix.cons_val_one,d]
  ring

private lemma upper (R : ℝ) : electronic R ≤ -(1/2) := by
  obtain ⟨u,hu,ha⟩ := slater_hamiltonian_graph (ion R) _ (molecule_potential ..) rfl
    (site (-(R/2))) (site (R/2)) (potential_eq R)
  let v : SpaceDHilbertSpace 3 := u
  let w := (ion R).hamiltonianOperator.closure u
  have hn : v ≠ 0 := by
    intro hz
    change ⇑v =ᵐ[volume] _ at hu
    rw [hz] at hu
    obtain ⟨x,hx⟩ := hu.exists
    exact Complex.exp_ne_zero (-((‖x-site (-(R/2))‖:ℝ):ℂ)) (by simpa [slater] using hx.symm)
  have h := formEnergy_mul_le (molecule_formValues_bddBelow (nuclei R) (fun _ => 1) 1) u
  change electronic R * ‖v‖^2 ≤ (inner ℂ v w).re at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  apply h.trans
  rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re (L2.integrable_inner (𝕜 := ℂ) v w),
    norm_sq_eq_integral,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) v w).re
    (((Lp.memLp v).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)).const_mul _)
  filter_upwards [hu,ha] with x hx hy
  change v x = _ at hx
  change w x = _ at hy
  simp only [hx,hy,RCLike.inner_apply,RCLike.re_eq_complex_re,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hs : 0 ≤ slater (site (-(R/2))) x := (Real.exp_pos _).le
  nlinarith only [mul_nonneg (div_nonneg hs (norm_nonneg (x-site (R/2)))) hs]

private lemma partial_dist (a x : X) : partialSqOf Space.basis Finset.univ a x = ‖x-a‖^2 := by
  simpa only [partialSqOf,sub_zero] using partialSqOf_univ_zero Space.basis (x-a)

private noncomputable def attraction (a : X) (f : F) (x : X) := ‖f x‖^2 / ‖x-a‖
private noncomputable def squareWeight (a : X) (f : F) (x : X) := ‖f x‖^2 / ‖x-a‖^2

private lemma sq_int (a : X) (f : F) : Integrable (squareWeight a f) := by
  unfold squareWeight
  simpa only [partial_dist] using integrable_norm_sq_div_partialSqOf Space.basis Finset.univ a (by simp) f

private lemma hardy (a : X) (f : F) : (∫ x, squareWeight a f x) ≤ 8*kinForm f := by
  have h := hardy_inequality_partialSqOf Space.basis Finset.univ a (by simp) f
  simp only [partial_dist,← dB_apply] at h
  rw [integral_finsetSum _ (fun i _ => integrable_norm_sq_schwartz (dB i f))] at h
  norm_num [kinForm,squareWeight] at h ⊢
  linarith only [h]

private lemma young (a : X) (f : F) (x : X) :
    attraction a f x ≤ (1/32)*squareWeight a f x + 8*‖f x‖^2 := by
  simp only [attraction,squareWeight,div_eq_mul_inv,← inv_pow]
  nlinarith only [sq_nonneg (‖f x‖*‖x-a‖⁻¹-16*‖f x‖)]

private lemma attr_int (a : X) (f : F) : Integrable (attraction a f) := by
  apply (((sq_int a f).const_mul (1/32:ℝ)).add ((integrable_norm_sq_schwartz f).const_mul 8)).mono'
  · exact ((f.continuous.norm.pow 2).measurable.div (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (by unfold attraction; positivity : 0 ≤ attraction a f x)]
  exact young a f x

private lemma pot (R : ℝ) (f : F) : potForm (ion R).potential f =
    -((∫ x, attraction (site (-(R/2))) f x)+(∫ x, attraction (site (R/2)) f x)) := by
  rw [← integral_add (attr_int _ _) (attr_int _ _),← integral_neg]
  simp only [potForm,potential_eq,attraction,neg_mul,add_mul,div_eq_inv_mul]

private lemma coercive (R : ℝ) (f : F) (hn : (∫ x, ‖f x‖^2) = 1) :
    kinForm f/2-16 ≤ kinForm f + potForm (ion R).potential f := by
  have b (a : X) : (∫ x, attraction a f x) ≤ kinForm f/4+8 := by
    have h := integral_mono (attr_int a f) (((sq_int a f).const_mul (1/32:ℝ)).add
      ((integrable_norm_sq_schwartz f).const_mul 8)) (young a f)
    simp only [Pi.add_apply] at h
    rw [integral_add ((sq_int a f).const_mul _) ((integrable_norm_sq_schwartz f).const_mul _),
      integral_const_mul,integral_const_mul,hn] at h
    linarith only [h,hardy a f]
  rw [pot]
  linarith only [b (site (-(R/2))),b (site (R/2))]

private lemma shift_bound (a b : X) (f : F) :
    (∫ x, attraction a f x) - (∫ x, attraction b f x) ≤ ‖a-b‖*(8*kinForm f) := by
  have h : ∀ᵐ x, attraction a f x - attraction b f x ≤
      (‖a-b‖/2)*(squareWeight a f x+squareWeight b f x) := by
    filter_upwards [Measure.ae_ne (volume : Measure X) a,Measure.ae_ne (volume : Measure X) b] with x ha hb
    have u := norm_pos_iff.mpr (sub_ne_zero.mpr ha)
    have v := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
    have tri := norm_sub_norm_le (x-b) (x-a)
    rw [sub_sub_sub_cancel_left] at tri
    have key : ‖x-a‖⁻¹-‖x-b‖⁻¹ ≤ ‖a-b‖/2*((‖x-a‖⁻¹)^2+(‖x-b‖⁻¹)^2) := by
      have q := mul_le_mul_of_nonneg_right tri (by positivity : 0 ≤ ‖x-a‖⁻¹*‖x-b‖⁻¹)
      rw [show (‖x-b‖-‖x-a‖)*(‖x-a‖⁻¹*‖x-b‖⁻¹) = ‖x-a‖⁻¹-‖x-b‖⁻¹ by field_simp] at q
      nlinarith only [q,mul_nonneg (norm_nonneg (a-b)) (sq_nonneg (‖x-a‖⁻¹-‖x-b‖⁻¹))]
    simp only [attraction,squareWeight,div_eq_mul_inv,← inv_pow]
    linarith only [mul_le_mul_of_nonneg_left key (sq_nonneg ‖f x‖)]
  have q := integral_mono_ae ((attr_int a f).sub (attr_int b f)) (((sq_int a f).add (sq_int b f)).const_mul _) h
  simp only [Pi.sub_apply,Pi.add_apply] at q
  rw [integral_sub (attr_int a f) (attr_int b f),integral_const_mul,integral_add (sq_int a f) (sq_int b f)] at q
  exact q.trans ((mul_le_mul_of_nonneg_left (add_le_add (hardy a f) (hardy b f)) (by positivity : 0 ≤ ‖a-b‖/2)).trans_eq (by ring))

private lemma electronic_le (R T : ℝ) : electronic R - 256*|R-T| ≤ electronic T := by
  apply le_molEnergy_of_schwartz
  intro f hn
  change _ ≤ kinForm f + potForm (ion T).potential f
  by_cases hk : kinForm f ≤ 32
  · have h := form_ge_molEnergy (nuclei R) (fun _ => 1) 1 f
    change electronic R * (∫ x, ‖f x‖^2) ≤ kinForm f + potForm (ion R).potential f at h
    rw [hn,pot] at h
    rw [pot]
    have l := shift_bound (site (-(T/2))) (site (-(R/2))) f
    have r := shift_bound (site (T/2)) (site (R/2)) f
    rw [site_dist,show -(T/2) - -(R/2) = (R-T)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
    rw [site_dist,abs_sub_comm,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at r
    linarith only [l,r,h,mul_le_mul_of_nonneg_right hk (abs_nonneg (R-T))]
  · linarith only [upper R,coercive T f hn,abs_nonneg (R-T),hk]

/-- The clamped energy is continuous for positive separations. -/
theorem hydrogenIonEnergy_continuous : ContinuousOn hydrogenIonEnergy (Ioi 0) := by
  have lip : LipschitzWith 256 electronic := by
    apply LipschitzWith.of_dist_le_mul
    intro R T
    simp only [Real.dist_eq,abs_le]
    norm_num
    have q := electronic_le T R
    rw [abs_sub_comm] at q
    constructor <;> linarith only [q,electronic_le R T]
  exact lip.continuous.continuousOn.add (continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h))

/-- Certified variational upper bound, in hartree, at two bohr. -/
theorem hydrogenIonEnergy_two : hydrogenIonEnergy 2 < -0.5537 := by
  have eq : nuclei 2 = hydrogenIonNuclei := by norm_num [nuclei,axis,hydrogenIonNuclei]
  unfold hydrogenIonEnergy electronic
  rw [eq]
  exact hydrogenIon_binding_bound

private lemma separation {R : ℝ} (hr : 0 < R) :
    ‖site (-(R/2))-site (R/2)‖ = R := by
  rw [site_dist,show -(R/2)-R/2 = -R by ring,abs_neg,abs_of_pos hr]

private lemma electronic_lower {R : ℝ} (hr : 0 < R) :
    -min 2 (2*(R/4+(if 6 ≤ R then 0.75 else 1+0.6/R))/R) ≤ electronic R := by
  apply le_molEnergy_of_schwartz
  intro f hn
  change _ ≤ kinForm f + potForm (ion R).potential f
  rw [pot]
  unfold attraction
  linarith only [IonBarta.form_lower hr (separation hr) f hn (attr_int _ _) (attr_int _ _)]

private lemma united_lower {R : ℝ} (hr : 0 < R) : -2 ≤ electronic R :=
  (neg_le_neg (min_le_left ..)).trans (electronic_lower hr)

/-- The proton repulsion diverges at collision while the electronic energy
is bounded below uniformly in the two nuclear positions. -/
theorem hydrogenIonEnergy_collision : Tendsto hydrogenIonEnergy (𝓝[>] 0) atTop := by
  have lim : Tendsto (fun R : ℝ => -2 + R⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_inv_nhdsGT_zero
  apply tendsto_atTop_mono' _ _ lim
  filter_upwards [self_mem_nhdsWithin] with R hr
  rw [hydrogenIonEnergy,one_div]
  exact add_le_add (united_lower hr) le_rfl

private lemma tail_lower {R : ℝ} (hr : 6 ≤ R) :
    -(1/2) - 1/(2*R) ≤ hydrogenIonEnergy R := by
  have hp : 0 < R := by linarith
  have h := (neg_le_neg (min_le_right ..)).trans (electronic_lower hp)
  simp only [hr,ite_true] at h
  unfold hydrogenIonEnergy
  apply le_trans _ (add_le_add_left h (1/R))
  exact le_of_eq (by field_simp; ring)

/-- Uniform lower bound including proton repulsion. -/
theorem hydrogenIonEnergy_lower {R : ℝ} (hr : 0 < R) :
    -(1/2) - 1/R - Real.pi^2/8/R^2 ≤ hydrogenIonEnergy R := by
  by_cases h : 6 ≤ R
  · apply le_trans _ (tail_lower h)
    field_simp
    nlinarith [sq_nonneg Real.pi]
  have low := (neg_le_neg (min_le_right ..)).trans (electronic_lower hr)
  simp only [h,ite_false] at low
  unfold hydrogenIonEnergy
  apply le_trans _ (add_le_add_left low (1/R))
  field_simp
  nlinarith [Real.pi_gt_d2]

/-- At infinite separation the ion dissociates into hydrogen and a proton. -/
theorem hydrogenIonEnergy_dissociation : Tendsto hydrogenIonEnergy atTop (𝓝 (-(1/2))) := by
  have z := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have l := (tendsto_const_nhds (x := -(1/2:ℝ))).sub (z.const_mul (1/2))
  have u := (tendsto_const_nhds (x := -(1/2:ℝ))).add z
  simp only [mul_zero,sub_zero,add_zero] at l u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [eventually_ge_atTop (6:ℝ)] with R hr
    apply le_trans _ (tail_lower hr)
    exact le_of_eq (by ring)
  · filter_upwards with R
    rw [hydrogenIonEnergy,one_div]
    exact add_le_add (upper R) le_rfl

/-- The earlier large-distance estimate follows from the sharper tail bound. -/
theorem hydrogenIonEnergy_far {R : ℝ} (hr : 13 ≤ R) :
    -(1/2) - 1/(2*R) - Real.pi^2/(4*R^2) ≤ hydrogenIonEnergy R :=
  (sub_le_self _ (by positivity)).trans (tail_lower (by linarith))

/-- The clamped energy outside (1, 5) bohr lies above the two-bohr trial bound. -/
theorem hydrogenIonEnergy_exclusion {R : ℝ} (hr : 0 < R) (hout : R ≤ 1 ∨ 5 ≤ R) :
    -0.5537 ≤ hydrogenIonEnergy R := by
  unfold hydrogenIonEnergy
  rcases le_total R 0.69 with h|h
  · have hh : 1.4463 ≤ 1/R := (le_div_iff₀ hr).mpr (by linarith)
    linarith only [hh,united_lower hr]
  have low : -0.5537-1/R ≤ electronic R := by
    apply le_molEnergy_of_schwartz
    intro f hn
    have hform := IonBarta.exclusion h (separation hr) hout f hn (attr_int _ _) (attr_int _ _)
    change _ ≤ kinForm f + potForm (ion R).potential f
    rw [pot]
    unfold attraction
    linarith only [hform]
  exact sub_le_iff_le_add.mp low

/-- Every separation competitive with the two-bohr ground energy, including
every global minimizer, lies strictly between one and five bohr. -/
theorem hydrogenIonEnergy_bounds {R : ℝ} (hr : 0 < R)
    (h : hydrogenIonEnergy R ≤ hydrogenIonEnergy 2) : 1 < R ∧ R < 5 := by
  have ht := h.trans_lt hydrogenIonEnergy_two
  exact ⟨lt_of_not_ge fun hl => ht.not_ge (hydrogenIonEnergy_exclusion hr (.inl hl)),
    lt_of_not_ge fun hu => ht.not_ge (hydrogenIonEnergy_exclusion hr (.inr hu))⟩

/-- A finite positive equilibrium separation realizes the global minimum
strictly below the separated atom and proton. -/
theorem hydrogenIonEnergy_equilibrium :
    ∃ r : ℝ, 0 < r ∧ hydrogenIonEnergy r < -(1/2) ∧
      ∀ R : ℝ, 0 < R → hydrogenIonEnergy r ≤ hydrogenIonEnergy R := by
  have mem : (2:ℝ) ∈ Icc (1:ℝ) 5 := by constructor <;> norm_num
  have pos : Icc (1:ℝ) 5 ⊆ Ioi (0:ℝ) :=
    fun _ h => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h.1
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,mem⟩ (hydrogenIonEnergy_continuous.mono pos)
  have he : hydrogenIonEnergy r ≤ hydrogenIonEnergy 2 := hmin mem
  refine ⟨r,pos hr,he.trans_lt (hydrogenIonEnergy_two.trans (by norm_num)),fun R hp => ?_⟩
  rcases le_total (hydrogenIonEnergy 2) (hydrogenIonEnergy R) with h|h
  · exact he.trans h
  obtain ⟨lo,hi⟩ := hydrogenIonEnergy_bounds hp h
  exact hmin ⟨lo.le,hi.le⟩

end QM.Schrodinger.HVZ
