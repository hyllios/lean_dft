/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.HydrogenLower
import QM.Schrodinger.HVZ.SchwartzCore
import QM.Schrodinger.HVZ.Partition
import QM.Schrodinger.Kato.CoulombNull
import QM.Dispersion.LondonRemainder

/-!
# Dissociation threshold for neutral molecular hydrogen

Apply the sharp translated atomic bound to each electron on every piece of
the IMS partition. On each piece the attraction to its other nucleus costs
at most four divided by the internuclear separation.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics MeasureTheory SchwartzMap Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => Space (2 * 3)

private lemma one_electron_bound (i : Fin 2) (z : E) (f : 𝓢(X,ℂ)) :
    2 * (∫ x, ‖pos i x-z‖⁻¹ * ‖f x‖^2) ≤ (∫ x, ‖f x‖^2) +
      ∑ j : Fin 3, ∫ x, ‖dB (idx i j) f x‖^2 := by
  let t := nucleusTerm i z 1
  have card : t.dirs.card = 3 := by
    change (Finset.univ.image (idx i)).card = 3
    rw [Finset.card_image_of_injective _ (idx_injective i)]; simp
  have h := hydrogen_lower_partialSqOf Space.basis t.dirs t.center card f
  have w (x : X) : (Real.sqrt (partialSqOf Space.basis t.dirs t.center x))⁻¹ = ‖pos i x-z‖⁻¹ := by
    simpa only [CoulombTerm.toFun,CoulombTerm.weight,nucleusTerm,one_mul,one_div,t]
      using nucleusTerm_toFun i z 1 x
  simp_rw [div_eq_inv_mul, w, ← dB_apply] at h
  change _ ≤ _ + ∫ x, ∑ k ∈ Finset.univ.image (idx i), ‖dB k f x‖^2 at h
  simp_rw [Finset.sum_image fun _ _ _ _ he => idx_injective i he] at h
  rwa [integral_finsetSum _ (fun j _ => integrable_norm_sq_schwartz (dB (idx i j) f))] at h

private lemma attraction_integrable (i : Fin 2) (z : E) (f : 𝓢(X,ℂ)) :
    Integrable fun x => ‖pos i x-z‖⁻¹ * ‖f x‖^2 := by
  have h := integrable_coulombSum_mul_sq (fun _ : Unit => nucleusTerm i z 1) f
  simpa only [coulombSum,Fintype.sum_unique,nucleusTerm_toFun,one_div] using h

private lemma assigned_bound (z : Fin 2 → E) (f : 𝓢(X,ℂ)) :
    (∫ x, (∑ i, ‖pos i x-z i‖⁻¹) * ‖f x‖^2) ≤ (∫ x, ‖f x‖^2) + kinForm f := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => attraction_integrable i (z i) f), kinForm,
    ← (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have h₀ := one_electron_bound 0 (z 0) f
  have h₁ := one_electron_bound 1 (z 1) f
  simp only [idx] at h₀ h₁
  linarith only [h₀,h₁]

private lemma near_of_partJ_ne_zero {L : ℝ} (hL : 0 < L) {S : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∉ S) {x : X} (hx : partJ L S x ≠ 0) : ‖pos i x‖ ≤ 2*L := by
  have hfac : partFactor L S i x ≠ 0 := fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  simp only [partFactor,hi,ite_false] at hfac
  have hsmall : radSq L i x < 2 := lt_of_not_ge (fun h => hfac (profA_of_two_le h))
  rw [radSq,inv_pow,inv_mul_eq_div,div_lt_iff₀ (by positivity)] at hsmall
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hsmall,sq_nonneg L]

/-- On each occupied IMS sector the distance to the unassigned nucleus is at least R/4. -/
lemma unassigned_nucleus_distance (z : E) (hz : 0 < ‖z‖) (S : Finset (Fin 2)) (i : Fin 2) (x : X)
    (hx : partJ (‖z‖/4) S x ≠ 0) :
    ‖z‖ / 4 ≤ ‖pos i x - (if i ∈ S then 0 else z)‖ := by
  by_cases hi : i ∈ S
  · simpa only [hi,ite_true,sub_zero] using (far_of_partJ_ne_zero (by positivity) hi hx).le
  simp only [hi,ite_false]
  have hhalf := near_of_partJ_ne_zero (by positivity) hi hx
  have ht := norm_add_le (z - pos i x) (pos i x)
  rw [sub_add_cancel,norm_sub_rev] at ht
  linarith

private lemma localized_potential_point (z : E) (hz : 0 < ‖z‖) (S : Finset (Fin 2)) (f : 𝓢(X,ℂ)) (x : X) :
    let ψ := cutMul (partJ (‖z‖/4) S) f
    let c (i : Fin 2) := if i ∈ S then z else 0;
    -((∑ i, ‖pos i x-c i‖⁻¹) * ‖ψ x‖^2) - 8/‖z‖ * ‖ψ x‖^2 ≤
      (molecule 2 ![0,z] (fun _ => 1)).potential x * ‖ψ x‖^2 := by
  intro ψ c
  let o (i : Fin 2) := if i ∈ S then 0 else z
  let V := (molecule 2 ![0,z] (fun _ => 1)).potential
  by_cases h : partJ (‖z‖/4) S x = 0
  · simp [ψ,cutMul_apply' (hasTemperateGrowth_partJ _ _),h]
  have oth (i : Fin 2) : ‖pos i x-o i‖⁻¹ ≤ 4/‖z‖ := by
    have hh := one_div_le_one_div_of_le (by positivity) (unassigned_nucleus_distance z hz S i x h)
    simpa only [one_div, inv_div] using hh
  have split (i : Fin 2) : (∑ k : Fin 2, (-1 : ℝ) / ‖pos i x-(![0,z] : Fin 2 → E) k‖) =
      -(‖pos i x-c i‖⁻¹) - ‖pos i x-o i‖⁻¹ := by
    by_cases hi : i ∈ S <;> simp [Fin.sum_univ_two,c,o,hi] <;> ring
  have rep : 0 ≤ ∑ p : {p : Fin 2 × Fin 2 // p.1 < p.2}, 1 / ‖pos p.val.1 x-pos p.val.2 x‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have low : -(∑ i, ‖pos i x-c i‖⁻¹) - 8/‖z‖ ≤ V x := by
    change _ ≤ (∑ i : Fin 2, ∑ k : Fin 2, (-1 : ℝ) / ‖pos i x-(![0,z] : Fin 2 → E) k‖) + _
    simp_rw [split]
    simp only [Fin.sum_univ_two]
    rw [show 8/‖z‖ = 4/‖z‖ + 4/‖z‖ by ring]
    linarith only [oth 0,oth 1,rep]
  convert mul_le_mul_of_nonneg_right low (sq_nonneg ‖ψ x‖) using 1; ring

private lemma localized_bound (z : E) (hz : 0 < ‖z‖) (S : Finset (Fin 2)) (f : 𝓢(X,ℂ)) :
    let ψ := cutMul (partJ (‖z‖/4) S) f
    (-1-8/‖z‖) * (∫ x, ‖ψ x‖^2) ≤
      kinForm ψ + potForm (molecule 2 ![0,z] (fun _ => 1)).potential ψ := by
  intro ψ
  let c (i : Fin 2) := if i ∈ S then z else 0
  let V := (molecule 2 ![0,z] (fun _ => 1)).potential
  have ha : Integrable (fun x => (∑ i, ‖pos i x-c i‖⁻¹) * ‖ψ x‖^2) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => attraction_integrable i _ _)
  have hpot := integral_mono (ha.neg.sub ((integrable_norm_sq_schwartz ψ).const_mul (8/‖z‖)))
    (integrable_molecule_potential_mul ![0,z] (fun _ => 1) 2 ψ) (localized_potential_point z hz S f)
  simp only [Pi.neg_apply, Pi.sub_apply] at hpot
  change (∫ x, -((∑ i, ‖pos i x-c i‖⁻¹)*‖ψ x‖^2) - (8/‖z‖)*‖ψ x‖^2) ≤ potForm V ψ at hpot
  have hneg : Integrable (fun x => -((∑ i, ‖pos i x-c i‖⁻¹)*‖ψ x‖^2)) := ha.neg
  rw [integral_sub hneg ((integrable_norm_sq_schwartz ψ).const_mul (8/‖z‖)),integral_neg,integral_const_mul] at hpot
  change _ ≤ kinForm ψ + potForm V ψ
  linarith only [assigned_bound c ψ,hpot]

private lemma lower_of_localized_forms {K : ℕ} (R : Fin K → E) (Z : Fin K → ℝ)
    {D ρ b : ℝ} (hρ : 0 < ρ) (hd : ∀ {L : ℝ}, 0 < L → ∀ (S : Finset (Fin 2)) (x : X),
      ‖fderiv ℝ (partJ L S) x‖ ≤ D / L)
    (hlocal : ∀ (S : Finset (Fin 2)) (f : 𝓢(X,ℂ)), let ψ := cutMul (partJ ρ S) f
      b * (∫ x, ‖ψ x‖^2) ≤ kinForm ψ + potForm (molecule 2 R Z).potential ψ) :
    b - 12*D^2/ρ^2 ≤ molEnergy 2 R Z := by
  apply le_molEnergy_of_schwartz
  intro f hn
  have ims := (molecule 2 R Z).ims_formula _ (molecule_potential ..)
    (partJ ρ) (hasTemperateGrowth_partJ ρ) (sum_partJ_sq ρ) f
  have herr := imsError_partJ_le hd hρ f
  have hmass : (∑ S : Finset (Fin 2), ∫ x, ‖cutMul (partJ ρ S) f x‖^2) = 1 := by
    rw [← integral_finsetSum _ (fun S _ => integrable_norm_sq_schwartz (cutMul (partJ ρ S) f))]
    simp_rw [fun S => norm_cutMul_sq (hasTemperateGrowth_partJ ρ S) f, ← Finset.sum_mul, sum_partJ_sq,one_mul]
    exact hn
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun S _ => hlocal S f)
  change (∑ S : Finset (Fin 2), b*(∫ x, ‖cutMul (partJ ρ S) f x‖^2)) ≤ _ at hsum
  rw [← Finset.mul_sum,hmass,mul_one,ims] at hsum
  rw [hn,mul_one] at herr
  have he : imsError (partJ ρ) f ≤ 12*D^2/ρ^2 := herr.trans_eq (by
    norm_num [Fintype.card_finset]; ring)
  linarith only [hsum,he]

/-- At separation R, the electronic energy is at least −1−8/R−C/R².
This bound applies to the full molecular domain, uniformly in the axis. -/
theorem hydrogen_ground_energy_dissociation_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, 0 < ‖z‖ →
      -1 - 8/‖z‖ - C/‖z‖^2 ≤ molEnergy 2 ![0,z] (fun _ => 1) := by
  obtain ⟨D,hD,hd⟩ := exists_bound_fderiv_partJ (N := 2)
  refine ⟨192*D^2,by positivity,?_⟩
  intro z hz
  let ρ := ‖z‖/4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have lower := lower_of_localized_forms ![0,z] (fun _ => 1) hρ hd (localized_bound z hz)
  convert lower using 1
  dsimp [ρ]
  ring

/-- The neutral H₂ ground energy including nuclear repulsion tends to minus one
Hartree. The lower estimate is uniform over all normalized states. -/
theorem tendsto_hydrogen_dissociation {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R) atTop (𝓝 (-1)) := by
  obtain ⟨C,_,hb⟩ := hydrogen_ground_energy_dissociation_lower
  have lo := ((tendsto_const_nhds (x := (-1:ℝ))).sub (tendsto_id.const_div_atTop (8:ℝ))).sub
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop C)
  simp only [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hz : ‖R • n‖ = R := by simp [norm_smul,hn,abs_of_pos hR]
    have h := hb (R • n) (hz.trans_gt hR)
    rw [hz] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · filter_upwards [eventually_hydrogen_binding_lt hn,eventually_gt_atTop (0:ℝ)] with R h hR
    have hneg : -(649/100 : ℝ)/R^6 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith only [h.trans_le hneg]

private lemma one_electron_full_kinetic (i : Fin 2) (f : 𝓢(X,ℂ)) :
    (∫ x, ‖pos i x‖⁻¹ * ‖f x‖^2) ≤ (1/2)*(∫ x, ‖f x‖^2) + kinForm f := by
  have h := one_electron_bound i 0 f
  simp only [sub_zero] at h
  let k (j : Fin 2) := ∑ a : Fin 3, ∫ x, ‖dB (idx j a) f x‖^2
  have kn (j : Fin 2) : 0 ≤ k j := Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  have hk : k i ≤ ∑ j, k j := Finset.single_le_sum (fun j _ => kn j) (Finset.mem_univ i)
  change 2 * _ ≤ _ + k i at h
  rw [kinForm, ← (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2*3)).sum_comp, Fintype.sum_prod_type]
  change _ ≤ _ + (1/2)*∑ j, k j
  linarith only [hk,h]

private lemma ionic_potential (x : X) :
    (molecule 2 ![(0:E)] (fun _ => 1)).potential x =
      -(‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹) + 1/‖pos 0 x-pos 1 x‖ := by
  change (∑ i : Fin 2, ∑ k : Fin 1, (-1:ℝ)/‖pos i x-(![(0:E)] : Fin 1 → E) k‖) +
    (∑ p : Kato.ElecPair 2, 1/‖pos p.1.1 x-pos p.1.2 x‖) = _
  rw [sum_elecPair_eq (fun i j => 1/‖pos i x-pos j x‖)]
  simp [Fin.sum_univ_two, div_eq_mul_inv]

private lemma form_lower_of_pointwise (ψ : 𝓢(X,ℂ)) (A : X → ℝ) (a b : ℝ)
    (hA : Integrable fun x => A x * ‖ψ x‖^2)
    (hkin : (∫ x, A x * ‖ψ x‖^2) ≤ a*(∫ x, ‖ψ x‖^2) + kinForm ψ)
    (h : ∀ᵐ x, b * ‖ψ x‖^2 - A x * ‖ψ x‖^2 ≤
      (molecule 2 ![(0:E)] (fun _ => 1)).potential x * ‖ψ x‖^2) :
    (b-a)*(∫ x, ‖ψ x‖^2) ≤ kinForm ψ + potForm (molecule 2 ![(0:E)] (fun _ => 1)).potential ψ := by
  have hp := integral_mono_ae (((integrable_norm_sq_schwartz ψ).const_mul b).sub hA)
    (integrable_molecule_potential_mul ![(0:E)] (fun _ => 1) 2 ψ) h
  simp only [Pi.sub_apply,integral_sub ((integrable_norm_sq_schwartz ψ).const_mul b) hA,
    integral_const_mul] at hp
  unfold potForm
  linarith only [hp,hkin]

private lemma ionic_inner {L : ℝ} (hL : 0 < L) (f : 𝓢(X,ℂ)) :
    let ψ := cutMul (partJ L ∅) f
    (1/(4*L)-1)*(∫ x, ‖ψ x‖^2) ≤ kinForm ψ + potForm (molecule 2 ![(0:E)] (fun _ => 1)).potential ψ := by
  intro ψ
  let A (x : X) := ∑ i : Fin 2, ‖pos i x‖⁻¹
  apply form_lower_of_pointwise ψ A 1 (1/(4*L))
  · simp only [A,Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    simpa only [sub_zero] using attraction_integrable i 0 ψ
  · simpa only [A,sub_zero,one_mul] using assigned_bound (fun _ => 0) ψ
  filter_upwards [Kato.ae_regPt_molTerms (N := 2) ![(0:E)] (fun _ => 1)] with x hx
  by_cases hj : partJ L ∅ x = 0
  · simp [ψ,cutMul_apply' (hasTemperateGrowth_partJ _ _),hj]
  have near (i : Fin 2) := near_of_partJ_ne_zero hL (Finset.notMem_empty i) hj
  have sep := ((Kato.regPt_molTerms_iff _ _ x).mp hx).2 (⟨(0,1), by decide⟩ : Kato.ElecPair 2)
  have hpos : 0 < ‖pos 0 x-pos 1 x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr sep)
  have dist : ‖pos 0 x-pos 1 x‖ ≤ 4*L := (norm_sub_le _ _).trans (by linarith only [near 0,near 1])
  have lower := one_div_le_one_div_of_le hpos dist
  rw [ionic_potential]
  simp only [A,Fin.sum_univ_two]
  nlinarith only [mul_le_mul_of_nonneg_right lower (sq_nonneg ‖ψ x‖)]

private lemma ionic_outer {L : ℝ} (hL : 3 ≤ L) {S : Finset (Fin 2)} (hS : S.Nonempty) (f : 𝓢(X,ℂ)) :
    let ψ := cutMul (partJ L S) f
    (1/(4*L)-1)*(∫ x, ‖ψ x‖^2) ≤ kinForm ψ + potForm (molecule 2 ![(0:E)] (fun _ => 1)).potential ψ := by
  intro ψ
  obtain ⟨i,hi⟩ := hS
  have hpos : 0 < L := by linarith
  let j : Fin 2 := 1-i
  have pair (x : X) : ‖pos i x‖⁻¹ + ‖pos j x‖⁻¹ = ‖pos 0 x‖⁻¹ + ‖pos 1 x‖⁻¹ := by
    fin_cases i <;> simp [j,add_comm]
  have bound := form_lower_of_pointwise ψ (fun x => ‖pos j x‖⁻¹) (1/2) (-(1/L))
    (by simpa only [sub_zero] using attraction_integrable j 0 ψ) (one_electron_full_kinetic j ψ)
  have hp := bound (Eventually.of_forall fun x => by
    by_cases hj : partJ L S x = 0
    · simp [ψ,cutMul_apply' (hasTemperateGrowth_partJ _ _),hj]
    have far := one_div_le_one_div_of_le hpos (far_of_partJ_ne_zero hpos hi hj).le
    rw [one_div] at far
    rw [ionic_potential,← pair]
    have rep : 0 ≤ 1/‖pos 0 x-pos 1 x‖ := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right far (sq_nonneg ‖ψ x‖),
      mul_nonneg rep (sq_nonneg ‖ψ x‖)])
  apply le_trans _ hp
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => sq_nonneg _)
  field_simp [hpos.ne', hpos]
  linarith

/-- Two electrons bound to one proton have energy strictly above the energy
of two isolated neutral ground-state atoms. -/
theorem hydrogen_ionic_channel_gap : -1 < molEnergy 2 ![(0:E)] (fun _ => 1) := by
  obtain ⟨D,_,hd⟩ := exists_bound_fderiv_partJ (N := 2)
  let L := 100*(1+D^2)
  have hL : 3 ≤ L := by dsimp [L]; nlinarith only [sq_nonneg D]
  have hp : 0 < L := by linarith
  have h := lower_of_localized_forms ![(0:E)] (fun _ => 1) hp hd (b := 1/(4*L)-1) (fun S f => by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ionic_inner hp f
    · exact ionic_outer hL hs f)
  apply lt_of_lt_of_le _ h
  field_simp [hp.ne', hp]
  dsimp [L]
  nlinarith only [sq_nonneg D, sq_nonneg (D^2)]

end QM.Dispersion
