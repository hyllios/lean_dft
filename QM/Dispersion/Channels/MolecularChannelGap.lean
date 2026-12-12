/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ChannelTranslation

/-!
# Molecular gap outside the two neutral channels

The two ionic IMS sectors have a strict gap by the one-proton estimate.
The two neutral sectors have a strict gap on removing their localized 1s
products. The cost of the other attractions and the localization tends to
zero uniformly in the electronic state.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SchwartzMap Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => Space (2*3)

private noncomputable def center (z : E) (s : Finset (Fin 2)) (i : Fin 2) : E := if i ∈ s then z else 0
private noncomputable def other (z : E) (s : Finset (Fin 2)) (i : Fin 2) : E := if i ∈ s then 0 else z
private noncomputable def sector (a b : E) (x : X) : ℝ :=
  if a = b then (molecule 2 ![a] (fun _ => 1)).potential x else -(‖pos 0 x-a‖⁻¹ + ‖pos 1 x-b‖⁻¹)

private lemma sector_integrable (a b : E) (f : 𝓢(X,ℂ)) : Integrable fun x => sector a b x * ‖f x‖^2 := by
  by_cases eq : a = b
  · simpa only [sector,eq,ite_true] using integrable_molecule_potential_mul ![b] (fun _ => 1) 2 f
  have att (i : Fin 2) (c : E) : Integrable fun x => ‖pos i x-c‖⁻¹ * ‖f x‖^2 := by
    simpa only [coulombSum,Fintype.sum_unique,nucleusTerm_toFun,one_div] using
      integrable_coulombSum_mul_sq (fun _ : Unit => nucleusTerm i c 1) f
  simp only [sector,eq,ite_false,neg_mul,add_mul]
  exact ((att 0 a).add (att 1 b)).neg

private lemma sector_comparison (z : E) (hz : 0 < ‖z‖) (s : Finset (Fin 2)) (f : 𝓢(X,ℂ)) :
    let ψ := cutMul (partJ (‖z‖/4) s) f
    let V := sector (center z s 0) (center z s 1)
    potForm V ψ - (8/‖z‖)*(∫ x, ‖ψ x‖^2) ≤ potForm (molecule 2 ![0,z] (fun _ => 1)).potential ψ := by
  intro ψ V
  have h := sector_integrable (center z s 0) (center z s 1) ψ
  have m := (integrable_norm_sq_schwartz ψ).const_mul (8/‖z‖)
  rw [potForm, ← integral_const_mul, ← integral_sub h m]
  apply integral_mono (h.sub m) (integrable_molecule_potential_mul ..)
  intro x
  by_cases zero : partJ (‖z‖/4) s x = 0
  · simp [ψ,cutMul_apply' (hasTemperateGrowth_partJ _ _),zero]
  have oth (i : Fin 2) : ‖pos i x-other z s i‖⁻¹ ≤ 4/‖z‖ := by
    have hh := one_div_le_one_div_of_le (by positivity) (unassigned_nucleus_distance z hz s i x zero)
    simpa only [other,one_div,inv_div] using hh
  have split (i : Fin 2) : (∑ k : Fin 2, (-1:ℝ)/‖pos i x-(![0,z] : Fin 2 → E) k‖) =
      -(‖pos i x-center z s i‖⁻¹) - ‖pos i x-other z s i‖⁻¹ := by
    by_cases hi : i ∈ s <;> simp [Fin.sum_univ_two,center,other,hi] <;> ring
  have p : V x ≤ -(‖pos 0 x-center z s 0‖⁻¹ + ‖pos 1 x-center z s 1‖⁻¹) + 1/‖pos 0 x-pos 1 x‖ := by
    dsimp only [V,sector]
    split_ifs with eq
    · rw [one_proton_potential,eq]
    · exact le_add_of_nonneg_right (by positivity)
  have low : V x - 8/‖z‖ ≤ (molecule 2 ![0,z] (fun _ => 1)).potential x := by
    change _ ≤ (∑ i : Fin 2, ∑ k : Fin 2, (-1:ℝ)/‖pos i x-(![0,z] : Fin 2 → E) k‖) +
      (∑ t : ElecPair 2, 1/‖pos t.1.1 x-pos t.1.2 x‖)
    simp_rw [split]
    rw [sum_elecPair_eq (fun i j => 1/‖pos i x-pos j x‖)]
    simp [Fin.sum_univ_two]
    have e : 8/‖z‖ = 4/‖z‖+4/‖z‖ := by ring
    simp only [one_div] at p
    linarith only [e,p,oth 0,oth 1]
  simpa only [sub_mul,Pi.sub_apply] using mul_le_mul_of_nonneg_right low (sq_nonneg ‖ψ x‖)

/-- Orthogonality to the localized neutral products. Only the two singleton
sectors contribute for distinct protons. -/
def NeutralChannelOrthogonal (z : E) (f : 𝓢(X,ℂ)) : Prop :=
  ∀ s : Finset (Fin 2), center z s 0 ≠ center z s 1 →
    (∫ x, (assignedOrbital (center z s 0) (center z s 1) x : ℂ) * cutMul (partJ (‖z‖/4) s) f x) = 0

/-- The neutral-sector overlap in a localized Schwartz state. Ionic sectors contribute zero. -/
noncomputable def channelOverlap (z : E) (s : Finset (Fin 2)) (f : 𝓢(X,ℂ)) : ℂ :=
  if center z s 0 = center z s 1 then 0 else
    ∫ x, (assignedOrbital (center z s 0) (center z s 1) x : ℂ) * cutMul (partJ (‖z‖/4) s) f x

/-- The neutral penalty contains one term for each assignment of the two
electrons to distinct nuclei. -/
theorem sum_channelOverlap (z : E) (hz : z ≠ 0) (f : 𝓢(X,ℂ)) :
    ∑ s, ‖channelOverlap z s f‖^2 =
      ‖∫ x, (assignedOrbital 0 z x : ℂ)*cutMul (partJ (‖z‖/4) {1}) f x‖^2 +
      ‖∫ x, (assignedOrbital z 0 x : ℂ)*cutMul (partJ (‖z‖/4) {0}) f x‖^2 := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅,{0},{1},Finset.univ} by decide]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  have ion (s : Finset (Fin 2)) (h : center z s 0 = center z s 1) : channelOverlap z s f = 0 := ite_eq_left h
  rw [ion ∅ (by simp [center]),ion Finset.univ (by simp [center])]
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero]
  rw [add_comm]
  congr 1 <;> simp only [channelOverlap,center,Finset.mem_singleton,Fin.zero_ne_one,show (1 : Fin 2) ≠ 0 by decide,ite_false,ite_true,hz,Ne.symm hz]

/-- Molecular complement estimate retaining the two neutral overlap terms
for arbitrary Schwartz states. -/
theorem hydrogen_molecular_overlap_lower :
    ∃ δ C D : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ (z : E), 0 < ‖z‖ → ∀ (f : 𝓢(X,ℂ)),
      (-1+δ-8/‖z‖-C/‖z‖^2)*(∫ x, ‖f x‖^2) ≤
        kinForm f + potForm (molecule 2 ![0,z] (fun _ => 1)).potential f + D*∑ s, ‖channelOverlap z s f‖^2 := by
  obtain ⟨dI,hI,ionic⟩ := hydrogen_translated_ionic_gap
  obtain ⟨dN,hN,neutral⟩ := hydrogen_translated_neutral_gap
  obtain ⟨D,hD,der⟩ := exists_bound_fderiv_partJ (N := 2)
  let δ := min dI dN
  refine ⟨δ,192*D^2,dN,lt_min hI hN,by positivity,hN.le,fun z hz f => ?_⟩
  let L := ‖z‖/4
  have hL : 0 < L := by dsimp [L]; positivity
  let ψ (s : Finset (Fin 2)) := cutMul (partJ L s) f
  let m (s : Finset (Fin 2)) := ∫ x, ‖ψ s x‖^2
  have hm (s : Finset (Fin 2)) : 0 ≤ m s := integral_nonneg fun x => sq_nonneg _
  let Q := molecule 2 ![0,z] (fun _ => 1)
  have bound (s : Finset (Fin 2)) : (-1+δ-8/‖z‖)*m s ≤ kinForm (ψ s) + potForm Q.potential (ψ s) + dN*‖channelOverlap z s f‖^2 := by
    let a := center z s 0
    let b := center z s 1
    have low : (-1+δ)*m s ≤ kinForm (ψ s) + potForm (sector a b) (ψ s) + dN*‖channelOverlap z s f‖^2 := by
      by_cases eq : a = b
      · have d : δ ≤ dI := min_le_left ..
        have g := ionic a (ψ s)
        have e : channelOverlap z s f = 0 := by unfold channelOverlap; simp only [show center z s 0 = center z s 1 from eq,ite_true]
        rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
        rw [show sector a b = (molecule 2 ![a] (fun _ => 1)).potential from funext fun x => by simp [sector,eq]]
        exact
          (mul_le_mul_of_nonneg_right (add_le_add_right d (-1)) (hm s)).trans g
      · have d : δ ≤ dN := min_le_right ..
        have g := neutral a b (ψ s)
        have id : channelOverlap z s f = ∫ x, (assignedOrbital a b x:ℂ)*ψ s x := by unfold channelOverlap; simp only [show center z s 0 ≠ center z s 1 from eq,ite_false]; rfl
        rw [id]
        simp only [potForm,sector,eq,ite_false,neg_mul,integral_neg,← sub_eq_add_neg]
        exact (mul_le_mul_of_nonneg_right (add_le_add_right d (-1)) (hm s)).trans g
    have comp := sector_comparison z hz s f
    change potForm (sector a b) (ψ s) - (8/‖z‖)*m s ≤ potForm Q.potential (ψ s) at comp
    rw [sub_mul]
    linarith only [low,comp]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => bound s)
  have mass : (∑ s, m s) = ∫ x, ‖f x‖^2 := by
    rw [show (∑ s, m s) = ∫ x, ∑ s, ‖ψ s x‖^2 from
      (integral_finsetSum _ (fun s _ => integrable_norm_sq_schwartz (ψ s))).symm]
    simp_rw [ψ,fun s => norm_cutMul_sq (hasTemperateGrowth_partJ L s) f,← Finset.sum_mul,sum_partJ_sq,one_mul]
  have ims := Q.ims_formula _ (molecule_potential ..) (partJ L) (hasTemperateGrowth_partJ L) (sum_partJ_sq L) f
  rw [← Finset.mul_sum,mass,Finset.sum_add_distrib,ims,← Finset.mul_sum] at sum
  have err := imsError_partJ_le der hL f
  have c : (1 / 2) * (((2*3:ℕ):ℝ)) * (Fintype.card (Finset (Fin 2)) : ℝ) * (D/L)^2 = 192*D^2/‖z‖^2 := by
    norm_num [L,Fintype.card_finset]
    ring
  rw [c] at err
  change _ ≤ kinForm f + potForm Q.potential f + dN*∑ s, ‖channelOverlap z s f‖^2
  rw [sub_mul]
  linarith only [sum,err]

/-- On the exact neutral complement both overlap penalties vanish. -/
theorem hydrogen_molecular_complement_lower :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (z : E), 0 < ‖z‖ → ∀ (f : 𝓢(X,ℂ)),
      NeutralChannelOrthogonal z f →
      (-1+δ-8/‖z‖-C/‖z‖^2)*(∫ x, ‖f x‖^2) ≤
        kinForm f + potForm (molecule 2 ![0,z] (fun _ => 1)).potential f := by
  obtain ⟨δ,C,D,hd,hC,_,h⟩ := hydrogen_molecular_overlap_lower
  refine ⟨δ,C,hd,hC,fun z hz f hf => ?_⟩
  have eq (s : Finset (Fin 2)) : channelOverlap z s f = 0 := by
    unfold channelOverlap
    split_ifs with he
    · rfl
    · exact hf s he
  simpa only [eq,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,add_zero] using h z hz f

/-- At sufficiently large separation the complement has a uniform positive
gap above the neutral dissociation energy. -/
theorem eventually_hydrogen_molecular_complement_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ R : ℝ in atTop, ∀ n : E, ‖n‖ = 1 → ∀ f : 𝓢(X,ℂ),
      NeutralChannelOrthogonal (R • n) f →
      (-1+γ)*(∫ x, ‖f x‖^2) ≤ kinForm f + potForm (molecule 2 ![0,R • n] (fun _ => 1)).potential f := by
  obtain ⟨δ,C,hδ,_,h⟩ := hydrogen_molecular_complement_lower
  have lim := (tendsto_id.const_div_atTop (8:ℝ)).add ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop C)
  simp only [zero_add] at lim
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [lim.eventually_lt_const (show 0 < δ/2 by positivity),eventually_gt_atTop (0:ℝ)] with R herr hR
  intro n hn f hf
  have eq : ‖R • n‖ = R := by simp [norm_smul,hn,abs_of_pos hR]
  have l := h _ (eq.trans_gt hR) f hf
  rw [eq] at l
  change 8/R + C/R^2 < δ/2 at herr
  exact (mul_le_mul_of_nonneg_right (by linarith only [herr] : -1+δ/2 ≤ -1+δ-8/R-C/R^2)
    (integral_nonneg fun _ => sq_nonneg _)).trans l

end QM.Dispersion
