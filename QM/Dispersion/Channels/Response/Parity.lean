/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.Response.Localization
import QM.Dispersion.Channels.ParityComparison

/-!
# Finite-separation estimates for both exchange parities

A correction supported in the relative R/4 ball has zero overlap with the
opposite assignment's correction. The tails of the full trial and of its
shifted action therefore come only from the ground orbital and its interaction.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "P" => exchange swapElectrons

private lemma localized_image {R : ℝ} (hr : 1 ≤ R) {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ))
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) :
    ⇑(interactionImage R n (schwartzIncl volume f)) =ᵐ[volume]
      fun x => (interactionMultiplier R n x:ℂ)*f x := by
  obtain ⟨v,hv,_⟩ := localized_interaction_bound hr (by linarith : 4*(R/4) ≤ R) hn f hs
  have rep := hv.trans ((schwartzIncl_coe_ae f).mono fun x hx => congrArg (fun z => (interactionMultiplier R n x:ℂ)*z) hx.symm)
  rw [interactionImage_eq rep]
  exact hv

/-- Finite-separation graph membership of a localized neutral trial. -/
theorem localized_response_graph {R : ℝ} (hr : 1 ≤ R) {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ))
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) :
    ∃ v : molecularDomain R n, (v:H) = molecularTrial R n f ∧ shiftedAction R n v =
      translateState (posAdj 1 (R • n)) (responseTrialAction R n f) := by
  have rep := (localized_image hr hn f hs).trans ((schwartzIncl_coe_ae f).mono fun x hx =>
    congrArg (fun z => (interactionMultiplier R n x:ℂ)*z) hx.symm)
  obtain ⟨v,hv,ha⟩ := responseTrial_graph_of_image hr n f rep
  exact ⟨v,hv,(shifted_eq R n v).trans ha⟩

private lemma localized_trial_tails (n : E) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {R : ℝ}, 1 ≤ R → ‖n‖=1 → ∀ f : 𝓢(S,ℂ),
      (∀ x, f x ≠ 0 → ‖x‖ ≤ R/4) →
      let u := responseTrial R f
      let w := responseTrialAction R n f
      R^8*‖u-assignmentCut R u‖ ≤ A ∧ R^8*‖w-assignmentCut R w‖ ≤ B := by
  obtain ⟨B,hB⟩ := groundInteraction_exchange_moment n
  obtain ⟨A,hA⟩ : ∃ A, HasExchangeMoment continuumGround A := ⟨_,continuumGround_exchange_moment⟩
  refine ⟨8^8*Real.sqrt A,8^8*Real.sqrt B,by positivity,by positivity,?_⟩
  intro R hr hn f hs u w
  have hp := zero_lt_one.trans_le hr
  have zero (x : S) (hx : R/4 < ‖x‖) : f x = 0 := by
    by_contra h; exact hx.not_ge (hs x h)
  have hc : tsupport (⇑f) ⊆ Metric.closedBall (0:S) (R/4) :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr (hs x hx)) Metric.isClosed_closedBall
  have hf := assignmentCut_eq_self (schwartzIncl volume f) ((schwartzIncl_coe_ae f).mono (fun x hx h => hx.trans (zero x h)))
  have ha := assignmentCut_eq_self (responseAction f) ((responseAction_support f).mono fun x hx h =>
    hx (fun hs' => h.not_ge (mem_closedBall_zero_iff.mp (hc hs'))))
  have hi := assignmentCut_eq_self (R := R) (interactionImage R n (schwartzIncl volume f))
    ((localized_image hr hn f hs).mono fun x hx h => by simpa only [zero x h,mul_zero] using hx)
  have eu : u-assignmentCut R u = continuumGround-assignmentCut R continuumGround := by
    dsimp only [u,responseTrial]; rw [map_sub,map_smul,hf]; abel
  have ew : w-assignmentCut R w = interactionImage R n continuumGround-assignmentCut R (interactionImage R n continuumGround) := by
    dsimp only [w,responseTrialAction]; rw [map_sub,map_smul,map_add,ha,hi]; abel
  rw [eu,ew]
  exact ⟨assignmentCut_error hA hp.le,assignmentCut_error (hB hr) hp.le⟩

private lemma trial_norm_error {R M : ℝ} (hr : 1 ≤ R) (f : 𝓢(S,ℂ)) (hm : ‖schwartzIncl volume f‖ ≤ M) :
    ‖responseTrial R f‖ ≤ 1+M ∧ R*|‖responseTrial R f‖^2-1| ≤ M*(2+M) := by
  have hp := zero_lt_one.trans_le hr
  let u := responseTrial R f
  have h : ‖u-continuumGround‖ = 1/R^3 * ‖schwartzIncl volume f‖ := by
    dsimp only [u,responseTrial]
    rw [sub_sub_cancel_left,norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have q : R*|‖u‖-1| ≤ M := by
    have d := abs_norm_sub_norm_le u continuumGround
    rw [continuumGround_norm,h] at d
    have le : R*(1/R^3) ≤ 1 := by
      rw [← mul_div_assoc, mul_one,div_le_one (pow_pos hp _)]
      simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 3)
    exact (mul_le_mul_of_nonneg_left d hp.le).trans (by
      rw [← mul_assoc]; exact (mul_le_of_le_one_left (norm_nonneg _) le).trans hm)
  have d := (le_mul_of_one_le_left (abs_nonneg (‖u‖-1)) hr).trans q
  have hu : ‖u‖ ≤ 1+M := by linarith only [le_abs_self (‖u‖-1),d]
  refine ⟨hu,?_⟩
  change R*|‖u‖^2-1| ≤ _
  rw [show ‖u‖^2-1 = (‖u‖-1)*(‖u‖+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖u‖+1),← mul_assoc]
  exact mul_le_mul q (by linarith) (by positivity) ((norm_nonneg _).trans hm)

private lemma cross_bound {R : ℝ} (hr : 1 ≤ R) {n : E} (hn : ‖n‖=1) (u v : H) {A B : ℝ}
    (hu : R^8*‖u-assignmentCut R u‖ ≤ A) (hv : R^8*‖v-assignmentCut R v‖ ≤ B) :
    let T := translateState (posAdj 1 (R • n))
    R^8*|(inner ℂ (T u) (P (T v))).re| ≤ A*‖v‖+B*‖u‖ := by
  intro T
  have hp := zero_lt_one.trans_le hr
  have hz : ‖R • n‖ = R := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hn,mul_one]
  have e := exchange_bound_of_assignment_tails (R • n) (hz.trans_gt hp) u v
  rw [hz] at e
  have q := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans e) (pow_nonneg hp.le 8)
  linarith only [q,mul_le_mul_of_nonneg_right hu (norm_nonneg v),mul_le_mul_of_nonneg_right hv (norm_nonneg u)]

private lemma double_error {R d x y c k t : ℝ} (hR : 0 ≤ R) (hd : R*|x| ≤ d)
    (hy : R*|y| ≤ k) (hc : |c| ≤ 2) (he : t = 2*x+c*y) : R*|t| ≤ 2*d+2*k := by
  rw [he]
  have h := abs_add_le (2*x) (c*y)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hh := mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (abs_nonneg y)))) hR
  linarith only [hh,hd,hy]

private lemma normalized_error {R N d c A B : ℝ} (hR : 0 ≤ R) (hd : 1 ≤ d)
    (hn : R*|N+2*c| ≤ A) (hm : R*|d-2| ≤ B) :
    R*|N/d+c| ≤ A+|c| *B := by
  have hpos : 0 < d := zero_lt_one.trans_le hd
  have eq : N/d+c = ((N+2*c)+c*(d-2))/d := by field_simp; ring
  rw [eq,abs_div,abs_of_pos hpos]
  have tri := abs_add_le (N+2*c) (c*(d-2))
  rw [abs_mul] at tri
  have b := mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) hd).trans tri) hR
  linarith only [b,hn,mul_le_mul_of_nonneg_left hm (abs_nonneg c)]

/-- Both normalized exchange parities have the correct Rayleigh quotient
to seventh order. Their graph representative also has squared residual of
order R⁻⁷ before projection onto either parity. -/
theorem eventually_seventh_order_parity_trial {n : E} (hn : ‖n‖=1) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∃ f : 𝓢(S,ℂ),
      ‖schwartzIncl volume f‖ ≤ M ∧
      let t := molecularTrial R n f
      let w := translateState (posAdj 1 (R • n)) (responseTrialAction R n f)
      (∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v=w) ∧ R^7*‖w‖^2 ≤ K ∧
      ∀ s, 1 ≤ ‖parityTrial s t‖ ∧
        R*|R^6*(inner ℂ (parityTrial s t) (parityTrial s w)).re/‖parityTrial s t‖^2 +
          continuumLondonCoefficient hn| ≤ K := by
  obtain ⟨M,D,hM,hD,trial⟩ := exists_seventh_order_response_trial hn
  obtain ⟨A,B,hA,hB,tail⟩ := localized_trial_tails n
  let Nm := 2*(M*(2+M))+2*(A*(1+M)+A*(1+M))
  let En := 2*D + 2*(A*Real.sqrt D+B*(1+M))
  let c := continuumLondonCoefficient hn
  refine ⟨M,max D (En+|c| *Nm),hM,hD.trans (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop Nm] with R hr hlarge
  obtain ⟨f,hs,hm,he,ha⟩ := trial hr
  refine ⟨f,hm,?_⟩
  intro t w
  let u := responseTrial R f
  let v := responseTrialAction R n f
  let T := translateState (posAdj (1 : Fin 2) (R • n))
  have hp := zero_lt_one.trans_le hr
  obtain ⟨tu,tv⟩ := tail hr hn f hs
  obtain ⟨hu,du⟩ := trial_norm_error hr f hm
  have hv : ‖v‖ ≤ Real.sqrt D := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr)).trans ha
  have normw : ‖w‖ = ‖v‖ := T.norm_map v
  refine ⟨localized_response_graph hr hn f hs,normw ▸ ha.trans (le_max_left ..),?_⟩
  intro s
  let k : ℝ := if s then 2 else -2
  have hk : |k| ≤ 2 := by cases s <;> norm_num [k]
  let d := ‖parityTrial s t‖^2
  let N := (inner ℂ (parityTrial s t) (parityTrial s w)).re
  have self : d = 2*‖u‖^2 + k*(inner ℂ t (P t)).re := by
    have q := parity_inner s t t
    have selfRe (x : H) : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [selfRe,selfRe,
      show ‖t‖=‖u‖ from T.norm_map u] at q
    exact q
  have xy : N = 2*(inner ℂ u v).re+k*(inner ℂ t (P w)).re := by
    have q := parity_inner s (T u) (T v)
    rw [LinearIsometry.inner_map_map] at q
    exact q
  have reduce (p : ℕ) (h : p ≤ 8) (y : ℝ) :
      R^p*|y| ≤ R^8*|y| := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr h) (abs_nonneg _)
  have x0 := (reduce 1 (by decide) _).trans (cross_bound hr hn u u tu tu)
  rw [pow_one] at x0
  have x1 := (reduce 7 (by decide) _).trans (cross_bound hr hn u v tu tv)
  change R*|(inner ℂ t (P t)).re| ≤ A*‖u‖+A*‖u‖ at x0
  change R*|‖u‖^2-1| ≤ M*(2+M) at du
  change R*|R^6*(inner ℂ u v).re+c| ≤ D at he
  have dn : R*|d-2| ≤ Nm := by
    apply double_error hp.le du (x0.trans (add_le_add (mul_le_mul_of_nonneg_left hu hA)
      (mul_le_mul_of_nonneg_left hu hA))) hk
    rw [self]; ring
  have en : R*|R^6*N+2*c| ≤ En := by
    have xb : R*|R^6*(inner ℂ t (P w)).re| ≤ A*Real.sqrt D+B*(1+M) := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hp.le 6),← mul_assoc,← pow_succ']
      exact x1.trans (add_le_add (mul_le_mul_of_nonneg_left hv hA) (mul_le_mul_of_nonneg_left hu hB))
    apply double_error hp.le he xb hk
    rw [xy]; ring
  have hd : 1 ≤ d := by
    have h : R*|d-2| ≤ R*1 := by simpa only [mul_one] using dn.trans hlarge
    have b := (le_of_mul_le_mul_left h hp)
    linarith only [(abs_le.mp b).1]
  refine ⟨by change 1 ≤ ‖parityTrial s t‖^2 at hd; nlinarith only [hd,norm_nonneg (parityTrial s t)],?_⟩
  exact (normalized_error hp.le hd en dn).trans (le_max_right ..)

end QM.Dispersion
