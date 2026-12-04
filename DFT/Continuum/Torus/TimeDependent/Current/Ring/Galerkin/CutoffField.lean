/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.FeedbackDifference
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.CutoffExistence

/-!
# The ring Galerkin field satisfies the Picard conditions

On any fixed spectral subspace the mixed Sobolev norm is bounded by the Hilbert norm.
This converts the force estimates into local Lipschitz estimates for the whole vector
field. Continuity in time uses the laboratory histories at a fixed displacement.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Metric Filter Topology ForMathlib

variable {N : ℕ} [NeZero N] {fermionic : Bool} {w : Fn 1} {ι : Type}
variable (b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "X" => ↥(b.energyProjection E hf L).range
local notation3 "P" => X × ℝ × ℝ

set_option maxHeartbeats 1000000 in -- Transport estimates through the nested cutoff range subtypes.
include he in
private theorem cutoff_field_estimate (hw : VeeAssumption w) {c B R : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ {u v : Inputs} (p q : P) {δ : ℝ}, 0 ≤ δ → ‖p‖ ≤ R → ‖q‖ ≤ R →
      u.Regular c B → v.Regular c B →
      (u.translate p.2.2).Difference (v.translate q.2.2) (δ^2) →
      ‖p.1-q.1‖ ≤ δ → |p.2.1-q.2.1| ≤ δ →
      ‖cutoffField b E hf L u w p - cutoffField b E hf L v w q‖ ≤ K*δ := by
  obtain ⟨A, hA, dom⟩ := spectral_current_control b E hf L he (by decide) hw
  let M := (A+1)*R^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨D, hD, cmp⟩ := scalar_rate_difference (N := N) hw hc hB hM
  obtain ⟨Q, hQ, pot⟩ := feedback_energy_bound (N := N) hw hB hc
  obtain ⟨H, hH, lin⟩ := spectralLin_sub_le b E hf L he hw (by decide)
  let U := 2*(Q*(1+2*M)^2) + 2*(A*R^4)
  let G := Real.sqrt (D*(A+1))
  let W := H*((1+Real.sqrt U)+G*R)
  refine ⟨max W (max G 2), (show 0 ≤ W by dsimp [W,G]; positivity).trans (le_max_left _ _), ?_⟩
  intro u v p q δ hδ hp hq ru rv diff hxy hab
  let u' := u.translate p.2.2
  let v' := v.translate q.2.2
  have ur := ru.translate p.2.2
  have vr := rv.translate q.2.2
  have hx (z : P) : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have ha (z : P) : |z.2.1| ≤ ‖z‖ := (le_max_left _ _).trans (le_max_right _ _)
  have asq (z : P) (hr : ‖z‖ ≤ R) : z.2.1^2 ≤ M := by
    have e := pow_le_pow_left₀ (abs_nonneg _) ((ha z).trans hr) 2
    rw [sq_abs] at e
    dsimp only [M]
    nlinarith [mul_nonneg hA (sq_nonneg R)]
  have mx (z : P) (hr : ‖z‖ ≤ R) : normH12Sq z.1.val.val ≤ M := by
    apply (dom z.1).2.2.1.trans
    have e := pow_le_pow_left₀ (norm_nonneg _) ((hx z).trans hr) 2
    dsimp only [M]
    change A * ‖z.1‖^2 ≤ (A+1)*R^2
    exact (mul_le_mul_of_nonneg_left e hA).trans (by nlinarith only [sq_nonneg R])
  have de : δ^2 ≤ (A+1)*δ^2 := by nlinarith [mul_nonneg hA (sq_nonneg δ)]
  have da := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [sq_abs] at da
  have dx := (dom (p.1-q.1)).2.2.1
  change normH12Sq ((p.1.val.val : Wf N 1) - (q.1.val.val : Wf N 1)) ≤ A * ‖p.1-q.1‖^2 at dx
  have de' : A*δ^2 ≤ (A+1)*δ^2 := by nlinarith only [sq_nonneg δ]
  have e := cmp (ψ := (p.1.val.val : Wf N 1)) (φ := (q.1.val.val : Wf N 1)) ur vr
    (diff.mono de) ((sq_nonneg _).trans de) (asq p hp) (asq q hq) (da.trans de)
    (dom p.1).2.1 (dom q.1).2.1 (dom p.1).1 (dom q.1).1 (mx p hp) (mx q hq)
    (dx.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hA).trans
      de'))
  let V := u'.scalar w p.2.1 p.1.val.val
  let Z := v'.scalar w q.2.1 q.1.val.val
  let α := u'.rate w p.2.1 p.1.val.val - v'.rate w q.2.1 q.1.val.val
  change α^2 + normL2Sq (V-Z) ≤ D*((A+1)*δ^2) at e
  have sg : Real.sqrt (D*((A+1)*δ^2)) = G*δ := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hD (by linarith)), Real.sqrt_sq hδ]
  have sr : |α| ≤ G*δ := (Real.abs_le_sqrt (by linarith [nx_normL2Sq_nonneg (V-Z)])).trans_eq sg
  have sv : Real.sqrt (normL2Sq (V-Z)) ≤ G*δ :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg α])).trans_eq sg
  have spec (z : P) (h : ‖z‖ ≤ R) (i : Inputs) (r : i.Regular c B) :
      MemL2 (i.scalar w z.2.1 z.1.val.val) ∧ normL2Sq (i.scalar w z.2.1 z.1.val.val) ≤ U := by
    obtain ⟨_, base, energy⟩ := pot _ _ _ r.n_hs r.n_bound r.j_hs r.j_bound r.jt_hs r.jt_bound
      r.floor z.2.1 z.1.val.val (dom z.1).2.1
    have j := (dom z.1).2.2.2
    refine ⟨qb_memL2_sub base.memL2 j.1.memL2, (nx_normL2Sq_sub_le2 base.memL2 j.1.memL2).trans ?_⟩
    have ye := pow_le_pow_left₀ (by linarith [normH12Sq_nonneg' (dom z.1).2.1, sq_nonneg z.2.1] :
      0 ≤ 1+normH12Sq z.1.val.val + z.2.1^2)
      (by linarith [mx z h, asq z h] : 1+normH12Sq z.1.val.val+z.2.1^2 ≤ 1+2*M) 2
    have b1 := nx_normL2Sq_le_H2 base
    have b2 := nx_normL2Sq_le_H2 j.1
    have h1 := mul_le_mul_of_nonneg_left ye hQ
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hx z).trans h) 4) hA
    dsimp only [U]
    linarith [j.2, nx_normHsSq_nonneg 2 (scalarDrive i.n i.J i.Jt w z.2.1 z.1.val.val),
      sq_nonneg (uniformRate i.n i.J i.Jt w z.2.1 z.1.val.val)]
  have vm := spec p hp u' ur
  have zm := spec q hq v' vr
  have state := lin V Z vm.1 zm.1 p.1 q.1
  have state' : ‖spectralLin b E hf L w V p.1 - spectralLin b E hf L w Z q.1‖ ≤ W*δ := by
    apply state.trans
    calc H * _ ≤ H*((1+Real.sqrt U)*δ + (G*δ)*R) := by
           exact mul_le_mul_of_nonneg_left (add_le_add
             (mul_le_mul (add_le_add le_rfl (Real.sqrt_le_sqrt vm.2)) hxy (norm_nonneg _)
               (by positivity)) (mul_le_mul sv ((hx q).trans hq) (norm_nonneg _)
               (mul_nonneg (Real.sqrt_nonneg _) hδ))) hH
         _ = _ := by dsimp [W]; ring
  have shift : ‖-2*p.2.1 - (-2*q.2.1)‖ ≤ 2*δ := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_left hab zero_le_two
  exact max_le (state'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
    (max_le (sr.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ))
      (shift.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ)))

set_option maxHeartbeats 600000 in -- Instantiate the nested product norm on the cutoff range.
include he in
/-- The Lipschitz constant on a fixed ball is uniform in time. -/
theorem cutoff_field_lipschitz (hw : VeeAssumption w) {c B T : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) {u : ℝ → Inputs} (hu : ∀ t ∈ Icc 0 T, (u t).Regular c B) (R : ℝ) :
    ∃ K : NNReal, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (cutoffField b E hf L (u t) w) (closedBall 0 R) := by
  obtain ⟨H, hH, shift⟩ := inputs_shift_difference hB
  obtain ⟨K, hK, field⟩ := cutoff_field_estimate b E hf L he hw hc hB (le_max_left 0 R)
  let D := max (Real.sqrt H) 1
  have hD : 1 ≤ D := le_max_right _ _
  refine ⟨⟨K*D, mul_nonneg hK (zero_le_one.trans hD)⟩, fun t ht =>
    LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  let r := ‖p-q‖
  have hr : 0 ≤ r := norm_nonneg _
  have rD : r ≤ D*r := le_mul_of_one_le_left hr hD
  have rd : |p.2.2-q.2.2| ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hd := pow_le_pow_left₀ (abs_nonneg _) rd 2
  rw [sq_abs] at hd
  have hh : H ≤ D^2 := by
    rw [← Real.sq_sqrt hH]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have cmp := (shift (hu t ht) p.2.2 q.2.2).mono
    ((mul_le_mul hh hd (sq_nonneg _) (sq_nonneg D)).trans_eq (mul_pow D r 2).symm)
  have hp' := (mem_closedBall_zero_iff.mp hp).trans (le_max_right 0 R)
  have hq' := (mem_closedBall_zero_iff.mp hq).trans (le_max_right 0 R)
  have a : |p.2.1-q.2.1| ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have x : ‖p.1-q.1‖ ≤ r := le_max_left _ _
  have est := field (u := u t) (v := u t) p q (δ := D*r) (hr.trans rD)
    hp' hq' (hu t ht) (hu t ht) cmp (x.trans rD) (a.trans rD)
  simp only [dist_eq_norm]
  exact est.trans_eq (mul_assoc K D r).symm

include he in
/-- At a fixed trial state the field depends continuously on the actual laboratory time. -/
theorem cutoff_field_time (hw : VeeAssumption w) {c B T : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) {u : ℝ → Inputs} (hu : ∀ t ∈ Icc 0 T, (u t).Regular c B)
    (hn : ContHs 4 (fun t => (u t).n) T) (hj : ContHs 3 (fun t => (u t).J) T)
    (ht : ContHs 1 (fun t => (u t).Jt) T) (p : P) :
    ContinuousOn (fun t => cutoffField b E hf L (u t) w p) (Icc 0 T) := by
  obtain ⟨H, hH, data⟩ := inputs_time_difference
  obtain ⟨K, _, field⟩ := cutoff_field_estimate b E hf L he hw hc hB (norm_nonneg p)
  intro t ht'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let z s := H * (normHsSq 4 ((u s).n - (u t).n) + normHsSq 3 ((u s).J - (u t).J) +
    normHsSq 1 ((u s).Jt - (u t).Jt))
  have nz s : 0 ≤ z s := mul_nonneg hH (add_nonneg (add_nonneg (nx_normHsSq_nonneg _ _)
    (nx_normHsSq_nonneg _ _)) (nx_normHsSq_nonneg _ _))
  have hz : Tendsto z (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa only [add_zero, mul_zero, z] using
      (((hn.2 t ht').add (hj.2 t ht')).add (ht.2 t ht')).const_mul H
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using hz.sqrt.const_mul K)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h := data (u s) (u t) (hu s hs) (hu t ht') p.2.2
  have hx : ‖p.1-p.1‖ ≤ Real.sqrt (z s) := by simp
  have ha : |p.2.1-p.2.1| ≤ Real.sqrt (z s) := by simp
  exact field p p (Real.sqrt_nonneg _) le_rfl le_rfl (hu s hs) (hu t ht')
    ((Real.sq_sqrt (nz s)).symm ▸ h) hx ha

include he in
/-- Positive laboratory histories in the prescribed Sobolev spaces yield actual
projected solutions on one common interval for every sufficiently large cutoff. -/
theorem cutoff_exists (hw : VeeAssumption w) {c B T : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hT : 0 < T) {u : ℝ → Inputs} (hu : ∀ t ∈ Icc 0 T, (u t).Regular c B)
    (hn : ContHs 4 (fun t => (u t).n) T) (hj : ContHs 3 (fun t => (u t).J) T)
    (ht : ContHs 1 (fun t => (u t).Jt) T)
    (x₀ : exchangeSector N 1 fermionic) (h₀ : MemH12 x₀.val) (a₀ : ℝ) :
    ∃ τ ∈ Ioc 0 T, ∀ L : ℝ, 1/2 < ‖b.energyProjection E hf L x₀‖ →
      let Z := ↥(b.energyProjection E hf L).range
      ∀ y : Z, ⇑y.val.val = (‖b.energyProjection E hf L x₀‖⁻¹ : ℝ) •
        (⇑(b.energyProjection E hf L x₀).val : Wf N 1) →
      ∃ z : ℝ → Z × ℝ × ℝ, z 0 = (y, a₀, 0) ∧
        IsCutoffFlow b E hf L w u (fun t => (z t).1) (fun t => (z t).2.1)
          (fun t => (z t).2.2) τ := by
  obtain ⟨τ, hτ, ex⟩ := cutoff_exists_of_picard b E hf he hw hc hB hT u hu x₀ h₀ a₀
  refine ⟨τ, hτ, ?_⟩
  intro L hp Z y hy
  obtain ⟨z, init, dz⟩ := ex L hp y hy (cutoff_field_lipschitz b E hf L he hw hc hB hu)
    (cutoff_field_time b E hf L he hw hc hB hu hn hj ht)
  exact ⟨z, init, cutoffFlow_of_deriv b E hf L dz⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
