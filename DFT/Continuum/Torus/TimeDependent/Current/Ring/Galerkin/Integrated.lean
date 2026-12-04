/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.WaveLimit

/-!
# Time-integrated H² control of the ring potential

The current dissipation in the mixed-energy identity controls the scalar
multiplier in L² in time with values in H², uniformly in the cutoff.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter Topology ForMathlib MeasureTheory

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable {b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite} {w : Fn 1} {u : ℝ → Inputs}
variable {x₀ : exchangeSector N 1 fermionic} {a₀ τ C : ℝ}
variable (f : CutoffFamily b E hf w u x₀ a₀ τ C)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hw : VeeAssumption w) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
variable (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B)
variable (hn : ContHs 4 (fun t => (u t).n) τ) (hj : ContHs 3 (fun t => (u t).J) τ)
variable (ht : ContHs 1 (fun t => (u t).Jt) τ)

private theorem energy_upper (hw : VeeAssumption w) (K : ℝ) :
    ∃ P ≥ 0, ∀ ψ : Wf N 1, MemH12 ψ → energyTwo w K ψ ≤ P*normH12Sq ψ := by
  obtain ⟨K₀, hK₀, form⟩ := rg_Qf_bounds (N := N) hw
  let L := max K K₀
  let P := 2+L+K₀
  have hL : K₀ ≤ L := le_max_right _ _
  have hK : K ≤ L := le_max_left _ _
  have upper (x : Wf N 1) (hx : MemHsN 1 x) : rgQf w K x ≤ P*normHsSqN 1 x := by
    rw [rgQf_shift hx K L]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hK)
      (ne_normL2SqN_nonneg x))).trans (form L hL x hx).2
  refine ⟨P, by dsimp [P]; linarith, fun ψ hm => ?_⟩
  obtain ⟨h1,h2⟩ := (memH12_iff_memHsN_one ψ).1 hm
  rw [energyTwo, normH12Sq_eq hm, mul_add]
  exact add_le_add (upper ψ h1) (upper _ h2)

include he hw hc hB hC hu hn hj ht in
/-- The integrated scalar bound holds on the entire common interval. -/
theorem CutoffFamily.scalar_integrated (hτ : 0 ≤ τ) :
    ∃ R ≥ 0, ∀ m, (∀ t ∈ Icc 0 τ, MemHs 2 (f.scalar m t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (f.scalar m t)) volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (f.scalar m t)) ≤ R := by
  obtain ⟨K, _, _, A, hA, rate⟩ := cutoff_energy_rate b E hf he hw hc hB
  obtain ⟨P, hP, upper⟩ := energy_upper (N := N) hw K
  obtain ⟨Q, hQ, feedback⟩ := feedback_energy_bound (N := N) hw hB hc
  let Ymax := 1+P*C+C
  let H := A*Ymax^2 + Q*C^2/2
  have yp : 0 ≤ Ymax := by dsimp [Ymax]; positivity
  have hp : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨4*(Ymax+τ*H), by positivity, fun m => ?_⟩
  let z := f.z m
  let ψ (t : ℝ) : Wf N 1 := (z t).1.val.val
  let a t := (z t).2.1
  let Y t := 1+energyTwo w K (ψ t)+(a t)^2
  let W := f.scalar m
  let J t := normHsSq 2 (divCurrent (ψ t))
  let U t := normHsSq 2 (W t)
  obtain ⟨D, _, dom⟩ := spectral_current_control b E hf (f.L m) he (by decide) hw
  obtain ⟨Y', yr⟩ := rate (f.L m) u _ _ _ τ hu (f.flow m)
  have bounds t (hti : t ∈ Icc 0 τ) : MemHs 2 (W t) ∧ U t ≤ 2*Q*C^2 + 2*J t ∧
      J t ≤ D ∧ 0 ≤ Y t ∧ Y t ≤ Ymax := by
    let v := (u t).translate (z t).2.2
    have rv := (hu t hti).translate (z t).2.2
    have h := dom (z t).1
    have jm := h.2.2.2.1
    have size := (f.norms m t hti).1
    change 1+normH12Sq (ψ t)+(a t)^2 ≤ C at size
    obtain ⟨_, bm, base⟩ := feedback _ _ _ rv.n_hs rv.n_bound rv.j_hs rv.j_bound rv.jt_hs
      rv.jt_bound rv.floor (a t) (ψ t) h.2.1
    have ym : 0 ≤ normH12Sq (ψ t) := normH12Sq_nonneg' h.2.1
    have yy : 0 ≤ 1+normH12Sq (ψ t)+(a t)^2 := by linarith [sq_nonneg (a t)]
    have ubd := (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (nx_normHsSq_nonneg 2 _))).trans
      (base.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yy size 2) hQ))
    have jbd := h.2.2.2.2
    change J t ≤ D * ‖(f.z m t).1‖^4 at jbd
    rw [f.normalized m t hti, one_pow, mul_one] at jbd
    have below := (yr t hti).2.2
    change 1+normH12Sq (ψ t)+(a t)^2 ≤ 2*Y t at below
    refine ⟨bm.sub jm, (du_normHsSq_sub_le bm jm).trans ?_, jbd, by linarith only [yy,below], ?_⟩
    · change 2*normHsSq 2 (penaltyBase v.n v.J v.Jt w (a t) (ψ t)) + 2*J t ≤ _
      linarith only [ubd]
    · have mx : normH12Sq (ψ t) ≤ C := by linarith [sq_nonneg (a t)]
      have e := (upper _ h.2.1).trans (mul_le_mul_of_nonneg_left mx hP)
      dsimp only [Y,Ymax]
      linarith
  have iU : IntervalIntegrable U volume 0 τ := potential_H2_integrable_of_bounded hτ W
    (fun t hi => (bounds t hi).1.memL2) (f.scalar_continuous he hw hc hB hC hu hn hj ht m)
    (2*Q*C^2+2*D) (fun t hi => by
      obtain ⟨_, ub, jb, _⟩ := bounds t hi
      linarith only [ub,jb])
  have iF := (intervalIntegrable_const (a := 0) (b := τ) (c := H) (μ := volume)).sub (iU.const_mul (1/4))
  have energy := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hτ
    (g := Y) (fun t hi => (yr t hi).1.continuousWithinAt)
    (fun t hi => (hasDerivWithinAt_Ici_of_Icc (yr t (Ioo_subset_Icc_self hi)).1
      ⟨hi.1.le,hi.2⟩).mono Ioi_subset_Ici_self)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mp iF) (fun t hi => by
      have hi' := Ioo_subset_Icc_self hi
      obtain ⟨_, ub, _, yn, yb⟩ := bounds t hi'
      have h := (yr t hi').2.1
      change Y' t + J t / 2 ≤ A * Y t ^ 2 at h
      change Y' t ≤ H - (1/4)*U t
      dsimp only [H]
      linarith only [h, ub, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn yb 2) hA])
  change Y τ - Y 0 ≤ ∫ t in (0 : ℝ)..τ, H - (1/4)*U t at energy
  rw [intervalIntegral.integral_sub intervalIntegrable_const (iU.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at energy
  simp only [sub_zero, smul_eq_mul] at energy
  refine ⟨fun t hi => (bounds t hi).1, iU, ?_⟩
  change (∫ t in (0 : ℝ)..τ, U t) ≤ _
  linarith only [energy, (bounds τ (right_mem_Icc.mpr hτ)).2.2.2.1,
    (bounds 0 (left_mem_Icc.mpr hτ)).2.2.2.2]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
