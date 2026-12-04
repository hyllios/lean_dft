/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Momentum
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphOperator

/-!
# Energy of the interacting spectral approximation

## Main results

The positive Hamiltonian form contracts under energy projection, including on the form
domain. The full second energy along the projected equation has derivative `rgD` for
a momentum symbol agreeing with the exact one on the range.
All declarations are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp InnerProductSpace ComplexConjugate

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hV : VeeAssumption Vee)

local notation3 "X" => ↥(b.energyProjection E hf L).range

omit [NeZero N] in
private theorem energy_mem_lp {a : Wf N D} (ha : MemL2N a) : Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [MemL2N] using ha

omit [NeZero N] in
private theorem energy_inner (x y : exchangeSector N D fermionic) :
    inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

include he hV in
private theorem energy_range_h2 (x : X) : MemHsN 2 x.val.val := by
  obtain ⟨z, hz⟩ := x.prop
  rw [← hz]
  exact (spectralCutoff_graph b E hf he hV L).1 z

private noncomputable def energy_project : exchangeSector N D fermionic →L[ℂ] X :=
  (b.energyProjection E hf L).codRestrict _ (fun x => ⟨x, rfl⟩)

include he hV in
private theorem energy_form_repr (K : ℝ) (x : X) :
    rgQf Vee K x.val.val = (inner ℂ x (spectralGraphOperator b E hf L he hV K x)).re := by
  change _ = (inner ℂ x.val (spectralGraphOperator b E hf L he hV K x).val).re
  rw [energy_inner, spectralGraphOperator_apply, rg_Q_eq hV K (energy_range_h2 b E hf L he hV x)]

include he hV in
private theorem energy_smooth_form_le (K : ℝ)
    (hK : ∀ u : Wf N D, MemHsN 1 u → 0 ≤ rgQf Vee K u)
    (x : exchangeSector N D fermionic) (hx : MemHsN 2 x.val) :
    rgQf Vee K (b.energyProjection E hf L x).val ≤ rgQf Vee K x.val := by
  let P := b.energyProjection E hf L
  let p := energy_project b E hf L x
  let r := x - p.val
  have hp := energy_range_h2 b E hf L he hV p
  have hr : MemHsN 2 r.val := ne_memHsN_sub hx hp
  have hHm (z : Wf N D) (hz : MemHsN 2 z) : MemL2N (hamK Vee K z) := by
    obtain ⟨_, _, hb⟩ := rg_hamK_bound (N := N) hV K
    exact (hb z hz).1
  let v := spectralGraphOperator b E hf L he hV K p
  have hv := spectralGraphOperator_apply b E hf L he hV K p
  have horth : innerN r.val (hamK Vee K p.val.val) = 0 := by
    rw [← hv, ← energy_inner]
    let := b.finiteDimensional_energySubspace E L (hf L)
    have hm := v.prop
    change v.val ∈ (b.energySubspace E L).starProjection.range at hm
    rw [Submodule.range_starProjection] at hm
    exact Submodule.starProjection_inner_eq_zero x v.val hm
  have hcross : innerN p.val.val (hamK Vee K r.val) = 0 := by
    rw [rg_hamK_sym hV K hp hr, ne_inner_conj, horth, map_zero]
  have hrep : (x.val : Wf N D) = (r.val : Wf N D) + (p.val.val : Wf N D) := by
    change (x.val : Wf N D) = ((x.val : Wf N D) - (p.val.val : Wf N D)) + (p.val.val : Wf N D)
    abel
  have hquad : rgQf Vee K x.val = rgQf Vee K r.val + rgQf Vee K p.val.val := by
    rw [← rg_Q_eq hV K hx, ← rg_Q_eq hV K hr, ← rg_Q_eq hV K hp, hrep,
      nx_hamK_add hV K hr hp]
    have a := hHm r.val hr
    have d := hHm p.val.val hp
    rw [ne_inner_add_left (ne_summable_inner hr.memL2N (a.add d))
      (ne_summable_inner hp.memL2N (a.add d)),
      ne_inner_add_right (ne_summable_inner hr.memL2N a) (ne_summable_inner hr.memL2N d),
      ne_inner_add_right (ne_summable_inner hp.memL2N a) (ne_summable_inner hp.memL2N d),
      horth, hcross, zero_add, add_zero, Complex.add_re]
  change rgQf Vee K p.val.val ≤ _
  rw [hquad]
  exact le_add_of_nonneg_left (hK _ (ne_memHsN_one hr).1)

include he hV in
/-- The spectral projection contracts the positive shifted Hamiltonian form on its H¹ domain. -/
theorem spectral_form_le (K : ℝ) (hK : ∀ u : Wf N D, MemHsN 1 u → 0 ≤ rgQf Vee K u)
    (x : exchangeSector N D fermionic) (hx : MemHsN 1 x.val) :
    rgQf Vee K (b.energyProjection E hf L x).val ≤ rgQf Vee K x.val := by
  let z (n : ℕ) : exchangeSector N D fermionic :=
    ⟨⟨truncN n x.val, energy_mem_lp (memHsN_of_finite_support
        (finite_support_truncN n x.val) 2).memL2N⟩, by
      intro σ p
      simp only [truncN, kSqN_comp_perm]
      split <;> simp [x.prop σ p]⟩
  have hz (n) : MemHsN 2 (z n).val :=
    memHsN_of_finite_support (finite_support_truncN n x.val) 2
  have hzn : Tendsto z atTop (𝓝 x) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := tendsto_normHsSqN_truncN_sub (s := 1) hx
    have hlim : Tendsto (fun n => normL2SqN ((z n - x).val : Wf N D)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => ne_normL2SqN_nonneg _) (fun n =>
        nx_L2_le_H1 (ne_memHsN_sub (ne_memHsN_one (hz n)).1 hx)) h
    have hn (u : exchangeSector N D fermionic) : ‖u‖ ^ 2 = normL2SqN u.val := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u.val
    simpa only [← hn, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt
  let J := energy_project b E hf L
  let A := spectralGraphOperator b E hf L he hV K
  have hc : Continuous (fun y => (inner ℂ (J y) (A (J y))).re) :=
    Complex.continuous_re.comp (J.continuous.inner (𝕜 := ℂ) (A.continuous.comp J.continuous))
  have hl : Tendsto (fun n => rgQf Vee K (J (z n)).val.val) atTop
      (𝓝 (rgQf Vee K (J x).val.val)) := by
    simp only [energy_form_repr b E hf L he hV K]
    exact (hc.tendsto x).comp hzn
  exact le_of_tendsto_of_tendsto' hl (tendsto_rgQf_truncN hV K hx) (fun n =>
    energy_smooth_form_le b E hf L he hV K hK (z n) (hz n))

private noncomputable def energy_symbol
    (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G) : X →L[ℂ] X :=
  (sectorSymbol g hg).restrict (fun _ ⟨z, hz⟩ => ⟨sectorSymbol g hg z,
    (spectral_symbol_commute b E hf L he hV g hg z).symm.trans (congrArg _ hz)⟩)

private theorem energy_symbol_coeff (g : Mom D → ℝ) {G : ℝ} (hg : ∀ q, |g q| ≤ G) (x : X) :
    ⇑((energy_symbol b E hf L he hV g hg x).val.val) = rgMul g x.val.val :=
  sectorSymbol_apply g hg x.val

omit [NeZero N] in
private theorem energy_full_symbol {M : ℝ}
    (hM : ∀ x : X, ∀ p, x.val.val p ≠ 0 → rgB M (totalMom p) = kSq (totalMom p)) (x : X) :
    rgMul (rgB M) x.val.val = pSqAct x.val.val := by
  funext p
  by_cases hp : x.val.val p = 0
  · simp [rgMul, pSqAct, hp]
  · simp only [pSqAct, rgMul, hM x p hp]

include he hV in
private theorem energy_pSq_projection (x d : exchangeSector N D fermionic)
    (hd : (d.val : Wf N D) = pSqAct x.val) :
    pSqAct (b.energyProjection E hf L x).val = (b.energyProjection E hf L d).val := by
  obtain ⟨M, _, hm⟩ := spectral_symbol_cutoff b E hf L he hV
  let P := b.energyProjection E hf L
  let B := sectorSymbol (fermionic := fermionic) (N := N) (rgB (D := D) M) (rg_rgB_abs_le M)
  have hmatch (v : exchangeSector N D fermionic) : rgMul (rgB M) (P v).val = pSqAct (P v).val :=
    energy_full_symbol b E hf L (fun z => (hm z).1) (energy_project b E hf L v)
  have hbeq : B (P x) = P d := by
    rw [show B (P x) = P (B x) from spectral_symbol_commute b E hf L he hV _ _ x]
    apply ext_inner_right ℂ
    intro y
    let := b.finiteDimensional_energySubspace E L (hf L)
    have hs (v w : exchangeSector N D fermionic) :
        inner ℂ (P v) w = inner ℂ v (P w) :=
      (b.energySubspace E L).inner_starProjection_left_eq_right v w
    rw [hs, hs, energy_inner, energy_inner, hd]
    change innerN (rgMul (rgB M) x.val) (P y).val = innerN (rgMul kSq x.val) (P y).val
    rw [rg_inner_rgMul, rg_inner_rgMul, hmatch]
    rfl
  exact (hmatch x).symm.trans (by exact congrArg (fun v => (v.val : Wf N D)) hbeq)

set_option maxHeartbeats 1000000 in -- Coerce the real scalar through both complex subspaces.
include he hV in
private theorem energy_form_scale (K r : ℝ) (x : X) :
    rgQf Vee K (r • (x.val.val : Wf N D)) = r ^ 2 * rgQf Vee K x.val.val := by
  change rgQf Vee K (r • x : X).val.val = _
  rw [energy_form_repr b E hf L he hV, energy_form_repr b E hf L he hV]
  let A := spectralGraphOperator b E hf L he hV K
  change (inner ℂ (r • x) (A (r • x))).re = _
  have heq : r • x = (r : ℂ) • x := by
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext p
    exact Complex.real_smul
  rw [heq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change r * (r * (inner ℂ x (A x)).re) = r ^ 2 * (inner ℂ x (A x)).re
  ring

set_option maxHeartbeats 1000000 in -- Compare both nested spectral form contributions.
include he hV in
/-- The normalized initial projected energy is bounded uniformly by four times the initial
energy, under the projection threshold of Lemma 3.6. -/
theorem spectral_initial_energy_le (K : ℝ) (hK : ∀ u : Wf N D, MemHsN 1 u → 0 ≤ rgQf Vee K u)
    (x : exchangeSector N D fermionic) (hx : MemH12 x.val)
    (hL : 1 / 2 < ‖b.energyProjection E hf L x‖) :
    let p := b.energyProjection E hf L x
    energyTwo Vee K ((‖p‖⁻¹ : ℝ) • (p.val : Wf N D)) ≤ 4 * energyTwo Vee K x.val := by
  let P := b.energyProjection E hf L
  let p := energy_project b E hf L x
  obtain ⟨hx₁, hx₂⟩ := (memH12_iff_memHsN_one _).1 hx
  let d : exchangeSector N D fermionic := ⟨⟨pSqAct x.val, energy_mem_lp (memL2N_of_memHsN hx₂)⟩,
    rg_isSymm_rgMul _ x.prop⟩
  let q := energy_project b E hf L d
  have hq : pSqAct p.val.val = q.val.val := energy_pSq_projection b E hf L he hV x d rfl
  let r := ‖P x‖⁻¹
  have hscale : energyTwo Vee K (r • (p.val.val : Wf N D)) =
      r ^ 2 * (rgQf Vee K p.val.val + rgQf Vee K q.val.val) := by
    rw [energyTwo, pSqAct, rgMul_rsmul]
    change rgQf Vee K _ + rgQf Vee K (r • pSqAct p.val.val) = _
    rw [hq, energy_form_scale b E hf L he hV K r p, energy_form_scale b E hf L he hV K r q,
      mul_add]
  have hnorm : r ^ 2 ≤ 4 := by
    have hp : 0 < ‖P x‖ := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hL
    have hi : r ≤ 2 := (inv_le_comm₀ hp (by norm_num : 0 < (2 : ℝ))).mpr (by linarith)
    nlinarith [inv_nonneg.mpr hp.le, mul_nonneg (show 0 ≤ r from inv_nonneg.mpr hp.le)
      (sub_nonneg.mpr hi)]
  have hs := add_le_add (spectral_form_le b E hf L he hV K hK x hx₁)
    (spectral_form_le b E hf L he hV K hK d hx₂)
  change energyTwo Vee K (r • (p.val.val : Wf N D)) ≤ _
  rw [hscale]
  exact mul_le_mul hnorm hs (add_nonneg
    (hK _ (ne_memHsN_one (energy_range_h2 b E hf L he hV p)).1)
    (hK _ (ne_memHsN_one (energy_range_h2 b E hf L he hV q)).1)) (by norm_num)

set_option maxHeartbeats 1200000 in -- Differentiate bounded operators on the nested range.
include he hV in
private theorem energy_deriv_symbol (hD : D ≤ 3) (K : ℝ) (g : Mom D → ℝ)
    {G : ℝ} (hg : ∀ q, |g q| ≤ G) {W : Fn D} (hW : MemL2 W) {ψ : ℝ → X} {s : Set ℝ}
    {t : ℝ} (hd : HasDerivWithinAt ψ (spectralLin b E hf L Vee W (ψ t)) s t) :
    HasDerivWithinAt (fun u => rgQf Vee K (rgMul g (ψ u).val.val))
      (2 * (innerN (hamK Vee K (rgMul g (ψ t).val.val))
        (rgMul g (potAct W (ψ t).val.val))).im) s t := by
  let B := energy_symbol b E hf L he hV g hg
  let A := spectralGraphOperator b E hf L he hV K
  let x := ψ t
  let d := spectralLin b E hf L Vee W x
  let a : Wf N D := x.val.val
  let H := hamAct Vee W a
  let Y := potAct W a
  have ha : MemHsN 2 a := energy_range_h2 b E hf L he hV x
  have hpot : MemL2N Y := ne_potAct_memL2N hD hW ha
  have hH : MemL2N H := by
    obtain ⟨_, _, hv⟩ := ne_veeAct_bound (N := N) hV
    exact ((ne_kinAct_bound ha).1.add hpot).add (hv _ (ne_memHsN_one ha).1).1
  have hB (z : X) : ⇑(B z).val.val = rgMul g z.val.val :=
    energy_symbol_coeff b E hf L he hV g hg z
  have hi (z w : X) : inner ℂ z w = innerN z.val.val w.val.val := energy_inner z.val w.val
  have hBs (z w : X) : inner ℂ (B z) w = inner ℂ z (B w) := by
    rw [hi, hi, hB, hB, rg_inner_rgMul]
  have hAs (z w : X) : inner ℂ z (A w) = inner ℂ (A z) w :=
    ((spectralGraphOperator_symmetric b E hf L he hV K) z w).symm
  have hbd : HasDerivWithinAt (fun u => B (ψ u)) (B d) s t :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have habd : HasDerivWithinAt (fun u => A (B (ψ u))) (A (B d)) s t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hbd
  have hder := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hbd.inner ℂ habd)
  have heq (u : ℝ) : rgQf Vee K (rgMul g (ψ u).val.val) =
      (inner ℂ (B (ψ u)) (A (B (ψ u)))).re := by
    rw [← hB, energy_form_repr b E hf L he hV K]
  simp_rw [heq]
  refine hder.congr_deriv ?_
  change (inner ℂ (B x) (A (B d)) + inner ℂ (B d) (A (B x))).re = _
  have hpair : (inner ℂ (A (B x)) (B d)).re =
      (innerN (rgMul g (-I • H)) (hamK Vee K (rgMul g a))).re := by
    rw [← hBs]
    change (inner ℂ (B (A (B x))) (-I • spectralProject b E hf L H)).re = _
    rw [inner_smul_right, spectralProject_inner b E hf L _ hH, hB,
      spectralGraphOperator_apply, hB, rg_inner_rgMul, ← ne_inner_smul_right, ← rgMul_smul,
      ne_inner_conj, Complex.conj_re]
  have hgb : MemHsN 2 (rgMul g a) := by
    rw [← show ⇑(B x).val.val = rgMul g a from hB x]
    exact energy_range_h2 b E hf L he hV _
  have hgp : MemL2N (rgMul g Y) := by
    have hh := rg_rgMul_weighted hg (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (Φ := Y) (by simpa [MemL2N] using hpot)
    simpa [MemL2N] using hh.1
  have hraw := rg_re_deriv_eq hV K hgb hgp (Φ' := rgMul g (-I • H)) (by
    rw [← rgMul_smul, smul_smul, show I * -I = 1 by simp, one_smul]
    dsimp only [H, Y]
    rw [rg_hamAct_eq Vee W K, rg_hamK_rgMul]
    funext p
    simp only [rgMul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  rw [Complex.add_re, hAs, ← inner_conj_symm (B d) (A (B x)), Complex.conj_re,
    hpair, ← two_mul]
  exact hraw

include he hV in
/-- The energy derivative along the spectral equation is the exact regularized force term. -/
theorem spectral_energy_deriv (hD : D ≤ 3) (K M : ℝ)
    (hM : ∀ x : X, ∀ p, x.val.val p ≠ 0 → rgB M (totalMom p) = kSq (totalMom p))
    {W : Fn D} (hW : MemL2 W) {ψ : ℝ → X} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt ψ (spectralLin b E hf L Vee W (ψ t)) s t) :
    HasDerivWithinAt (fun u => energyTwo Vee K (ψ u).val.val)
      (rgD Vee K M W (ψ t).val.val) s t := by
  have h1 := energy_deriv_symbol b E hf L he hV hD K (fun _ => 1)
    (G := 1) (fun _ => by norm_num) hW hd
  simp only [rgMul_one] at h1
  have h2 := energy_deriv_symbol b E hf L he hV hD K (rgB M) (rg_rgB_abs_le M) hW hd
  have hfun (u : ℝ) := energy_full_symbol b E hf L hM (ψ u)
  have hsum := h1.add h2
  have heq : (fun u => rgQf Vee K (ψ u).val.val) +
      (fun u => rgQf Vee K (rgMul (rgB M) (ψ u).val.val)) =
      (fun u => energyTwo Vee K (ψ u).val.val) := by
    funext u
    rw [Pi.add_apply, energyTwo, hfun]
  rw [heq] at hsum
  exact hsum

end DFT.Continuum.Torus.TimeDependent.Density
