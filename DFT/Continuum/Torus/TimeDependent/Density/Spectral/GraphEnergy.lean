/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphOperator

/-!
# Graph energy of a spectral solution

## Main results

The graph energy, its initial value, and the velocity have cutoff-independent bounds.
Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite) (L : ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hV : VeeAssumption Vee)

local notation3 "X" => ↥(b.energyProjection E hf L).range

omit [NeZero N] in
private theorem graph_mem_lp {a : Wf N D} (ha : MemL2N a) : Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [MemL2N] using ha

omit [NeZero N] in
private theorem graph_norm_sq (a : ℓ²(Fin N → Mom D, ℂ)) : ‖a‖ ^ 2 = normL2SqN a := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) a

omit [NeZero N] in
private theorem graph_cutoff_norm (z : exchangeSector N D fermionic) :
    ‖b.energyProjection E hf L z‖ ≤ ‖z‖ := by
  let := b.finiteDimensional_energySubspace E L (hf L)
  exact (b.energySubspace E L).norm_starProjection_apply_le z

omit [NeZero N] in
private theorem graph_project_norm {a : Wf N D} (ha : MemL2N a) :
    ‖spectralProject b E hf L a‖ ^ 2 ≤ normL2SqN a := by
  let z : ℓ²(Fin N → Mom D, ℂ) := ⟨a, graph_mem_lp ha⟩
  let S := (exchangeSector N D fermionic).toSubmodule
  change ‖(spectralProject b E hf L a).val‖ ^ 2 ≤ normL2SqN z
  rw [← graph_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [spectralProject, dite_eq_left (graph_mem_lp ha)]
  exact (graph_cutoff_norm b E hf L (S.orthogonalProjectionOnto z)).trans
    (S.norm_orthogonalProjectionOnto_apply_le z)

include he hV in
private theorem graph_h2 (x : X) : MemHsN 2 x.val.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact (spectralCutoff_graph b E hf he hV L).1 y

include hV in
/-- A shifted Hamiltonian graph norm controls the H² norm on the entire operator domain. -/
theorem spectralGraph_h2_le (K : ℝ) :
    ∃ C ≥ 0, ∀ a : Wf N D, MemHsN 2 a →
      normHsSqN 2 a ≤ C * (normL2SqN (hamK Vee K a) + normL2SqN a) := by
  obtain ⟨k, _, hInv⟩ := QM.ManyBody.Torus.exists_shiftedHamiltonian_inverse (N := N) hV
  obtain ⟨_, _, hB⟩ := rg_hamK_bound (N := N) hV K
  refine ⟨8 * (1 + (k - K) ^ 2), by positivity, fun a ha => ?_⟩
  let u := hamK Vee K a
  let d := ((k - K : ℝ) : ℂ) • a
  have hd : MemL2N d := rg_memL2N_csmul _ ha.memL2N
  have hu : MemL2N u := (hB _ ha).1
  have hsum : hamK Vee k a = u + d := by
    simp only [u, d, hamK, Complex.ofReal_sub, sub_smul]
    abel
  obtain ⟨v, _, _, hnorm, hunique⟩ := hInv (u + d) (hu.add hd)
  have hv := hunique a ha hsum
  rw [← hv] at hnorm
  have hle := normL2SqN_add_le hu hd
  have hd' : normL2SqN d = (k - K) ^ 2 * normL2SqN a := nx_normL2SqN_smul_real _ _
  rw [hd'] at hle
  change normHsSqN 2 a ≤ _ * (normL2SqN u + normL2SqN a)
  nlinarith [ne_normL2SqN_nonneg a, mul_nonneg (sq_nonneg (k - K)) (ne_normL2SqN_nonneg u)]

set_option maxHeartbeats 800000 in -- The projected initial datum has nested Hilbert coercions.
include he hV in
/-- Normalizing the projected datum increases its squared graph seminorm by at most four. -/
theorem spectralGraph_initial_le (K : ℝ) (a : exchangeSector N D fermionic)
    (ha : MemHsN 2 a.val) (hproj : 1 / 2 < ‖b.energyProjection E hf L a‖) :
    let p : X := ⟨b.energyProjection E hf L a, a, rfl⟩
    let x₀ : X := (‖p‖⁻¹ : ℝ) • p
    normL2SqN (hamK Vee K x₀.val.val) ≤ 4 * normL2SqN (hamK Vee K a.val) := by
  let p : X := ⟨b.energyProjection E hf L a, a, rfl⟩
  have hp : 1 / 2 < ‖p‖ := hproj
  obtain ⟨_, _, h0⟩ := ne_ham0_bound (N := N) hV
  let v : exchangeSector N D fermionic :=
    ⟨⟨hamAct Vee 0 a.val, graph_mem_lp (h0 _ ha).1⟩, by
      change IsSymm fermionic (hamAct Vee 0 a.val)
      simpa only [hamK, Complex.ofReal_zero, zero_smul, add_zero] using rg_isSymm_hamK hV 0 a.prop⟩
  let y := v + (K : ℂ) • a
  have hpy : hamK Vee K p.val.val = ⇑(b.energyProjection E hf L y).val := by
    have h := (spectralCutoff_graph b E hf he hV L).2 a v ha rfl
    rw [hamK, h, show y = v + (K : ℂ) • a from rfl, map_add, map_smul]
    rfl
  have hle : normL2SqN (hamK Vee K p.val.val) ≤ normL2SqN (hamK Vee K a.val) := by
    rw [hpy]
    change normL2SqN (b.energyProjection E hf L y).val ≤ normL2SqN y.val
    rw [← graph_norm_sq, ← graph_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (graph_cutoff_norm b E hf L y) 2
  change normL2SqN (hamK Vee K (((‖p‖⁻¹ : ℝ) : ℂ) • (p.val.val : Wf N D))) ≤ _
  rw [nx_hamK_smul, nx_normL2SqN_smul_real]
  have hi : ‖p‖⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
  have hi2 : ‖p‖⁻¹ ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg p)) hi 2).trans_eq (by norm_num)
  exact mul_le_mul hi2 hle (ne_normL2SqN_nonneg _) (by norm_num)

include he hV in
/-- The projected Schrödinger velocity is bounded independently of the energy cutoff. -/
theorem spectralLin_normSq_le (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (L : ℝ) (W : Fn D), MemL2 W → ∀ x : (b.energyProjection E hf L).range,
      ‖spectralLin b E hf L Vee W x‖ ^ 2 ≤ C * (1 + normL2Sq W) * normHsSqN 2 x.val.val := by
  obtain ⟨C, hC, h⟩ := nx_ham_sub_L2 (N := N) hD hV
  refine ⟨C, hC, fun L W hW x => ?_⟩
  have hzero : hamAct Vee 0 (0 : Wf N D) = 0 := by
    simpa using hamAct_smul Vee 0 (0 : ℂ) (0 : Wf N D)
  have hb := h W 0 x.val.val 0 hW (by simp [MemL2])
    (graph_h2 b E hf L he hV x) (by simp [MemHsN])
  simp only [hzero, sub_zero, normL2Sq, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, tsum_zero, zero_mul, add_zero] at hb
  rw [spectralLin, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (graph_project_norm b E hf L hb.1).trans (hb.2.trans_eq (by unfold normL2Sq; ring))

private theorem graph_mulOne_bound (hD : D ≤ 3) :
    ∃ C ≥ 0, ∀ (W : Fn D) (a : Wf N D), MemHs 2 W → MemHsN 2 a →
      MemHsN 2 (mulOne W a) ∧ normHsSqN 2 (mulOne W a) ≤ C * normHsSq 2 W * normHsSqN 2 a := by
  obtain ⟨C, hC, h⟩ := mulOne_bound_Hs (N := N) hD (s := 2) le_rfl
  refine ⟨C, hC, fun W a hW ha => ?_⟩
  have hm : Summable (fun p => (1 + kSqN p ^ 2) * totWeight (2 - (2 : ℕ)) p * ‖a p‖ ^ 2) := by
    simpa only [Nat.cast_ofNat, sub_self, totWeight, Real.rpow_zero, mul_one, MemHsN] using ha
  simpa only [Nat.cast_ofNat, sub_self, totWeight, Real.rpow_zero, mul_one, normHsSqN] using
    h W a hW hm

omit [NeZero N] in
private theorem graph_inner (x y : X) : inner ℂ x y = innerN x.val.val y.val.val := by
  change inner ℂ x.val.val y.val.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

set_option maxHeartbeats 1000000 in -- Pairings are transported through two Hilbert subspaces.
include he hV in
private theorem graph_rate_identity (hD : D ≤ 3) (K : ℝ) (x : X) {W : Fn D} (hW : MemHs 2 W) :
    let A := spectralGraphOperator b E hf L he hV K
    (inner ℂ (A x) (A (spectralLin b E hf L Vee W x))).re =
      (N : ℝ) * (innerN (A x).val.val (hamK Vee K (mulOne W x.val.val))).im := by
  let A := spectralGraphOperator b E hf L he hV K
  let a : Wf N D := x.val.val
  let z : X := A x - (K : ℂ) • x
  have hx := graph_h2 b E hf L he hV x
  have h2y := graph_h2 b E hf L he hV (A x)
  have h2z := graph_h2 b E hf L he hV (A (A x))
  have hA (u : X) : ⇑(A u).val.val = hamK Vee K u.val.val :=
    spectralGraphOperator_apply b E hf L he hV K u
  have hsym := spectralGraphOperator_symmetric b E hf L he hV K
  have hfree : (inner ℂ (A (A x)) z).im = 0 := by
    rw [show z = A x - (K : ℂ) • x from rfl, inner_sub_right, inner_smul_right,
      show inner ℂ (A (A x)) x = inner ℂ (A x) (A x) from hsym _ _]
    have h := hsym.im_inner_apply_self (A x)
    change (inner ℂ (A (A x)) (A x)).im = 0 at h
    have hi : (inner ℂ (A x) (A x)).im = 0 := inner_self_im (𝕜 := ℂ) _
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hi, h,
      mul_zero, zero_mul, add_zero, sub_zero]
  have hz : ⇑z.val.val = hamAct Vee 0 a := by
    change (⇑(A x).val.val : Wf N D) - (K : ℂ) • (x.val.val : Wf N D) = _
    rw [hA, hamK, add_sub_cancel_right]
  have hpot := rg_potAct_memL2N hD hW hx
  have hm0 := (ne_ham0_bound (N := N) hV).choose_spec.2 a hx
  have heq : hamAct Vee W a = (z.val.val : Wf N D) + potAct W a := by
    rw [hz, ne_ham0_eq]
    change kinAct a + potAct W a + veeAct Vee a = _
    abel
  obtain ⟨_, _, hum⟩ := graph_mulOne_bound (N := N) hD
  have hm := (hum W a hW hx).1
  have hred : innerN (A (A x)).val.val (potAct W a) =
      (N : ℂ) * innerN (A (A x)).val.val (mulOne W a) := by
    have hh := rg_inner_potAct_symm (A (A x)).val.prop x.val.prop (fun _ => 1) W
      (by rw [rgMul_one]; exact ne_summable_inner h2z.memL2N hm.memL2N)
    simpa only [rgMul_one] using hh
  let Z : Wf N D := (A (A x)).val.val
  have h0 : MemL2N (z.val.val : Wf N D) := by rw [hz]; exact hm0.1
  have hfull : MemL2N (hamAct Vee W a) := by rw [heq]; exact h0.add hpot
  have hf0 : (innerN Z z.val.val).im = 0 :=
    (congrArg Complex.im (graph_inner b E hf L (A (A x)) z)).symm.trans hfree
  have htest : innerN Z (mulOne W a) = innerN (A x).val.val (hamK Vee K (mulOne W a)) :=
    (congrArg (fun f => innerN f (mulOne W a)) (hA (A x))).trans (rg_hamK_sym hV K h2y hm).symm
  have hsplit : innerN Z (hamAct Vee W a) =
      innerN Z z.val.val + (N : ℂ) * innerN (A x).val.val (hamK Vee K (mulOne W a)) := by
    rw [heq, ne_inner_add_right (ne_summable_inner h2z.memL2N h0)
      (ne_summable_inner h2z.memL2N hpot)]
    exact congrArg₂ (· + ·) rfl (hred.trans (congrArg (fun v => (N : ℂ) * v) htest))
  let u := spectralLin b E hf L Vee W x
  have hmove : inner ℂ (A x) (A u) = inner ℂ (A (A x)) u := (hsym _ _).symm
  have hproj : inner ℂ (A (A x)) u = -I * innerN Z (hamAct Vee W a) :=
    (inner_smul_right _ _ _).trans (congrArg (fun v => -I * v)
      (spectralProject_inner b E hf L (A (A x)) hfull))
  change (inner ℂ (A x) (A u)).re = _
  rw [hmove, hproj, hsplit]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    hf0, zero_add, add_zero, neg_one_mul, zero_sub, neg_neg]
  rfl

set_option maxHeartbeats 1000000 in -- Chain rule for the graph operator on its range subtype.
include he hV in
/-- Along a normalized spectral solution the logarithmic graph energy has an upper derivative
bound independent of the cutoff. This is the graph estimate used after (3.9). -/
theorem spectralGraph_log_deriv_le (hD : D ≤ 3) (K : ℝ) :
    ∃ C ≥ 0, ∀ (L : ℝ) (ψ : ℝ → (b.energyProjection E hf L).range)
      (s : Set ℝ) (t : ℝ) (W : Fn D), MemHs 2 W → ‖ψ t‖ = 1 →
      HasDerivWithinAt ψ (spectralLin b E hf L Vee W (ψ t)) s t →
      ∃ d : ℝ, HasDerivWithinAt
        (fun u => Real.log (1 + normL2SqN (hamK Vee K (ψ u).val.val))) d s t ∧
        d ≤ C * (1 + normHsSq 2 W) := by
  obtain ⟨C, hC, hc⟩ := spectralGraph_h2_le (N := N) hV K
  obtain ⟨B, hB, hb⟩ := rg_hamK_bound (N := N) hV K
  obtain ⟨M, hM, hm⟩ := graph_mulOne_bound (N := N) hD
  refine ⟨N * (1 + B * M * C), by positivity, fun L ψ s t W hW hn hψ => ?_⟩
  let Rng := (b.energyProjection E hf L).range
  let A := spectralGraphOperator b E hf L he hV K
  let x := ψ t
  let v := spectralLin b E hf L Vee W x
  let a : Wf N D := x.val.val
  let p := mulOne W a
  let Y : Wf N D := (A x).val.val
  let G := normL2SqN Y
  let P := normL2SqN (hamK Vee K p)
  let w := normHsSq 2 W
  have hG : 0 ≤ G := ne_normL2SqN_nonneg _
  have hP : 0 ≤ P := ne_normL2SqN_nonneg _
  have hw : 0 ≤ w := nx_normHsSq_nonneg _ _
  have heq (u : Rng) : ‖A u‖ ^ 2 = normL2SqN (hamK Vee K u.val.val) := by
    change ‖(A u).val.val‖ ^ 2 = _
    rw [graph_norm_sq, spectralGraphOperator_apply]
  have hy : Y = hamK Vee K a := spectralGraphOperator_apply b E hf L he hV K x
  have hx := graph_h2 b E hf L he hV x
  have hunit : normL2SqN a = 1 := by
    change normL2SqN x.val.val = _
    rw [← graph_norm_sq]; change ‖ψ t‖ ^ 2 = _; rw [hn, one_pow]
  have ha : normHsSqN 2 a ≤ C * (1 + G) := by
    rw [show G = normL2SqN (hamK Vee K a) from congrArg normL2SqN hy, add_comm]
    simpa only [hunit] using hc a hx
  have hpm := hm W a hW hx
  have hbp := hb p hpm.1
  have hprod : P ≤ B * M * C * w * (1 + G) := by
    apply hbp.2.trans
    calc B * normHsSqN 2 p ≤ B * (M * w * (C * (1 + G))) :=
            mul_le_mul_of_nonneg_left (hpm.2.trans (mul_le_mul_of_nonneg_left ha
              (mul_nonneg hM hw))) hB
      _ = _ := by ring
  have hpair := ne_norm_inner_le (graph_h2 b E hf L he hV (A x)).memL2N hbp.1
  have him : (innerN Y (hamK Vee K p)).im ≤ √G * √P :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hpair)
  have hquad : 2 * (innerN Y (hamK Vee K p)).im ≤ G + P := by
    nlinarith [sq_nonneg (√G - √P), Real.sq_sqrt hG, Real.sq_sqrt hP]
  let : InnerProductSpace ℝ Rng := InnerProductSpace.rclikeToReal ℂ Rng
  have hab : HasDerivWithinAt (fun u => A (ψ u)) (A v) s t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hψ
  have hd := hab.norm_sq
  rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] at hd
  have hid : (inner ℂ (A x) (A v)).re = N * (innerN Y (hamK Vee K p)).im :=
    graph_rate_identity b E hf L he hV hD K x hW
  change HasDerivWithinAt (fun u => ‖A (ψ u)‖ ^ 2) (2 * (inner ℂ (A x) (A v)).re) s t at hd
  rw [hid] at hd
  simp only [heq] at hd
  have hpos : 0 < 1 + normL2SqN (hamK Vee K a) := by linarith [ne_normL2SqN_nonneg (hamK Vee K a)]
  refine ⟨_, ((hd.const_add 1).log hpos.ne'), ?_⟩
  apply (div_le_iff₀ hpos).2
  change 2 * (N * (innerN Y (hamK Vee K p)).im) ≤ _ * (1 + normL2SqN (hamK Vee K a))
  rw [← hy]
  change _ ≤ (N : ℝ) * (1 + B * M * C) * (1 + w) * (1 + G)
  calc 2 * (N * (innerN Y (hamK Vee K p)).im) ≤ (N : ℝ) * (G + P) := by
          nlinarith [mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ (N : ℝ) * (G + B * M * C * w * (1 + G)) := by gcongr
    _ ≤ _ := by
      apply sub_nonneg.mp
      ring_nf
      positivity

end DFT.Continuum.Torus.TimeDependent.Density
