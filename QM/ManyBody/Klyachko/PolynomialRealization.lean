/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import QM.ManyBody.Klyachko.FiniteTests
import QM.ManyBody.Wavefunction.Brillouin

/-!
# Realizing occupations from a polynomial of prescribed weight

## Main results

* `rdm1_of_maximizing_weightPolynomial` computes the one-body matrix of every maximizer.
* `exists_rdm1_of_weightPolynomial` gives a pure realization of the normalized weight.
* `exists_rdm1_of_rational_weightPolynomials` extends these realizations to every admissible
  real spectrum once polynomials exist for the admissible rational spectra.
-/

namespace QM.ManyBody.Klyachko

open Matrix Filter
open scoped Topology

variable {d N m : ℕ}

/-- Evaluate a polynomial in the amplitudes of the configurations of size `N`. -/
noncomputable def sectorEval (P : MvPolynomial (Conf d N) ℂ) (z : Fock d) : ℂ :=
  MvPolynomial.eval (fun s : Conf d N => z s.val) P

/-- The transformation law of a polynomial under invertible lower triangular orbital maps. -/
def HasOrbitalWeight (P : MvPolynomial (Conf d N) ℂ) (k : Fin d → ℕ) : Prop :=
  ∀ (b : Matrix (Fin d) (Fin d) ℂ), b.IsLowerTriangular → IsUnit b →
    ∀ z : Fock d, numTotOp z = (N : ℂ) • z →
      sectorEval P (modeRotOp b z) = (∏ i, b i i ^ k i) * sectorEval P z

private lemma sectorEval_smul {P : MvPolynomial (Conf d N) ℂ} (hP : P.IsHomogeneous m)
    (a : ℂ) (z : Fock d) : sectorEval P (a • z) = a ^ m * sectorEval P z :=
  hP.eval_smul a _

private lemma sectorEval_bound {P : MvPolynomial (Conf d N) ℂ} (hP : P.IsHomogeneous m)
    (hm : 0 < m) {ψ : Fock d} (hmax : ∀ z, IsNState N z → ‖sectorEval P z‖ ≤ ‖sectorEval P ψ‖)
    {z : Fock d} (hz : numTotOp z = (N : ℂ) • z) :
    ‖sectorEval P z‖ ≤ ‖z‖ ^ m * ‖sectorEval P ψ‖ := by
  by_cases zero : z = 0
  · subst z
    have e := sectorEval_smul hP 0 (0 : Fock d)
    simp [zero_pow hm.ne'] at e
    simp [e, zero_pow hm.ne']
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have hpos := norm_pos_iff.mpr zero
  have hu : IsNState N (c • z) := ⟨by rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne'],
    by rw [map_smul, hz, smul_comm]⟩
  have bound := hmax _ hu
  rw [sectorEval_smul hP, norm_mul, norm_pow, hc, inv_pow, ← div_eq_inv_mul] at bound
  simpa [mul_comm] using (div_le_iff₀ (pow_pos hpos m)).mp bound

private lemma exists_sectorEval_ne_zero {P : MvPolynomial (Conf d N) ℂ}
    (hP : P.IsHomogeneous m) (hne : P ≠ 0) :
    ∃ z : Fock d, numTotOp z = (N : ℂ) • z ∧ sectorEval P z ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x P ≠ 0 := by
    by_contra! h
    exact hne (hP.eq_zero_of_forall_eval_eq_zero h)
  let z : Fock d := WithLp.toLp 2 fun s => if hs : s.card = N then x ⟨s, hs⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · ext s
    change (numTot *ᵥ z.ofLp) s = (N : ℂ) * z s
    rw [numTot_mulVec]
    by_cases h : s.card = N <;> simp [z, h]
  · have coords : (fun s : Conf d N => z s.val) = x := by
      funext s
      simp [z, s.property]
    simpa only [sectorEval, coords] using hx

/-- The identity on orbitals acts as the identity on the Fock space. -/
lemma modeRotOp_one_apply (z : Fock d) : modeRotOp 1 z = z := by
  have h : modeRot (1 : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    ext_of_mulVec_single fun s => (modeRot_one_mulVec_single s).trans (one_mulVec _).symm
  simp [modeRotOp, h]

private lemma hasDerivAt_modeRot_line (K : Matrix (Fin d) (Fin d) ℂ) (z : Fock d) :
    HasDerivAt (fun t : ℝ => modeRotOp (1 + (t : ℂ) • K) z) (toFockCLM (oneBody K) z) 0 := by
  let B (t : ℝ) := 1 + (t : ℂ) • K
  have entry (s x : Finset (Fin d)) :
      HasDerivAt (fun t => modeRot (B t) x s) (oneBody K x s) 0 := by
    have e (k j) : HasDerivAt (fun t => rotOrb (B t) s rfl k j)
        (K.col (s.orderEmbOfFin rfl k) j) 0 := by
      let q := s.orderEmbOfFin rfl k
      change HasDerivAt (fun t : ℝ => (1 : Matrix (Fin d) (Fin d) ℂ) j q + (t : ℂ) * K j q)
        (K j q) 0
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (K j q)).const_add
        ((1 : Matrix (Fin d) (Fin d) ℂ) j q)
    have h := hasDerivAt_strV e x
    have val := congrFun (oneBody_mulVec_single_eq_sum K s) x
    simp only [mulVec_single_one, Finset.sum_apply] at val
    simpa [B, modeRot, ← val] using h
  have coord : HasDerivAt (fun t => modeRot (B t) *ᵥ z.ofLp) (oneBody K *ᵥ z.ofLp) 0 :=
    hasDerivAt_pi.mpr fun x => HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      (entry s x).mul_const (z s)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Finset (Fin d) => ℂ)).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 coord

private lemma orbit_bound {P : MvPolynomial (Conf d N) ℂ} (hP : P.IsHomogeneous m) (hm : 0 < m)
    {k : Fin d → ℕ} (hw : HasOrbitalWeight P k) {ψ : Fock d} (hψ : IsNState N ψ)
    (hmax : ∀ z, IsNState N z → ‖sectorEval P z‖ ≤ ‖sectorEval P ψ‖)
    (hnz : sectorEval P ψ ≠ 0) {b : Matrix (Fin d) (Fin d) ℂ}
    (hl : b.IsLowerTriangular) (hu : IsUnit b) :
    ‖∏ i, b i i ^ k i‖ ^ 2 ≤ (‖modeRotOp b ψ‖ ^ 2) ^ m := by
  have hcomm := congrArg (fun A : Fock d →L[ℂ] Fock d => A ψ) (numTotOp_mul_modeRotOp b)
  have he : numTotOp (modeRotOp b ψ) = (N : ℂ) • modeRotOp b ψ := by
    simpa only [_root_.mul_apply_eq_comp, Function.comp_apply, hψ.2, map_smul] using hcomm
  have hb := sectorEval_bound hP hm hmax he
  rw [hw b hl hu ψ hψ.2, norm_mul] at hb
  have h := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hnz)).mp hb
  simpa only [← pow_mul, Nat.mul_comm m 2] using pow_le_pow_left₀ (norm_nonneg _) h 2

-- Along I + t c Eᵢⱼ only one diagonal weight can change. Stationarity gives both
-- components of each density entry by varying the complex coefficient c.
private lemma weight_variation {P : MvPolynomial (Conf d N) ℂ} (hP : P.IsHomogeneous m)
    (hm : 0 < m) {k : Fin d → ℕ} (hw : HasOrbitalWeight P k) {ψ : Fock d} (hψ : IsNState N ψ)
    (hmax : ∀ z, IsNState N z → ‖sectorEval P z‖ ≤ ‖sectorEval P ψ‖)
    (hnz : sectorEval P ψ ≠ 0) (i j : Fin d) (hij : j ≤ i) (c : ℂ) :
    (m : ℝ) * (c * rdm1 ψ i j).re = (k i : ℝ) * (if i = j then c else 0).re := by
  let K := Matrix.single i j c
  let B (t : ℝ) := 1 + (t : ℂ) • K
  let u := if i = j then c else 0
  let χ (t : ℝ) := (1 + (t : ℂ) * u) ^ k i
  have B0 : B 0 = 1 := by simp [B]
  have χ0 : χ 0 = 1 := by simp [χ]
  have hl (t) : (B t).IsLowerTriangular := by
    intro a b hab
    change a < b at hab
    have ne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact hab.not_ge hij
    simp [B, K, hab.ne, ne]
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (B t) := by
    have hc : Continuous (fun t => (B t).det) := by unfold B; fun_prop
    have hne := hc.continuousAt.eventually_ne (show (B 0).det ≠ 0 by simp [B0])
    exact hne.mono fun t ht => (B t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ht)
  have char_eq (t) : (∏ x, B t x x ^ k x) = χ t := by
    rw [Finset.prod_eq_single i]
    · simp [B, K, χ, u, Matrix.single_apply, eq_comm]
    · intro a _ ha
      simp [B, K, ha.symm]
    · simp
  let f (t : ℝ) := (‖modeRotOp (B t) ψ‖ ^ 2) ^ m
  let g (t : ℝ) := ‖χ t‖ ^ 2
  have hmin : IsLocalMin (fun t => f t - g t) 0 := by
    filter_upwards [hu] with t ht
    have hb := orbit_bound hP hm hw hψ hmax hnz (hl t) ht
    rw [char_eq] at hb
    simpa [f, g, B0, χ0, modeRotOp_one_apply, hψ.1] using sub_nonneg.mpr hb
  have hf : HasDerivAt f ((m : ℝ) * (2 * (c * rdm1 ψ i j).re)) 0 := by
    let := InnerProductSpace.rclikeToReal ℂ (Fock d)
    have h := ((hasDerivAt_modeRot_line K ψ).norm_sq).pow m
    simpa [Pi.pow_def, f, B, K, modeRotOp_one_apply, hψ.1, real_inner_eq_re_inner ℂ, oneBody_single,
      rdm1, creOp, annOp, inner_smul_right] using h
  have hχ : HasDerivAt χ ((k i : ℂ) * u) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).add
      (Complex.ofRealCLM.hasDerivAt.mul_const u)).pow (k i)
    simpa [χ, Pi.add_def, Pi.pow_def] using h
  have hg := hχ.norm_sq
  rw [χ0, Complex.inner] at hg
  have eq := hmin.hasDerivAt_eq_zero (hf.sub hg)
  by_cases h : i = j
  · simp [h, u, Complex.mul_re] at eq ⊢
    linarith
  · simpa [h, u, hm.ne', Complex.mul_re] using eq

/-- At every unit maximizer the normalized polynomial weight is the full one-body matrix. -/
theorem rdm1_of_maximizing_weightPolynomial {P : MvPolynomial (Conf d N) ℂ} (hne : P ≠ 0)
    (hP : P.IsHomogeneous m) (hm : 0 < m) {k : Fin d → ℕ} (hw : HasOrbitalWeight P k)
    {ψ : Fock d} (hψ : IsNState N ψ)
    (hmax : ∀ z, IsNState N z → ‖sectorEval P z‖ ≤ ‖sectorEval P ψ‖) :
    rdm1 ψ = diagonal fun i => (k i : ℂ) / m := by
  obtain ⟨z, hz, hval⟩ := exists_sectorEval_ne_zero hP hne
  have hnz : sectorEval P ψ ≠ 0 := by
    intro e
    have hb := sectorEval_bound hP hm hmax hz
    rw [e, norm_zero, mul_zero] at hb
    exact hval (norm_le_zero_iff.mp hb)
  have lower (i j : Fin d) (hij : j ≤ i) :
      rdm1 ψ i j = if i = j then (k i : ℂ) / m else 0 := by
    have re := weight_variation hP hm hw hψ hmax hnz i j hij 1
    have im := weight_variation hP hm hw hψ hmax hnz i j hij Complex.I
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    by_cases h : i = j
    · simp only [h, one_mul, ↓reduceIte, Complex.one_re, mul_one, Complex.mul_re, Complex.I_re,
        zero_mul, Complex.I_im, zero_sub, mul_neg, mul_zero, neg_eq_zero, mul_eq_zero,
        Nat.cast_eq_zero, hm.ne', false_or] at re im ⊢
      apply Complex.ext
      · rw [Complex.div_natCast_re, Complex.natCast_re]
        apply (eq_div_iff hm'.ne').mpr
        linarith
      · simpa [Complex.div_natCast_im] using im
    · simp only [one_mul, h, ↓reduceIte, Complex.zero_re, mul_zero, mul_eq_zero, Nat.cast_eq_zero,
        hm.ne', false_or, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, zero_sub,
        mul_neg, neg_eq_zero] at re im ⊢
      exact Complex.ext re im
  ext i j
  rcases le_total j i with h | h
  · simpa only [diagonal_apply] using lower i j h
  · have e := (rdm1_isHermitian ψ).apply i j
    rw [← e, lower j i h]
    by_cases he : i = j <;> simp [he, eq_comm]

/-- A nonzero polynomial of prescribed weight supplies a pure state with that diagonal RDM. -/
theorem exists_rdm1_of_weightPolynomial (hNd : N ≤ d) {P : MvPolynomial (Conf d N) ℂ}
    (hne : P ≠ 0) (hP : P.IsHomogeneous m) (hm : 0 < m) {k : Fin d → ℕ}
    (hw : HasOrbitalWeight P k) :
    ∃ ψ : Fock d, IsNState N ψ ∧ rdm1 ψ = diagonal fun i => (k i : ℂ) / m := by
  let S := {ψ : Fock d | IsNState N ψ}
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ (α := Fin d)) (n := N) (by simpa using hNd)
  have nonempty : S.Nonempty :=
    ⟨EuclideanSpace.single s 1, by simpa [S, hs] using isNState_single s⟩
  have hc : Continuous (sectorEval P) :=
    P.continuous_eval.comp (continuous_pi fun s => PiLp.continuous_apply 2 _ s.val)
  obtain ⟨ψ, hψ, hmax⟩ := (isCompact_isNState d N).exists_isMaxOn nonempty hc.norm.continuousOn
  exact ⟨ψ, hψ, rdm1_of_maximizing_weightPolynomial hne hP hm hw hψ (fun _ hz => hmax hz)⟩

/-- Rational weight polynomials at a fixed filling suffice for pure realization on the
entire real Schubert polytope, including its boundary. -/
theorem exists_rdm1_of_rational_weightPolynomials (hNd : N ≤ d)
    (weights : ∀ q : Fin d → ℚ, Antitone q → (∀ i, q i ∈ Set.Icc (0 : ℚ) 1) →
      ∑ i, q i = N → SatisfiesKlyachko hNd (fun i => (q i : ℝ)) →
      ∃ (m : ℕ) (k : Fin d → ℕ) (P : MvPolynomial (Conf d N) ℂ),
        0 < m ∧ P ≠ 0 ∧ P.IsHomogeneous m ∧ HasOrbitalWeight P k ∧
        ∀ i, (k i : ℚ) / m = q i)
    {n : Fin d → ℝ} (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∑ i, n i = N) (ht : SatisfiesKlyachko hNd n) :
    ∃ ψ : Fock d, IsNState N ψ ∧ rdm1 ψ = diagonal fun i => (n i : ℂ) := by
  apply exists_rdm1_of_rat_klyachko hNd _ hn hb hs ht
  intro q hq hbox htrace htests
  obtain ⟨m, k, P, hm, hne, hP, hw, hratio⟩ := weights q hq hbox htrace htests
  obtain ⟨ψ, hψ, hdiag⟩ := exists_rdm1_of_weightPolynomial hNd hne hP hm hw
  refine ⟨ψ, hψ, hdiag.trans (congrArg diagonal (funext fun i => ?_))⟩
  simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℂ)) (hratio i)

end QM.ManyBody.Klyachko
