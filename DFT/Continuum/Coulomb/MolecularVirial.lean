/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Virial
import DFT.Continuum.Coulomb.MolecularForce

/-!
# The molecular virial theorem

## Main results

* `molecular_virial` equates the virial to the moment of the electrostatic forces.
* `fermionic_ground_virial` expresses this moment through the energy derivative.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory
open Filter Topology

namespace DFT.Continuum.Coulomb

section Mixed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →ₗ.[ℂ] H}

private lemma polar (D : A.domain →ₗ[ℂ] H)
    (hs : ∀ x y : A.domain, inner ℂ (D x) (y : H) = inner ℂ (x : H) (D y))
    (x y : A.domain) (t : ℝ) :
    let q (z : A.domain) := (inner ℂ (z : H) (D z)).re
    q (y + (t : ℂ) • x) - q (y + ((-t : ℝ) : ℂ) • x) =
      4 * t * (inner ℂ (x : H) (D y)).re := by
  have he : (inner ℂ (y : H) (D x)).re = (inner ℂ (x : H) (D y)).re := by
    rw [← hs]
    exact inner_re_symm (𝕜 := ℂ) (D y) (x : H)
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_re,
    Complex.re_ofReal_mul, he]
  ring

-- Test the difference of the two states against ±t times the fixed state.
-- The kinetic energy of either test vector tends to t² times that of x.
private lemma mixed_limit (x : A.domain) (y : ℕ → A.domain)
    (hy : Tendsto (fun n => (y n : H)) atTop (𝓝 (x : H)))
    (ha : Tendsto (fun n => A (y n)) atTop (𝓝 (A x)))
    (D : ℕ → A.domain →ₗ[ℂ] H) (s : ℕ → ℝ)
    (hs : ∀ n (v w : A.domain), inner ℂ (D n v) (w : H) = inner ℂ (v : H) (D n w))
    {C : ℝ} (hb : ∀ n (z : A.domain), |(inner ℂ (z : H) (D n z)).re / s n| ≤
      C * (inner ℂ (z : H) (A z)).re)
    {L M : ℝ}
    (hl : Tendsto (fun n => (inner ℂ (x : H) (D n (y n))).re / s n) atTop (𝓝 L))
    (hm : Tendsto (fun n => (inner ℂ (x : H) (D n x)).re / s n) atTop (𝓝 M)) : L = M := by
  let z (t : ℝ) (n : ℕ) := y n - x + (t : ℂ) • x
  let K (w : A.domain) := (inner ℂ (w : H) (A w)).re
  have lim (t : ℝ) : Tendsto (fun n => K (z t n)) atTop (𝓝 (t ^ 2 * K x)) := by
    have hu := (hy.sub_const (x : H)).add_const ((t : ℂ) • (x : H))
    have hv := (ha.sub_const (A x)).add_const ((t : ℂ) • A x)
    have h := (Complex.continuous_re.tendsto _).comp (hu.inner (𝕜 := ℂ) hv)
    simp only [Function.comp_def, sub_self, zero_add, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_ofReal_mul] at h
    simpa only [K, z, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, LinearPMap.map_add,
      LinearPMap.map_sub, LinearPMap.map_smul, sq, mul_assoc] using h
  have bound (t : ℝ) (ht : 0 < t) :
      4 * |L - M| ≤ 2 * C * t * K x := by
    have h := le_of_tendsto_of_tendsto' (((hl.sub hm).const_mul (4 * t)).abs)
      (((lim t).const_mul C).add ((lim (-t)).const_mul C)) (fun n => by
        have eq := polar (A := A) (D n) (hs n) x (y n - x) t
        dsimp only at eq
        rw [map_sub, inner_sub_right, Complex.sub_re] at eq
        rw [← sub_div, ← mul_div_assoc, ← eq, sub_div]
        exact (abs_sub _ _).trans (add_le_add (hb n (z t n)) (hb n (z (-t) n))))
    rw [abs_mul, abs_of_pos (show 0 < 4 * t by positivity)] at h
    apply le_of_mul_le_mul_left _ ht
    linarith only [h]
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds
    (((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul
      (2 * C)).mul_const (K x)) (eventually_mem_nhdsWithin.mono fun t ht => bound t ht)
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (L - M)]))

end Mixed

variable {N K : ℕ} (R W : Fin K → R3) (Z : Fin K → ℝ)

private lemma kinetic_eq (x : (molecule N R Z).kineticSA.domain) :
    formKinetic (kineticSA_memH1 R Z x) =
      (inner ℂ x.val ((molecule N R Z).kineticSA x)).re := by
  let A := molecule N R Z
  have hh : ∀ ht : x.val ∈ A.kineticOperator.closure.domain,
      formKinetic (kineticSA_memH1 R Z x) =
        (inner ℂ x.val (A.kineticOperator.closure ⟨_, ht⟩)).re :=
    formKinetic_eq_expectation A (molecule_m ..) (kineticSA_memH1 R Z x)
  rw [A.kineticOperator_closure_eq] at hh
  exact hh x.property

private lemma potential_eq (x : (molecule N R Z).kineticSA.domain) :
    (inner ℂ x.val (potentialOnKinetic R W Z x)).re =
      ∫ y, (molecule N W Z).potential y * ‖x.val y‖ ^ 2 := by
  have h := mem_molecularPotential_domain W Z (kineticSA_memH1 R Z x)
  rw [potentialOnKinetic_apply R W Z x h, molecularPotential_expectation W Z h]

private lemma potential_diff (x : (molecule N R Z).kineticSA.domain) :
    (inner ℂ x.val ((potentialOnKinetic (N := N) R W Z -
      potentialOnKinetic (N := N) R R Z) x)).re =
        attraction (oneDensity x.val) Z W - attraction (oneDensity x.val) Z R := by
  rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, potential_eq, potential_eq,
    potential_split W Z (kineticSA_memH1 R Z x), potential_split R Z (kineticSA_memH1 R Z x),
    add_sub_add_right_eq_sub]

private lemma centre_bound {r : ℝ} (hr : 1 < r) :
    ‖r⁻¹ • R - R‖ ≤ (r - 1) * ‖R‖ := by
  rw [show r⁻¹ • R - R = (r⁻¹ - 1) • R by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  have h := inv_le_one_of_one_le₀ hr.le
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hr' : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ hr'
  rw [mul_neg, mul_sub, mul_inv_cancel₀ hr'.ne']
  nlinarith [sq_nonneg (r - 1)]

private lemma quotient_bound (x : (molecule N R Z).kineticSA.domain)
    {r : ℝ} (hr : 1 < r) :
    |(inner ℂ x.val ((potentialOnKinetic (N := N) R (r⁻¹ • R) Z -
      potentialOnKinetic (N := N) R R Z) x)).re / (r - 1)| ≤
        ((∑ k, |Z k|) * ‖R‖ * (16 * N)) *
          (inner ℂ x.val ((molecule N R Z).kineticSA x)).re := by
  have hx := kineticSA_memH1 R Z x
  have hp : 0 ≤ formKinetic hx := by unfold formKinetic; positivity
  rw [potential_diff, abs_div, abs_of_pos (sub_pos.mpr hr), div_le_iff₀ (sub_pos.mpr hr),
    ← kinetic_eq]
  refine (attraction_bound R _ Z (coulombMoment_oneDensity hx) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (centre_bound R hr) (by positivity)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma radial_derivative {f : (Fin K → R3) → ℝ} {D : (Fin K → R3) →L[ℝ] ℝ}
    (hd : HasFDerivAt f D R) :
    HasDerivAt (fun r : ℝ => f (r⁻¹ • R)) (-D R) 1 := by
  have hh : HasDerivAt (fun r : ℝ => r⁻¹ • R) (-R) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).smul_const R
  have ha : HasFDerivAt f D ((1 : ℝ)⁻¹ • R) := by simpa
  simpa only [Function.comp_def, map_neg] using ha.comp_hasDerivAt 1 hh

private lemma nuclear_moment (hR : Function.Injective R) :
    (∑ k, ∑ j, if k < j then Z k * Z j / ‖R k - R j‖ else 0) =
      ∑ k, inner ℝ
        (∑ j, if k ≠ j then (Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j) else 0) (R k) := by
  let f (W : Fin K → R3) := ∑ k, ∑ j, if k < j then Z k * Z j / ‖W k - W j‖ else 0
  obtain ⟨D, hd, he⟩ := repulsion_derivative R Z hR
  have h := radial_derivative R (f := f) hd
  rw [he R, neg_neg] at h
  have hh : HasDerivAt (fun r : ℝ => f (r⁻¹ • R)) (f R) 1 := by
    have g : HasDerivAt (fun r : ℝ => r * f R) (f R) 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (f R)
    apply g.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    unfold f
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), Finset.mul_sum, mul_ite, mul_zero,
      div_eq_mul_inv, mul_inv_rev, inv_inv]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by split <;> ring
  exact hh.unique h

private lemma electronic_virial (u : (molecule N R Z).hamiltonianOperator.closure.domain)
    {E : ℝ} (he : (molecule N R Z).hamiltonianOperator.closure u = (E : ℂ) • u.val) :
    ∃ ht : u.val ∈ (molecule N R Z).kineticSA.domain,
      2 * (inner ℂ u.val ((molecule N R Z).kineticSA ⟨_, ht⟩)).re +
        (∫ x, (molecule N R Z).potential x * ‖u.val x‖ ^ 2) =
      ∑ k, inner ℝ
        (Z k • (∫ r, (oneDensity u.val r / ‖r - R k‖ ^ 3) • (r - R k))) (R k) := by
  obtain ⟨ht, s, v, hs, hl, hv, hk, hp⟩ := molecular_dilation_limit R Z u he
  let x : (molecule N R Z).kineticSA.domain := ⟨u.val, ht⟩
  let P (n : ℕ) := potentialOnKinetic (N := N) R ((s n)⁻¹ • R) Z -
    potentialOnKinetic (N := N) R R Z
  have sym (n) (a b : (molecule N R Z).kineticSA.domain) :
      inner ℂ (P n a) b.val = inner ℂ a.val (P n b) := by
    unfold P
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right,
      potentialOnKinetic_symm, potentialOnKinetic_symm]
  obtain ⟨D, hd, hD⟩ := attraction_derivative R Z
    (coulombMoment_oneDensity (kineticSA_memH1 R Z x))
  have hs' : Tendsto s atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => (hs n).ne'⟩
  have h := (radial_derivative R hd).tendsto_slope.comp hs'
  rw [hD R, neg_neg] at h
  have htend : Tendsto (fun n => (inner ℂ x.val (P n x)).re / (s n - 1)) atTop
      (𝓝 (∑ k, inner ℝ
        (Z k • (∫ r, (oneDensity x.val r / ‖r - R k‖ ^ 3) • (r - R k))) (R k))) := by
    simpa only [P, potential_diff, Function.comp_def, slope_def_field, inv_one, one_smul] using h
  have heq := mixed_limit x v hv hk P (fun n => s n - 1) sym
    (fun n z => quotient_bound R Z z (hs n)) hp htend
  rw [potential_eq R R Z x] at heq
  exact ⟨ht, heq⟩

/-- All Coulomb interactions, including the constant nuclear repulsion. -/
noncomputable def totalPotential (x : Space (N * 3)) : ℝ :=
  (molecule N R Z).potential x + ∑ k, ∑ j, if k < j then Z k * Z j / ‖R k - R j‖ else 0

/-- The molecular virial identity for a normalized eigenstate. The right side
is the moment of the forces from the electron density and the other nuclei. -/
theorem molecular_virial (hR : Function.Injective R)
    (u : (molecule N R Z).hamiltonianOperator.closure.domain) (hu : ‖u.val‖ = 1)
    {E : ℝ} (he : (molecule N R Z).hamiltonianOperator.closure u = (E : ℂ) • u.val) :
    ∃ ht : u.val ∈ (molecule N R Z).kineticSA.domain,
      2 * (inner ℂ u.val ((molecule N R Z).kineticSA ⟨_, ht⟩)).re +
        (∫ x, totalPotential R Z x * ‖u.val x‖ ^ 2) =
      ∑ k, inner ℝ
        (Z k • (∫ r, (oneDensity u.val r / ‖r - R k‖ ^ 3) • (r - R k)) +
          ∑ j, if k ≠ j then (Z k * Z j / ‖R k - R j‖ ^ 3) • (R k - R j) else 0)
        (R k) := by
  obtain ⟨ht, h⟩ := electronic_virial R Z u he
  refine ⟨ht, ?_⟩
  have hi := molecularPotential_integrable R Z (kineticSA_memH1 R Z ⟨u.val, ht⟩)
  have hn := (memHS_iff.mp (Lp.memLp u.val)).2
  simp only [totalPotential, add_mul, inner_add_left, Finset.sum_add_distrib]
  rw [integral_add hi (hn.const_mul _), integral_const_mul, ← norm_sq_eq_integral,
    hu, one_pow, mul_one, ← add_assoc, h, nuclear_moment R Z hR]

/-- The clamped-nuclei energy in the spinless fermionic sector. -/
noncomputable def molecularEnergy (Z : Fin K → ℝ) (N : ℕ) (R : Fin K → R3) : ℝ :=
  fermionicEnergy R Z N + ∑ k, ∑ j, if k < j then Z k * Z j / ‖R k - R j‖ else 0

variable (n : ℕ) (u : (fermionicHamiltonian R Z (n + 1)).domain)
  (hZ : (n : ℝ) < ∑ k, Z k) (hu : ‖u.val‖ = 1)
  (he : fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) • u.val)
  (hs : ∀ v : (fermionicHamiltonian R Z (n + 1)).domain,
    fermionicHamiltonian R Z (n + 1) v = (fermionicEnergy R Z (n + 1) : ℂ) • v.val →
      ∃ c : ℂ, v.val = c • u.val)
  (hR : Function.Injective R)

include hZ hu he hs hR

/-- At a simple bound fermionic ground energy, the molecular virial is
the negative energy derivative in the direction of uniform expansion. -/
theorem fermionic_ground_virial :
    ∃ ht : u.val.val ∈ (molecule (n + 1) R Z).kineticSA.domain,
      2 * (inner ℂ u.val.val ((molecule (n + 1) R Z).kineticSA ⟨_, ht⟩)).re +
        (∫ x, totalPotential R Z x * ‖u.val.val x‖ ^ 2) =
          -(fderiv ℝ (molecularEnergy Z (n + 1)) R) R := by
  let ψ : (molecule (n + 1) R Z).hamiltonianOperator.closure.domain := ⟨u.val.val, u.property⟩
  have he' : (molecule (n + 1) R Z).hamiltonianOperator.closure ψ =
      (fermionicEnergy R Z (n + 1) : ℂ) • ψ.val := congrArg Subtype.val he
  obtain ⟨ht, hv⟩ := molecular_virial R Z hR ψ hu he'
  obtain ⟨D, hd, hD⟩ := molecular_force R Z n u hZ hu he hs hR
  change HasFDerivAt (molecularEnergy Z (n + 1)) D R at hd
  refine ⟨ht, ?_⟩
  rw [hd.fderiv, hD, neg_neg]
  exact hv

/-- At a local minimum of the molecular energy the full Coulomb potential
energy, including nuclear repulsion, is minus twice the kinetic energy. -/
theorem equilibrium_virial (hmin : IsLocalMin (molecularEnergy Z (n + 1)) R) :
    ∃ ht : u.val.val ∈ (molecule (n + 1) R Z).kineticSA.domain,
      2 * (inner ℂ u.val.val ((molecule (n + 1) R Z).kineticSA ⟨_, ht⟩)).re =
        -(∫ x, totalPotential R Z x * ‖u.val.val x‖ ^ 2) := by
  obtain ⟨ht, hv⟩ := fermionic_ground_virial R Z n u hZ hu he hs hR
  rw [hmin.fderiv_eq_zero, zero_apply, neg_zero] at hv
  exact ⟨ht, eq_neg_of_add_eq_zero_left hv⟩

end DFT.Continuum.Coulomb
