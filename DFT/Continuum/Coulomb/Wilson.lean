/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphericalAverage
import QM.Schrodinger.Molecular
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# Wilson's argument: the potential from a Coulombic density

For Coulomb systems the density determines the Hamiltonian constructively (E. B. Wilson, reported
by Handy). The number of electrons is `∫ ρ`, the nuclei sit at the points where `ρ` is not
differentiable, and each charge is read off from the slope of the cusp of the spherical average,
`Z = -ρ̄'(0⁺) / (2 ρ(R))`.

This file proves the argument for every density with these features (F4 Tier 1, blueprint chapter
`chap:wilson`). That ground-state densities of molecules have them is not proved here.

## Main results

* `IsCoulombicDensity`: the hypotheses on `ρ` (blueprint `def:coulombic-density`).
* `singularSet`, `cuspCharge`, `wilsonPotential`: quantities defined from `ρ` alone
  (blueprint `def:wilson-potential`).
* `IsCoulombicDensity.singularSet_eq`, `IsCoulombicDensity.cuspCharge_eq`,
  `IsCoulombicDensity.wilsonPotential_eq`, `IsCoulombicDensity.unique`,
  `IsCoulombicDensity.molecularPotential_eq`, `IsCoulombicDensity.nuclearRepulsion_eq`:
  **Wilson's argument** (blueprint `thm:wilson`).
* `isCoulombicDensity_hydrogen`, `wilsonPotential_hydrogen`: the hypotheses are not vacuous
  (blueprint `thm:wilson-hydrogen`).
-/

open QM.Schrodinger QM.Schrodinger.Kato

namespace DFT.Continuum.Coulomb

open MeasureTheory Set Filter Topology ForMathlib

/-- Three-dimensional space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- **Coulombic density** (blueprint `def:coulombic-density`). `ρ` is a Coulombic density for
`N` electrons and nuclei at the distinct points `R k` with charges `Z k > 0` if `ρ ≥ 0`,
`∫ ρ = N`, `ρ` is differentiable away from the nuclei, `ρ(R k) > 0`, and the spherical average
of `ρ` about `R k` has right derivative `-2 Z_k ρ(R_k)` at `0` (the density cusp). -/
structure IsCoulombicDensity (ρ : R3 → ℝ) (N : ℕ) {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ) :
    Prop where
  injective : Function.Injective R
  charge_pos : ∀ k, 0 < Z k
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  integral_eq : ∫ x, ρ x = N
  differentiableAt : ∀ x, x ∉ range R → DifferentiableAt ℝ ρ x
  pos : ∀ k, 0 < ρ (R k)
  cusp : ∀ k, HasDerivWithinAt (sphericalAvg ρ (R k)) (-2 * Z k * ρ (R k)) (Ici 0) 0

/-- The set of points where `ρ` is not differentiable. -/
def singularSet (ρ : R3 → ℝ) : Set R3 := {x | ¬ DifferentiableAt ℝ ρ x}

/-- The charge read off from the cusp at `y`: `-ρ̄_y'(0⁺) / (2 ρ(y))`. When the right derivative
does not exist, `derivWithin` is `0`, and so is the charge. -/
noncomputable def cuspCharge (ρ : R3 → ℝ) (y : R3) : ℝ :=
  -derivWithin (sphericalAvg ρ y) (Ici 0) 0 / (2 * ρ y)

/-- **Wilson potential**: `v[ρ](x) = -Σ_{y ∈ S(ρ)} Z_ρ(y) / |x - y|`, a sum over the singular set
(a `finsum`, so `0` when that set is infinite). -/
noncomputable def wilsonPotential (ρ : R3 → ℝ) (x : R3) : ℝ :=
  -∑ᶠ y ∈ singularSet ρ, cuspCharge ρ y / ‖x - y‖

namespace IsCoulombicDensity

variable {ρ : R3 → ℝ} {N K : ℕ} {R : Fin K → R3} {Z : Fin K → ℝ}

lemma uniqueDiffWithinAt_Ici : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
  uniqueDiffOn_Ici 0 0 (by simp)

/-- `ρ` is continuous on a punctured neighbourhood of each nucleus. -/
lemma eventually_continuousAt (hρ : IsCoulombicDensity ρ N R Z) (k : Fin K) :
    ∀ᶠ x in 𝓝[≠] R k, ContinuousAt ρ x := by
  have hfin : (range R \ {R k}).Finite := (finite_range R).sdiff
  have hnot : R k ∉ range R \ {R k} := fun h => h.2 rfl
  have hev : ∀ᶠ x in 𝓝 (R k), x ∉ range R \ {R k} :=
    hfin.isClosed.isOpen_compl.mem_nhds hnot
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx hne
  exact (hρ.differentiableAt x fun hr => hx ⟨hr, hne⟩).continuousAt

/-- **Wilson (1)**: `N = ∫ ρ`. -/
lemma natCast_eq_integral (hρ : IsCoulombicDensity ρ N R Z) : (N : ℝ) = ∫ x, ρ x :=
  hρ.integral_eq.symm

/-- **Wilson (2)**: the singular set of `ρ` is the set of nuclei. -/
theorem singularSet_eq (hρ : IsCoulombicDensity ρ N R Z) : singularSet ρ = range R := by
  ext x
  constructor
  · intro hx
    by_contra h
    exact hx (hρ.differentiableAt x h)
  · rintro ⟨k, rfl⟩ hdiff
    have h0 := hasDerivWithinAt_sphericalAvg_zero hdiff (hρ.eventually_continuousAt k)
    have := uniqueDiffWithinAt_Ici.eq_deriv _ h0 (hρ.cusp k)
    have : 0 < 2 * Z k * ρ (R k) := by
      have := hρ.charge_pos k; have := hρ.pos k; positivity
    linarith

/-- **Wilson (3)**: the cusp charge at a nucleus is its charge. -/
theorem cuspCharge_eq (hρ : IsCoulombicDensity ρ N R Z) (k : Fin K) :
    cuspCharge ρ (R k) = Z k := by
  rw [cuspCharge, (hρ.cusp k).derivWithin uniqueDiffWithinAt_Ici]
  have := (hρ.pos k).ne'
  field_simp

/-- **Wilson (4)**: the Wilson potential is the nuclear potential `-Σ_k Z_k / |x - R_k|`. -/
theorem wilsonPotential_eq (hρ : IsCoulombicDensity ρ N R Z) (x : R3) :
    wilsonPotential ρ x = -∑ k, Z k / ‖x - R k‖ := by
  rw [wilsonPotential, hρ.singularSet_eq, finsum_mem_range hρ.injective,
    finsum_eq_sum_of_fintype]
  simp only [hρ.cuspCharge_eq]

/-- **Wilson, uniqueness**: if `ρ` is a Coulombic density for `(N, R, Z)` and for `(N', R', Z')`,
then `N = N'` and the nuclei and charges agree up to relabelling. -/
theorem unique (hρ : IsCoulombicDensity ρ N R Z) {N' K' : ℕ} {R' : Fin K' → R3}
    {Z' : Fin K' → ℝ} (hρ' : IsCoulombicDensity ρ N' R' Z') :
    N = N' ∧ ∃ σ : Fin K ≃ Fin K', ∀ k, R' (σ k) = R k ∧ Z' (σ k) = Z k := by
  refine ⟨by exact_mod_cast hρ.natCast_eq_integral.trans hρ'.natCast_eq_integral.symm, ?_⟩
  have hrange : range R = range R' := hρ.singularSet_eq.symm.trans hρ'.singularSet_eq
  let σ : Fin K ≃ Fin K' :=
    (Equiv.ofInjective R hρ.injective).trans
      ((Equiv.subtypeEquivRight fun x => by rw [hrange]).trans
        (Equiv.ofInjective R' hρ'.injective).symm)
  have hσ : ∀ k, R' (σ k) = R k := fun k => by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hρ'.injective]
    simp
  refine ⟨σ, fun k => ⟨hσ k, ?_⟩⟩
  rw [← hρ'.cuspCharge_eq, hσ k, hρ.cuspCharge_eq]

open QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger QM.Schrodinger.Kato in
/-- **Wilson, the Hamiltonian**: the potential of the `N`-electron molecular Hamiltonian
(`c_{ik} = -Z_k`, `c_{ij} = 1`) is `Σ_i v[ρ](x_i) + Σ_{i<j} |x_i - x_j|⁻¹`, so it is determined
by `ρ`. -/
theorem molecularPotential_eq (hρ : IsCoulombicDensity ρ N R Z) (x : Space (N * 3)) :
    molecularPotential R (fun _ k => -Z k) (fun _ _ => 1) x =
      (∑ i, wilsonPotential ρ (QM.Schrodinger.pos i x)) +
        ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          1 / ‖QM.Schrodinger.pos p.1.1 x -
            QM.Schrodinger.pos p.1.2 x‖ := by
  simp only [molecularPotential, hρ.wilsonPotential_eq, neg_div, Finset.sum_neg_distrib]

/-- **Wilson, the nuclear repulsion**: `Σ_{k<l} Z_k Z_l / |R_k - R_l|` is determined by `ρ`. If
`ρ` is Coulombic for `(N, R, Z)` and `(N', R', Z')`, the two repulsions agree. -/
theorem nuclearRepulsion_eq (hρ : IsCoulombicDensity ρ N R Z) {N' K' : ℕ} {R' : Fin K' → R3}
    {Z' : Fin K' → ℝ} (hρ' : IsCoulombicDensity ρ N' R' Z') :
    (∑ k, ∑ l, if k < l then Z k * Z l / ‖R k - R l‖ else 0) =
      ∑ k, ∑ l, if k < l then Z' k * Z' l / ‖R' k - R' l‖ else 0 := by
  -- `k < l` is not preserved by the relabelling, so use the symmetric double sum.
  have hsym : ∀ {K} (R : Fin K → R3) (Z : Fin K → ℝ),
      (∑ k, ∑ l, if k < l then Z k * Z l / ‖R k - R l‖ else 0) =
        (∑ k, ∑ l, if k ≠ l then Z k * Z l / ‖R k - R l‖ else 0) / 2 := by
    intro K R Z
    have hsplit : ∀ k l : Fin K, (if k ≠ l then Z k * Z l / ‖R k - R l‖ else 0) =
        (if k < l then Z k * Z l / ‖R k - R l‖ else 0) +
          (if l < k then Z l * Z k / ‖R l - R k‖ else 0) := by
      intro k l
      rcases lt_trichotomy k l with h | rfl | h
      · rw [ite_eq_left h.ne, ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
      · simp
      · rw [ite_eq_left h.ne', ite_eq_right (lt_asymm h), ite_eq_left h, zero_add, mul_comm (Z l),
          norm_sub_rev]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k l => if l < k then Z l * Z k / ‖R l - R k‖ else 0)]
    ring
  obtain ⟨-, σ, hσ⟩ := hρ.unique hρ'
  rw [hsym, hsym]
  congr 1
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [(hσ k).1, (hσ k).2, (hσ l).1, (hσ l).2, σ.injective.ne_iff]

end IsCoulombicDensity

open QM.Schrodinger.Kato in
/-- **The hypotheses are not vacuous** (blueprint `thm:wilson-hydrogen`): the hydrogen-like density
`(Z³/π) e^{-2Z|x - R|}` is a Coulombic density for one electron and one nucleus of charge `Z`. -/
theorem isCoulombicDensity_hydrogen {Z : ℝ} (hZ : 0 < Z) (R : R3) :
    IsCoulombicDensity (hydrogenDensity Z R) 1 (fun _ : Fin 1 => R) (fun _ => Z) where
  injective := Function.injective_of_subsingleton _
  charge_pos _ := hZ
  nonneg x := (hydrogenDensity_pos hZ R x).le
  integrable := integrable_hydrogenDensity hZ R
  integral_eq := by rw [integral_hydrogenDensity hZ R]; simp
  differentiableAt x hx := differentiableAt_hydrogenDensity Z R fun h => hx ⟨0, h.symm⟩
  pos _ := hydrogenDensity_pos hZ R R
  cusp _ := hasDerivWithinAt_sphericalAvg_hydrogenDensity Z R

open QM.Schrodinger.Kato in
/-- Wilson's construction recovers the hydrogen-like potential `-Z / |x - R|`. -/
theorem wilsonPotential_hydrogen {Z : ℝ} (hZ : 0 < Z) (R x : R3) :
    wilsonPotential (hydrogenDensity Z R) x = -Z / ‖x - R‖ := by
  rw [(isCoulombicDensity_hydrogen hZ R).wilsonPotential_eq]
  simp [neg_div]

end DFT.Continuum.Coulomb
