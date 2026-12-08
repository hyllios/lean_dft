/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import QM.ManyBody.Spin

/-!
# The spin-1/2 Hubbard model on a finite lattice

The Hubbard Hamiltonian on `M` sites is built on the spin-1/2 fermionic Fock space
`Fock (M + M)` (`QM.ManyBody.Spin`), with real hopping matrix `t` (diagonal entries are site
potentials) and site-dependent on-site interaction `U`:
`hubbardHam t U = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}`,
and its particle–hole symmetric form
`hubbardHamPH t U = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)`.

Total spin operators `S⁺`, `S⁻`, `S^z`, `S²` satisfy the `su(2)` spin algebra and commute with
`hubbardHam t U` for every real hopping matrix `t` and every `U`. Particle-number and spin-sector
subspaces (`numSector`, `upDnSector`), subspace ground energies (`IsGroundEnergyOn`), restricted
eigenspaces (`eigenspaceOn`), and Lieb's coefficient matrix (`coeffMat`) are defined here.

## Main definitions

* `QM.ManyBody.hubbardHam`, `QM.ManyBody.hubbardHamPH`: Hubbard Hamiltonians with site-dependent
  `U` in standard and particle–hole symmetric form.
* `QM.ManyBody.numUp`, `QM.ManyBody.numDn`: spin-resolved particle number operators `N↑`, `N↓`.
* `QM.ManyBody.spinPlus`, `QM.ManyBody.spinMinus`, `QM.ManyBody.spinZ`, `QM.ManyBody.spinSq`:
  total spin operators `S⁺`, `S⁻`, `S^z`, `S²`.
* `QM.ManyBody.numSector`, `QM.ManyBody.upDnSector`: total-number and spin-resolved sectors.
* `QM.ManyBody.IsGroundEnergyOn`, `QM.ManyBody.eigenspaceOn`: ground energy and eigenspace on a
  subspace of Fock space.
* `QM.ManyBody.coeffMat`: Lieb's `n`-particle coefficient matrix `W_{αβ} = Ψ(α↑ ∪ β↓)`.

## Main results

* `hubbardHam_isHermitian`, `hubbardHamPH_isHermitian`: Hermiticity for symmetric `t`.
* `hubbardHam_const`, `hubbardHamPH_eq`: agreement with `hubbardOp` for constant `U` and the
  explicit relation between `hubbardHamPH` and `hubbardHam`.
* `numTot_eq_numUp_add_numDn`, `spinZ_isHermitian`, `spinMinus_eq_conjTranspose`,
  `spinPlus_mul_spinMinus_sub`, `spinSq_eq`: the spin algebra `[S⁺, S⁻] = 2S^z` and
  `S² = S⁻S⁺ + (S^z)² + S^z`.
* `hubbardHam_commute_numUp`, `hubbardHam_commute_numDn`, `hubbardHam_commute_spinPlus`,
  `hubbardHam_commute_spinMinus`, `hubbardHam_commute_spinSq`: conservation of `N↑`, `N↓`, `S^±`,
  and `S²` for arbitrary real `t` and `U`.
* `mem_numSector_iff`, `mem_upDnSector_iff`: characterization of sectors by configuration support.
-/

namespace QM.ManyBody

open Matrix Finset

variable {M : ℕ}

/-! ### Definitions -/

/-- The Hubbard Hamiltonian `Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}`; real hoppings
(diagonal entries are site potentials), site-dependent `U`. -/
noncomputable def hubbardHam (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : FockOp (M + M) :=
  spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
    ∑ x, (U x : ℂ) • (num (upM x) * num (dnM x))

/-- The particle–hole symmetric form
`Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)`. -/
noncomputable def hubbardHamPH (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    FockOp (M + M) :=
  spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
    ∑ x, (U x : ℂ) • ((num (upM x) - (2⁻¹ : ℂ) • 1) * (num (dnM x) - (2⁻¹ : ℂ) • 1))

/-- `N↑ = Σ_x n_{x↑}`. -/
noncomputable def numUp : FockOp (M + M) := ∑ x, num (upM x)

/-- `N↓ = Σ_x n_{x↓}`. -/
noncomputable def numDn : FockOp (M + M) := ∑ x, num (dnM x)

/-- `S⁺ = Σ_x c†_{x↑} c_{x↓}`. -/
noncomputable def spinPlus : FockOp (M + M) := ∑ x, cre (upM x) * ann (dnM x)

/-- `S⁻ = Σ_x c†_{x↓} c_{x↑}`. -/
noncomputable def spinMinus : FockOp (M + M) := ∑ x, cre (dnM x) * ann (upM x)

/-- `S^z = ½ (N↑ - N↓)`. -/
noncomputable def spinZ : FockOp (M + M) := (2⁻¹ : ℂ) • (numUp - numDn)

/-- `S² = ½ (S⁺S⁻ + S⁻S⁺) + (S^z)²`, with eigenvalues `S(S + 1)`. -/
noncomputable def spinSq : FockOp (M + M) :=
  (2⁻¹ : ℂ) • (spinPlus * spinMinus + spinMinus * spinPlus) + spinZ * spinZ

/-- The `N`-particle sector `N̂ Ψ = N Ψ` of `K` modes. -/
noncomputable def numSector (K N : ℕ) : Submodule ℂ (Fock K) :=
  Module.End.eigenspace (toFockCLM (numTot : FockOp K)).toLinearMap (N : ℂ)

/-- The sector `N↑ Ψ = a Ψ`, `N↓ Ψ = b Ψ`. -/
noncomputable def upDnSector (M a b : ℕ) : Submodule ℂ (Fock (M + M)) :=
  Module.End.eigenspace (toFockCLM (numUp : FockOp (M + M))).toLinearMap (a : ℂ) ⊓
    Module.End.eigenspace (toFockCLM (numDn : FockOp (M + M))).toLinearMap (b : ℂ)

/-- `E` is the ground energy of `H` on the subspace `S`: `⟨Φ, HΦ⟩ ≥ E ‖Φ‖²` on `S`, attained by an
eigenvector `HΨ = EΨ`, `0 ≠ Ψ ∈ S`. -/
def IsGroundEnergyOn {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) : Prop :=
  (∀ Φ ∈ S, E * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (toFockCLM H Φ)).re) ∧
    ∃ Ψ ∈ S, Ψ ≠ 0 ∧ toFockCLM H Ψ = (E : ℂ) • Ψ

/-- The eigenvectors of `H` in `S` with eigenvalue `E`; the ground space on `S` when `E` is the
ground energy. -/
noncomputable def eigenspaceOn {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) :
    Submodule ℂ (Fock K) :=
  S ⊓ Module.End.eigenspace (toFockCLM H).toLinearMap (E : ℂ)

/-- Lieb's coefficient matrix `W_{αβ} = Ψ(α↑ ∪ β↓)` on pairs of `n`-site configurations. -/
def coeffMat (n : ℕ) (Ψ : Fock (M + M)) : Matrix (Conf M n) (Conf M n) ℂ :=
  fun α β => Ψ (spinConf α.1 β.1)

/-! ### Basic algebraic helpers -/

private lemma hop_conjTranspose {K : ℕ} (i j : Fin K) :
    (cre i * ann j)ᴴ = cre j * ann i := by
  rw [conjTranspose_mul, ann, conjTranspose_conjTranspose]
  rfl

private lemma commute_num {K : ℕ} (i j : Fin K) : Commute (num i) (num j) := by
  refine ext_of_mulVec fun v => ?_
  funext u
  change ((num i * num j) *ᵥ v) u = ((num j * num i) *ᵥ v) u
  simp only [← Matrix.mulVec_mulVec, num_mulVec]
  ring

private lemma ann_mul_self_eq_zero {K : ℕ} (i : Fin K) : ann i * ann i = (0 : FockOp K) := by
  have h := congrArg Matrix.conjTranspose (cre_mul_self i)
  simpa [ann, conjTranspose_mul] using h

private lemma hop_commutator {K : ℕ} (a b c d : Fin K) :
    (cre a * ann b) * (cre c * ann d) - (cre c * ann d) * (cre a * ann b) =
      (if b = c then cre a * ann d else 0) - (if a = d then cre c * ann b else 0) := by
  have h1 : (cre a * ann b) * (cre c * ann d) =
      (if b = c then cre a * ann d else 0) + cre c * cre a * ann b * ann d := by
    calc (cre a * ann b) * (cre c * ann d)
        = (cre a * ann b * cre c) * ann d := by noncomm_ring
      _ = ((if b = c then cre a else 0) + cre c * (cre a * ann b)) * ann d := by
            rw [cre_ann_mul_cre]
      _ = (if b = c then cre a * ann d else 0) + cre c * cre a * ann b * ann d := by
            split_ifs <;> noncomm_ring
  have h2 : (cre c * ann d) * (cre a * ann b) =
      (if d = a then cre c * ann b else 0) + cre a * cre c * ann d * ann b := by
    calc (cre c * ann d) * (cre a * ann b)
        = (cre c * ann d * cre a) * ann b := by noncomm_ring
      _ = ((if d = a then cre c else 0) + cre a * (cre c * ann d)) * ann b := by
            rw [cre_ann_mul_cre]
      _ = (if d = a then cre c * ann b else 0) + cre a * cre c * ann d * ann b := by
            split_ifs <;> noncomm_ring
  have h4 : cre c * cre a * ann b * ann d = cre a * cre c * ann d * ann b := by
    have hc : cre c * cre a = -(cre a * cre c) := cre_mul_cre_eq c a
    have ha : ann b * ann d = -(ann d * ann b) := ann_mul_ann_eq b d
    calc cre c * cre a * ann b * ann d
        = (cre c * cre a) * (ann b * ann d) := by noncomm_ring
      _ = (-(cre a * cre c)) * (-(ann d * ann b)) := by rw [hc, ha]
      _ = cre a * cre c * ann d * ann b := by noncomm_ring
  rw [h1, h2, h4]
  by_cases had : a = d
  · subst had; simp
  · simp [had, Ne.symm had]

private lemma commute_of_sub_eq_zero {R : Type*} [Ring R] {a b : R} (h : a * b - b * a = 0) :
    Commute a b :=
  sub_eq_zero.mp h

private lemma isHermitian_real_map {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) :
    (t.map ((↑) : ℝ → ℂ)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (ht.apply i j)

private lemma spinOneBody_isHermitian_of {hu hd : Matrix (Fin M) (Fin M) ℂ}
    (hhu : hu.IsHermitian) (hhd : hd.IsHermitian) :
    (spinOneBody hu hd).IsHermitian := by
  rw [Matrix.IsHermitian, spinOneBody]
  simp only [conjTranspose_sum, conjTranspose_add, conjTranspose_smul, hop_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : star (hu j i) = hu i j := hhu.apply i j
  have h2 : star (hd j i) = hd i j := hhd.apply i j
  rw [h1, h2]

/-! ### H1: Hermiticity -/

/-- `hubbardHam t U` is Hermitian when `t` is real symmetric. -/
theorem hubbardHam_isHermitian {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ) :
    (hubbardHam t U).IsHermitian := by
  have h1 := spinOneBody_isHermitian_of (isHermitian_real_map ht) (isHermitian_real_map ht)
  refine h1.add ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, (num_isHermitian _).eq, (num_isHermitian _).eq,
    Complex.star_def, Complex.conj_ofReal, (commute_num (upM x) (dnM x)).eq]

/-- `hubbardHamPH t U` is Hermitian when `t` is real symmetric. -/
theorem hubbardHamPH_isHermitian {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (U : Fin M → ℝ) : (hubbardHamPH t U).IsHermitian := by
  have h1 := spinOneBody_isHermitian_of (isHermitian_real_map ht) (isHermitian_real_map ht)
  refine h1.add ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hhalf : ((2⁻¹ : ℂ) • (1 : FockOp (M + M))).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
    simp
  have ha : (num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))).IsHermitian :=
    (num_isHermitian _).sub hhalf
  have hb : (num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))).IsHermitian :=
    (num_isHermitian _).sub hhalf
  have hcomm : Commute (num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M)))
      (num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) := by
    refine ((commute_num (upM x) (dnM x)).sub_right ((Commute.one_right _).smul_right _)).sub_left
      ?_
    exact ((Commute.one_left _).smul_left _).sub_right
      (((Commute.one_left _).smul_left _).smul_right _)
  rw [conjTranspose_smul, conjTranspose_mul, ha.eq, hb.eq, Complex.star_def, Complex.conj_ofReal,
    hcomm.eq]

/-! ### H2: Comparison of interaction forms -/

/-- For constant `U`, `hubbardHam` reduces to `spinOneBody + hubbardOp U`. -/
theorem hubbardHam_const (t : Matrix (Fin M) (Fin M) ℝ) (U : ℝ) :
    hubbardHam t (fun _ => U) =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) + hubbardOp (U : ℂ) := by
  rw [hubbardHam, hubbardOp, Finset.smul_sum]

/-- `Σ U_x (n↑ - ½)(n↓ - ½) = Σ U_x n↑ n↓ - Σ (U_x/2)(n↑ + n↓) + (Σ U_x)/4`. -/
theorem hubbardHamPH_eq (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    hubbardHamPH t U =
      hubbardHam (t - diagonal fun x => U x / 2) U + (((∑ x, U x) / 4 : ℝ) : ℂ) • 1 := by
  have hdiag : spinOneBody ((diagonal fun x => U x / 2).map ((↑) : ℝ → ℂ))
      ((diagonal fun x => U x / 2).map ((↑) : ℝ → ℂ)) =
      ∑ x, ((U x / 2 : ℝ) : ℂ) • (num (upM x) + num (dnM x)) := by
    rw [spinOneBody]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.map_apply, diagonal_apply_eq, num, smul_add]
    · intro y _ hy
      simp [Matrix.map_apply, diagonal_apply_ne _ (Ne.symm hy)]
    · intro hx; exact absurd (mem_univ x) hx
  have hsub : spinOneBody ((t - diagonal fun x => U x / 2).map ((↑) : ℝ → ℂ))
      ((t - diagonal fun x => U x / 2).map ((↑) : ℝ → ℂ)) =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) -
      ∑ x, ((U x / 2 : ℝ) : ℂ) • (num (upM x) + num (dnM x)) := by
    rw [← hdiag]
    simp only [spinOneBody, Matrix.map_apply]
    have hpt : ∀ i j : Fin M,
        (((t - diagonal fun x => U x / 2) i j : ℝ) : ℂ) • (cre (upM i) * ann (upM j)) +
          (((t - diagonal fun x => U x / 2) i j : ℝ) : ℂ) • (cre (dnM i) * ann (dnM j)) =
        ((t i j : ℂ) • (cre (upM i) * ann (upM j)) + (t i j : ℂ) • (cre (dnM i) * ann (dnM j))) -
        ((((diagonal fun x => U x / 2) i j : ℝ) : ℂ) • (cre (upM i) * ann (upM j)) +
          (((diagonal fun x => U x / 2) i j : ℝ) : ℂ) • (cre (dnM i) * ann (dnM j))) := by
      intro i j
      simp only [Matrix.sub_apply, Complex.ofReal_sub, sub_smul]
      abel
    simp_rw [hpt, Finset.sum_sub_distrib]
  have hterm : ∀ x : Fin M,
      (U x : ℂ) • ((num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) *
        (num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M)))) =
      (U x : ℂ) • (num (upM x) * num (dnM x)) -
        ((U x / 2 : ℝ) : ℂ) • (num (upM x) + num (dnM x)) +
        ((U x / 4 : ℝ) : ℂ) • (1 : FockOp (M + M)) := by
    intro x
    have hexp : (num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) *
        (num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) =
        num (upM x) * num (dnM x) - (2⁻¹ : ℂ) • (num (upM x) + num (dnM x)) +
          ((4⁻¹ : ℂ)) • (1 : FockOp (M + M)) := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
        one_mul, mul_one, one_mul, smul_add]
      have h4 : (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ := by norm_num
      rw [h4]
      abel
    rw [hexp, smul_add, smul_sub, smul_smul, smul_smul]
    have h2 : (U x : ℂ) * 2⁻¹ = ((U x / 2 : ℝ) : ℂ) := by push_cast; ring
    have h4 : (U x : ℂ) * 4⁻¹ = ((U x / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h2, h4]
  rw [hubbardHamPH, hubbardHam, hsub]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hsum4 : ∑ x : Fin M, ((U x / 4 : ℝ) : ℂ) = (((∑ x, U x) / 4 : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_div]
  rw [hsum4]
  abel

/-! ### H3: Spin algebra -/

/-- `N̂ = N↑ + N↓`. -/
theorem numTot_eq_numUp_add_numDn : (numTot : FockOp (M + M)) = numUp + numDn := by
  rw [numTot, numUp, numDn, Fin.sum_univ_add]
  rfl

/-- `N↑` is Hermitian. -/
lemma numUp_isHermitian : (numUp : FockOp (M + M)).IsHermitian := by
  rw [Matrix.IsHermitian, numUp, conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => num_isHermitian (upM x)

/-- `N↓` is Hermitian. -/
lemma numDn_isHermitian : (numDn : FockOp (M + M)).IsHermitian := by
  rw [Matrix.IsHermitian, numDn, conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => num_isHermitian (dnM x)

/-- `S^z` is Hermitian. -/
theorem spinZ_isHermitian : (spinZ : FockOp (M + M)).IsHermitian := by
  rw [Matrix.IsHermitian, spinZ, conjTranspose_smul, conjTranspose_sub, numUp_isHermitian.eq,
    numDn_isHermitian.eq]
  simp

/-- `S⁻ = (S⁺)†`. -/
theorem spinMinus_eq_conjTranspose : (spinMinus : FockOp (M + M)) = spinPlusᴴ := by
  rw [spinMinus, spinPlus, conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => (hop_conjTranspose (upM x) (dnM x)).symm

/-- `S²` is Hermitian. -/
lemma spinSq_isHermitian : (spinSq : FockOp (M + M)).IsHermitian := by
  rw [Matrix.IsHermitian, spinSq, conjTranspose_add, conjTranspose_smul, conjTranspose_add,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, ← spinMinus_eq_conjTranspose,
    spinMinus_eq_conjTranspose, conjTranspose_conjTranspose, ← spinMinus_eq_conjTranspose,
    spinZ_isHermitian.eq]
  simp

private lemma sum_mul_sum_sub {R ι κ : Type*} [Ring R] (s : Finset ι) (t : Finset κ)
    (f : ι → R) (g : κ → R) :
    (∑ x ∈ s, f x) * (∑ y ∈ t, g y) - (∑ y ∈ t, g y) * (∑ x ∈ s, f x) =
      ∑ x ∈ s, ∑ y ∈ t, (f x * g y - g y * f x) := by
  have h1 : (∑ x ∈ s, f x) * (∑ y ∈ t, g y) = ∑ x ∈ s, ∑ y ∈ t, f x * g y := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum t (g) (f x)
  have h2 : (∑ y ∈ t, g y) * (∑ x ∈ s, f x) = ∑ x ∈ s, ∑ y ∈ t, g y * f x := by
    rw [Finset.sum_mul]
    rw [show (∑ y ∈ t, g y * ∑ x ∈ s, f x) = ∑ y ∈ t, ∑ x ∈ s, g y * f x from
      Finset.sum_congr rfl fun y _ => Finset.mul_sum s f (g y)]
    exact Finset.sum_comm
  rw [h1, h2]
  simp_rw [← Finset.sum_sub_distrib]

/-- `[S⁺, S⁻] = 2 S^z`. -/
theorem spinPlus_mul_spinMinus_sub :
    spinPlus * spinMinus - spinMinus * spinPlus = (2 : ℂ) • (spinZ : FockOp (M + M)) := by
  rw [spinPlus, spinMinus, sum_mul_sum_sub]
  have h2 : ∀ x y : Fin M,
      (cre (upM x) * ann (dnM x)) * (cre (dnM y) * ann (upM y)) -
        (cre (dnM y) * ann (upM y)) * (cre (upM x) * ann (dnM x)) =
      if x = y then num (upM x) - num (dnM x) else 0 := by
    intro x y
    rw [hop_commutator]
    simp only [dnM_injective.eq_iff, upM_injective.eq_iff]
    by_cases hxy : x = y
    · subst hxy; simp [num]
    · simp [hxy]
  simp_rw [h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib]
  rw [← numUp, ← numDn, spinZ, smul_smul]
  norm_num

/-- `S² = S⁻S⁺ + (S^z)² + S^z`. -/
theorem spinSq_eq :
    (spinSq : FockOp (M + M)) = spinMinus * spinPlus + spinZ * spinZ + spinZ := by
  have h : spinPlus * spinMinus = spinMinus * spinPlus + (2 : ℂ) • (spinZ : FockOp (M + M)) :=
    eq_add_of_sub_eq' spinPlus_mul_spinMinus_sub
  rw [spinSq, h]
  have h2 : (2⁻¹ : ℂ) • (spinMinus * spinPlus + (2 : ℂ) • (spinZ : FockOp (M + M)) +
      spinMinus * spinPlus) = spinMinus * spinPlus + spinZ := by
    have : spinMinus * spinPlus + (2 : ℂ) • (spinZ : FockOp (M + M)) + spinMinus * spinPlus =
        (2 : ℂ) • (spinMinus * spinPlus + spinZ) := by
      have h2m : (2 : ℂ) • (spinMinus * spinPlus : FockOp (M + M)) =
          spinMinus * spinPlus + spinMinus * spinPlus := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [smul_add, h2m]
      abel
    rw [this, smul_smul]
    norm_num
  rw [h2]
  abel

/-! ### Ladder commutators and H4: Conservation laws -/

/-- `[N↑, S⁺] = S⁺`, written `N↑ S⁺ = S⁺ (N↑ + 1)`. -/
lemma numUp_mul_spinPlus : (numUp : FockOp (M + M)) * spinPlus = spinPlus * (numUp + 1) := by
  have hsub : (numUp : FockOp (M + M)) * spinPlus - spinPlus * numUp = spinPlus := by
    rw [numUp, spinPlus, sum_mul_sum_sub]
    have hterm : ∀ x y : Fin M,
        num (upM x) * (cre (upM y) * ann (dnM y)) - (cre (upM y) * ann (dnM y)) * num (upM x) =
        if x = y then cre (upM x) * ann (dnM x) else 0 := by
      intro x y
      rw [num, hop_commutator]
      simp only [upM_injective.eq_iff, upM_ne_dnM, ite_false, sub_zero]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_add, mul_one]
  exact eq_add_of_sub_eq' hsub

/-- `[N↓, S⁺] = -S⁺`, written `N↓ S⁺ + S⁺ = S⁺ N↓`. -/
lemma numDn_mul_spinPlus_add :
    (numDn : FockOp (M + M)) * spinPlus + spinPlus = spinPlus * numDn := by
  have hsub : (numDn : FockOp (M + M)) * spinPlus - spinPlus * numDn = -spinPlus := by
    rw [numDn, spinPlus, sum_mul_sum_sub]
    have hterm : ∀ x y : Fin M,
        num (dnM x) * (cre (upM y) * ann (dnM y)) - (cre (upM y) * ann (dnM y)) * num (dnM x) =
        if x = y then -(cre (upM x) * ann (dnM x)) else 0 := by
      intro x y
      rw [num, hop_commutator]
      simp only [(upM_ne_dnM _ _).symm, dnM_injective.eq_iff, ite_false, zero_sub]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
  have := eq_add_of_sub_eq' hsub
  rw [this]; abel

/-- `[N↑, S⁻] = -S⁻`, written `N↑ S⁻ + S⁻ = S⁻ N↑`. -/
lemma numUp_mul_spinMinus_add :
    (numUp : FockOp (M + M)) * spinMinus + spinMinus = spinMinus * numUp := by
  have h := congrArg Matrix.conjTranspose (numUp_mul_spinPlus (M := M))
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, numUp_isHermitian.eq,
    ← spinMinus_eq_conjTranspose, add_mul, one_mul] at h
  exact h.symm

/-- `[N↓, S⁻] = S⁻`, written `N↓ S⁻ = S⁻ (N↓ + 1)`. -/
lemma numDn_mul_spinMinus : (numDn : FockOp (M + M)) * spinMinus = spinMinus * (numDn + 1) := by
  have h := congrArg Matrix.conjTranspose (numDn_mul_spinPlus_add (M := M))
  simp only [conjTranspose_add, conjTranspose_mul, numDn_isHermitian.eq,
    ← spinMinus_eq_conjTranspose] at h
  rw [mul_add, mul_one]
  exact h.symm

/-- `N↑` commutes with `S²`. -/
lemma commute_numUp_spinSq : Commute (numUp : FockOp (M + M)) spinSq := by
  have hc1 : Commute (numUp : FockOp (M + M)) (spinPlus * spinMinus) := by
    change numUp * (spinPlus * spinMinus) = (spinPlus * spinMinus) * numUp
    have h1 := numUp_mul_spinPlus (M := M)
    have h2 := numUp_mul_spinMinus_add (M := M)
    calc numUp * (spinPlus * spinMinus)
        = (numUp * spinPlus) * spinMinus := by noncomm_ring
      _ = (spinPlus * (numUp + 1)) * spinMinus := by rw [h1]
      _ = spinPlus * (numUp * spinMinus + spinMinus) := by noncomm_ring
      _ = spinPlus * (spinMinus * numUp) := by rw [h2]
      _ = (spinPlus * spinMinus) * numUp := by noncomm_ring
  have hc2 : Commute (numUp : FockOp (M + M)) (spinMinus * spinPlus) := by
    change numUp * (spinMinus * spinPlus) = (spinMinus * spinPlus) * numUp
    have h1 := numUp_mul_spinPlus (M := M)
    have h2 : (numUp : FockOp (M + M)) * spinMinus = spinMinus * numUp - spinMinus :=
      eq_sub_of_add_eq numUp_mul_spinMinus_add
    calc numUp * (spinMinus * spinPlus)
        = (numUp * spinMinus) * spinPlus := by noncomm_ring
      _ = (spinMinus * numUp - spinMinus) * spinPlus := by rw [h2]
      _ = spinMinus * (numUp * spinPlus) - spinMinus * spinPlus := by noncomm_ring
      _ = spinMinus * (spinPlus * (numUp + 1)) - spinMinus * spinPlus := by rw [h1]
      _ = (spinMinus * spinPlus) * numUp := by noncomm_ring
  have hcZ : Commute (numUp : FockOp (M + M)) spinZ := by
    have hnd : Commute (numUp : FockOp (M + M)) numDn :=
      Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => commute_num _ _
    exact ((Commute.refl numUp).sub_right hnd).smul_right _
  exact ((hc1.add_right hc2).smul_right _).add_right (hcZ.mul_right hcZ)

/-- `N↓` commutes with `S²`. -/
lemma commute_numDn_spinSq : Commute (numDn : FockOp (M + M)) spinSq := by
  have hc1 : Commute (numDn : FockOp (M + M)) (spinPlus * spinMinus) := by
    change numDn * (spinPlus * spinMinus) = (spinPlus * spinMinus) * numDn
    have h1 : (numDn : FockOp (M + M)) * spinPlus = spinPlus * numDn - spinPlus :=
      eq_sub_of_add_eq numDn_mul_spinPlus_add
    have h2 := numDn_mul_spinMinus (M := M)
    calc numDn * (spinPlus * spinMinus)
        = (numDn * spinPlus) * spinMinus := by noncomm_ring
      _ = (spinPlus * numDn - spinPlus) * spinMinus := by rw [h1]
      _ = spinPlus * (numDn * spinMinus) - spinPlus * spinMinus := by noncomm_ring
      _ = spinPlus * (spinMinus * (numDn + 1)) - spinPlus * spinMinus := by rw [h2]
      _ = (spinPlus * spinMinus) * numDn := by noncomm_ring
  have hc2 : Commute (numDn : FockOp (M + M)) (spinMinus * spinPlus) := by
    change numDn * (spinMinus * spinPlus) = (spinMinus * spinPlus) * numDn
    have h1 := numDn_mul_spinPlus_add (M := M)
    have h2 := numDn_mul_spinMinus (M := M)
    calc numDn * (spinMinus * spinPlus)
        = (numDn * spinMinus) * spinPlus := by noncomm_ring
      _ = (spinMinus * (numDn + 1)) * spinPlus := by rw [h2]
      _ = spinMinus * (numDn * spinPlus + spinPlus) := by noncomm_ring
      _ = spinMinus * (spinPlus * numDn) := by rw [h1]
      _ = (spinMinus * spinPlus) * numDn := by noncomm_ring
  have hcZ : Commute (numDn : FockOp (M + M)) spinZ := by
    have hnu : Commute (numDn : FockOp (M + M)) numUp :=
      Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => commute_num _ _
    exact (hnu.sub_right (Commute.refl numDn)).smul_right _
  exact ((hc1.add_right hc2).smul_right _).add_right (hcZ.mul_right hcZ)

private lemma commute_hop_upM_numUp (i j : Fin M) :
    Commute (cre (upM i) * ann (upM j)) (numUp : FockOp (M + M)) := by
  refine commute_of_sub_eq_zero ?_
  rw [numUp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ z : Fin M,
      (cre (upM i) * ann (upM j)) * num (upM z) - num (upM z) * (cre (upM i) * ann (upM j)) =
      (if j = z then cre (upM i) * ann (upM z) else 0) -
        (if i = z then cre (upM z) * ann (upM j) else 0) := by
    intro z
    rw [num, hop_commutator]
    simp only [upM_injective.eq_iff]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

private lemma commute_hop_dnM_numUp (i j : Fin M) :
    Commute (cre (dnM i) * ann (dnM j)) (numUp : FockOp (M + M)) := by
  refine Commute.sum_right _ _ _ fun z _ => commute_of_sub_eq_zero ?_
  rw [num, hop_commutator]
  simp [(upM_ne_dnM _ _).symm]

private lemma commute_hop_dnM_numDn (i j : Fin M) :
    Commute (cre (dnM i) * ann (dnM j)) (numDn : FockOp (M + M)) := by
  refine commute_of_sub_eq_zero ?_
  rw [numDn, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ z : Fin M,
      (cre (dnM i) * ann (dnM j)) * num (dnM z) - num (dnM z) * (cre (dnM i) * ann (dnM j)) =
      (if j = z then cre (dnM i) * ann (dnM z) else 0) -
        (if i = z then cre (dnM z) * ann (dnM j) else 0) := by
    intro z
    rw [num, hop_commutator]
    simp only [dnM_injective.eq_iff]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

private lemma commute_hop_upM_numDn (i j : Fin M) :
    Commute (cre (upM i) * ann (upM j)) (numDn : FockOp (M + M)) := by
  refine Commute.sum_right _ _ _ fun z _ => commute_of_sub_eq_zero ?_
  rw [num, hop_commutator]
  simp [upM_ne_dnM]

/-- `hubbardHam t U` commutes with `N↑`. -/
theorem hubbardHam_commute_numUp (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) numUp := by
  rw [hubbardHam]
  refine Commute.add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    exact ((commute_hop_upM_numUp i j).smul_left _).add_left
      ((commute_hop_dnM_numUp i j).smul_left _)
  · refine Commute.sum_left _ _ _ fun x _ => Commute.smul_left ?_ _
    refine Commute.sum_right _ _ _ fun y _ => ?_
    exact (commute_num (upM x) (upM y)).mul_left (commute_num (dnM x) (upM y))

/-- `hubbardHam t U` commutes with `N↓`. -/
theorem hubbardHam_commute_numDn (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) numDn := by
  rw [hubbardHam]
  refine Commute.add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    exact ((commute_hop_upM_numDn i j).smul_left _).add_left
      ((commute_hop_dnM_numDn i j).smul_left _)
  · refine Commute.sum_left _ _ _ fun x _ => Commute.smul_left ?_ _
    refine Commute.sum_right _ _ _ fun y _ => ?_
    exact (commute_num (upM x) (dnM y)).mul_left (commute_num (dnM x) (dnM y))

private lemma commute_hopPair_spinPlus (i j : Fin M) :
    Commute (cre (upM i) * ann (upM j) + cre (dnM i) * ann (dnM j))
      (spinPlus : FockOp (M + M)) := by
  refine commute_of_sub_eq_zero ?_
  rw [spinPlus, add_mul, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [show (∑ z : Fin M, cre (upM i) * ann (upM j) * (cre (upM z) * ann (dnM z)) +
        ∑ z : Fin M, cre (dnM i) * ann (dnM j) * (cre (upM z) * ann (dnM z))) -
        (∑ z : Fin M, cre (upM z) * ann (dnM z) * (cre (upM i) * ann (upM j)) +
        ∑ z : Fin M, cre (upM z) * ann (dnM z) * (cre (dnM i) * ann (dnM j))) =
      ∑ z : Fin M,
        (((cre (upM i) * ann (upM j)) * (cre (upM z) * ann (dnM z)) -
          (cre (upM z) * ann (dnM z)) * (cre (upM i) * ann (upM j))) +
        ((cre (dnM i) * ann (dnM j)) * (cre (upM z) * ann (dnM z)) -
          (cre (upM z) * ann (dnM z)) * (cre (dnM i) * ann (dnM j)))) by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel]
  have hterm : ∀ z : Fin M,
      ((cre (upM i) * ann (upM j)) * (cre (upM z) * ann (dnM z)) -
        (cre (upM z) * ann (dnM z)) * (cre (upM i) * ann (upM j))) +
      ((cre (dnM i) * ann (dnM j)) * (cre (upM z) * ann (dnM z)) -
        (cre (upM z) * ann (dnM z)) * (cre (dnM i) * ann (dnM j))) =
      (if j = z then cre (upM i) * ann (dnM z) else 0) -
        (if i = z then cre (upM z) * ann (dnM j) else 0) := by
    intro z
    rw [hop_commutator, hop_commutator]
    simp only [upM_injective.eq_iff, dnM_injective.eq_iff, upM_ne_dnM, (upM_ne_dnM _ _).symm,
      ite_false, sub_zero, zero_sub]
    abel
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]

private lemma commute_numPair_spinPlus_term (x y : Fin M) :
    Commute (num (upM x) * num (dnM x)) (cre (upM y) * ann (dnM y)) := by
  by_cases hxy : x = y
  · subst hxy
    have hl : (num (upM x) * num (dnM x)) * (cre (upM x) * ann (dnM x)) = 0 := by
      have hc : num (dnM x) * cre (upM x) = cre (upM x) * num (dnM x) := by
        rw [num, cre_ann_mul_cre]
        simp [(upM_ne_dnM _ _).symm]
      have ha : num (dnM x) * ann (dnM x) = 0 := by
        rw [num, mul_assoc, ann_mul_self_eq_zero, mul_zero]
      calc (num (upM x) * num (dnM x)) * (cre (upM x) * ann (dnM x))
          = num (upM x) * (num (dnM x) * cre (upM x)) * ann (dnM x) := by noncomm_ring
        _ = num (upM x) * (cre (upM x) * num (dnM x)) * ann (dnM x) := by rw [hc]
        _ = num (upM x) * cre (upM x) * (num (dnM x) * ann (dnM x)) := by noncomm_ring
        _ = 0 := by rw [ha, mul_zero]
    have hr : (cre (upM x) * ann (dnM x)) * (num (upM x) * num (dnM x)) = 0 := by
      have hc : ann (dnM x) * num (upM x) = num (upM x) * ann (dnM x) := by
        have h := congrArg Matrix.conjTranspose
          (show num (upM x) * cre (dnM x) = cre (dnM x) * num (upM x) by
            rw [num, cre_ann_mul_cre]; simp [upM_ne_dnM])
        simpa [conjTranspose_mul, (num_isHermitian _).eq, ann] using h
      have hcr : cre (upM x) * num (upM x) = 0 := by
        rw [num, ← mul_assoc, cre_mul_self, zero_mul]
      calc (cre (upM x) * ann (dnM x)) * (num (upM x) * num (dnM x))
          = cre (upM x) * (ann (dnM x) * num (upM x)) * num (dnM x) := by noncomm_ring
        _ = cre (upM x) * (num (upM x) * ann (dnM x)) * num (dnM x) := by rw [hc]
        _ = (cre (upM x) * num (upM x)) * ann (dnM x) * num (dnM x) := by noncomm_ring
        _ = 0 := by rw [hcr, zero_mul, zero_mul]
    exact hl.trans hr.symm
  · have h1 : Commute (num (upM x)) (cre (upM y) * ann (dnM y)) := by
      refine commute_of_sub_eq_zero ?_
      rw [num, hop_commutator]
      simp [upM_injective.eq_iff, hxy, upM_ne_dnM]
    have h2 : Commute (num (dnM x)) (cre (upM y) * ann (dnM y)) := by
      refine commute_of_sub_eq_zero ?_
      rw [num, hop_commutator]
      simp [dnM_injective.eq_iff, hxy, (upM_ne_dnM _ _).symm]
    exact h1.mul_left h2

/-- `hubbardHam t U` commutes with `S⁺` (for every real `t`, not necessarily symmetric). -/
theorem hubbardHam_commute_spinPlus (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinPlus := by
  rw [hubbardHam]
  refine Commute.add_left ?_ ?_
  · refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    rw [Matrix.map_apply, ← smul_add]
    exact (commute_hopPair_spinPlus i j).smul_left _
  · refine Commute.sum_left _ _ _ fun x _ => Commute.smul_left ?_ _
    exact Commute.sum_right _ _ _ fun y _ => commute_numPair_spinPlus_term x y

/-- `hubbardHam t U` commutes with `S⁻` (for every real `t`, not necessarily symmetric). -/
theorem hubbardHam_commute_spinMinus (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinMinus := by
  have h := congrArg Matrix.conjTranspose (hubbardHam_commute_spinPlus tᵀ U)
  have hH : (hubbardHam tᵀ U)ᴴ = hubbardHam t U := by
    rw [hubbardHam, hubbardHam, conjTranspose_add]
    congr 1
    · rw [spinOneBody, spinOneBody]
      simp only [conjTranspose_sum, conjTranspose_add, conjTranspose_smul, hop_conjTranspose]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.map_apply]
    · rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [conjTranspose_smul, conjTranspose_mul, (num_isHermitian _).eq, (num_isHermitian _).eq,
        Complex.star_def, Complex.conj_ofReal, (commute_num (upM x) (dnM x)).eq]
  rw [conjTranspose_mul, conjTranspose_mul, hH, ← spinMinus_eq_conjTranspose] at h
  exact h.symm

/-- `hubbardHam t U` commutes with `S²` (for every real `t`, not necessarily symmetric). -/
theorem hubbardHam_commute_spinSq (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinSq := by
  have hZ : Commute (hubbardHam t U) spinZ :=
    ((hubbardHam_commute_numUp t U).sub_right (hubbardHam_commute_numDn t U)).smul_right _
  have hpm := (hubbardHam_commute_spinPlus t U).mul_right (hubbardHam_commute_spinMinus t U)
  have hmp := (hubbardHam_commute_spinMinus t U).mul_right (hubbardHam_commute_spinPlus t U)
  exact ((hpm.add_right hmp).smul_right _).add_right (hZ.mul_right hZ)

/-! ### H5: Sectors as configuration supports -/

/-- `N↑` multiplies a function of spin configurations by `|upPart w|`. -/
lemma numUp_mulVec (v : Finset (Fin (M + M)) → ℂ) (w : Finset (Fin (M + M))) :
    (numUp *ᵥ v) w = ((upPart w).card : ℂ) * v w := by
  rw [numUp, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [num_mulVec, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_boole, upPart]

/-- `N↓` multiplies a function of spin configurations by `|dnPart w|`. -/
lemma numDn_mulVec (v : Finset (Fin (M + M)) → ℂ) (w : Finset (Fin (M + M))) :
    (numDn *ᵥ v) w = ((dnPart w).card : ℂ) * v w := by
  rw [numDn, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [num_mulVec, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_boole, dnPart]

/-- Cardinality of a spin configuration is the sum of its up and down cardinalities. -/
lemma card_spinConf (u v : Finset (Fin M)) : (spinConf u v).card = u.card + v.card := by
  have hd : Disjoint (u.map upEmb) (v.map dnEmb) := by
    rw [disjoint_left]
    rintro _ ha hb
    obtain ⟨i, -, rfl⟩ := mem_map.mp ha
    obtain ⟨j, -, he⟩ := mem_map.mp hb
    exact upM_ne_dnM i j he.symm
  rw [spinConf, card_union_of_disjoint hd, card_map, card_map]

/-- Membership in `numSector K N` is equivalent to support on `N`-particle configurations. -/
theorem mem_numSector_iff {K N : ℕ} {Ψ : Fock K} :
    Ψ ∈ numSector K N ↔ ∀ s, Ψ s ≠ 0 → s.card = N := by
  rw [numSector, Module.End.mem_eigenspace_iff]
  constructor
  · intro h s hs
    have h' := congrArg (fun v : Fock K => v s) h
    change (numTot *ᵥ Ψ.ofLp) s = (N : ℂ) * Ψ s at h'
    rw [numTot_mulVec] at h'
    exact_mod_cast mul_right_cancel₀ hs h'
  · intro h
    apply PiLp.ext
    intro s
    change (numTot *ᵥ Ψ.ofLp) s = (N : ℂ) * Ψ s
    rw [numTot_mulVec]
    by_cases hs : Ψ s = 0
    · simp [hs]
    · rw [h s hs]

/-- Membership in `upDnSector M a b` is equivalent to support on configurations with `a` up and `b`
down electrons. -/
theorem mem_upDnSector_iff {a b : ℕ} {Ψ : Fock (M + M)} :
    Ψ ∈ upDnSector M a b ↔ ∀ w, Ψ w ≠ 0 → (upPart w).card = a ∧ (dnPart w).card = b := by
  rw [upDnSector, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨ha, hb⟩ w hw
    have ha' := congrArg (fun v : Fock (M + M) => v w) ha
    have hb' := congrArg (fun v : Fock (M + M) => v w) hb
    change (numUp *ᵥ Ψ.ofLp) w = (a : ℂ) * Ψ w at ha'
    change (numDn *ᵥ Ψ.ofLp) w = (b : ℂ) * Ψ w at hb'
    rw [numUp_mulVec] at ha'
    rw [numDn_mulVec] at hb'
    exact ⟨by exact_mod_cast mul_right_cancel₀ hw ha', by exact_mod_cast mul_right_cancel₀ hw hb'⟩
  · intro h
    constructor <;> apply PiLp.ext <;> intro w
    · change (numUp *ᵥ Ψ.ofLp) w = (a : ℂ) * Ψ w
      rw [numUp_mulVec]
      by_cases hw : Ψ w = 0
      · simp [hw]
      · rw [(h w hw).1]
    · change (numDn *ᵥ Ψ.ofLp) w = (b : ℂ) * Ψ w
      rw [numDn_mulVec]
      by_cases hw : Ψ w = 0
      · simp [hw]
      · rw [(h w hw).2]

end QM.ManyBody
