/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.Hubbard
import QM.ManyBody.ParticleHole

/-!
# Partial particle–hole transformation for the Hubbard model

For a sublattice `A : Finset (Fin M)`, the partial particle–hole transformation `phDn A` acts as
the identity on spin-up modes and maps spin-down particles to holes with the staggered sublattice
sign `ε_A(x) = 1` on `A`, `-1` off `A`:
`c_{x↑} ↦ c_{x↑}`, `c_{x↓} ↦ ε_A(x) c†_{x↓}`.

On a bipartite graph where `t` only connects `A` with `Aᶜ`, `phDn A` leaves the spin-independent
hopping invariant and flips the sign of `U` in the particle–hole symmetric Hubbard Hamiltonian
`hubbardHamPH t U`, mapping the repulsive half-filled sector `(a, M - a)` to the attractive
balanced sector `(a, a)` (E. H. Lieb, PRL 62, 1201 (1989)).

## Main definitions

* `QM.ManyBody.sublatticeSign A x`: `1` if `x ∈ A`, `-1` otherwise.
* `QM.ManyBody.phDn A`: unitary partial particle–hole operator on `Fock (M + M)`.

## Main results

* `phDn_mul_conjTranspose`, `phDn_mulVec_single`: unitarity and action on basis vectors.
* `phDn_ann_upM`, `phDn_ann_dnM`, `phDn_numUp`, `phDn_numDn`, `phDn_spinPlus`: transformation of
  fermionic, number, and spin-raising operators.
* `phDn_spinOneBody`, `phDn_hubbardHamPH`: invariance of bipartite hopping and reversal of `U` in
  `hubbardHamPH`.
* `phDn_mem_upDnSector_iff`: sector bijection `(a, b) ↦ (a, M - b)`.
-/

namespace QM.ManyBody

open Matrix Finset

variable {M : ℕ}

/-! ### Definitions -/

/-- The sublattice sign `ε_A(x)`: `1` on `A`, `-1` off `A`. -/
def sublatticeSign (A : Finset (Fin M)) (x : Fin M) : ℂ := if x ∈ A then 1 else -1

/-- The partial particle–hole transformation of the spin-down electrons with sublattice sign:
`|u↑ ∪ v↓⟩ ↦ (Π_{x ∉ v} (-1)^x ε_A(x)) |u↑ ∪ vᶜ↓⟩`. -/
def phDn (A : Finset (Fin M)) : FockOp (M + M) := fun w' w =>
  if upPart w' = upPart w ∧ dnPart w' = (dnPart w)ᶜ then
    ∏ x ∈ dnPart w', (-1) ^ (x : ℕ) * sublatticeSign A x
  else 0

/-! ### Sign and factor helpers -/

private lemma sublatticeSign_sq (A : Finset (Fin M)) (x : Fin M) :
    sublatticeSign A x * sublatticeSign A x = 1 := by
  unfold sublatticeSign
  split_ifs <;> norm_num

private lemma star_sublatticeSign (A : Finset (Fin M)) (x : Fin M) :
    star (sublatticeSign A x) = sublatticeSign A x := by
  unfold sublatticeSign
  split_ifs <;> simp

/-- The phase `Π_{x ∈ v} (-1)^x ε_A(x)` of `phDn A` on the down configuration `v`. -/
def dnPhase (A : Finset (Fin M)) (v : Finset (Fin M)) : ℂ :=
  ∏ x ∈ v, (-1) ^ (x : ℕ) * sublatticeSign A x

private lemma dnPhase_mul_self (A : Finset (Fin M)) (v : Finset (Fin M)) :
    dnPhase A v * dnPhase A v = 1 := by
  unfold dnPhase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ => ?_
  calc ((-1 : ℂ) ^ (x : ℕ) * sublatticeSign A x) * ((-1) ^ (x : ℕ) * sublatticeSign A x)
      = ((-1 : ℂ) ^ (x : ℕ) * (-1) ^ (x : ℕ)) * (sublatticeSign A x * sublatticeSign A x) := by ring
    _ = 1 := by rw [sign_mul_self, sublatticeSign_sq, mul_one]

private lemma star_dnPhase (A : Finset (Fin M)) (v : Finset (Fin M)) :
    star (dnPhase A v) = dnPhase A v := by
  unfold dnPhase
  rw [star_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [star_sublatticeSign]

private lemma dnPhase_ne_zero (A : Finset (Fin M)) (v : Finset (Fin M)) :
    dnPhase A v ≠ 0 := by
  intro h
  have := dnPhase_mul_self A v
  rw [h, zero_mul] at this
  exact zero_ne_one this

private def diagSign (A : Finset (Fin M)) : FockOp M :=
  fun v' v => if v' = v then dnPhase A v' else 0

private lemma diagSign_mulVec (A : Finset (Fin M)) (g : Finset (Fin M) → ℂ) (v : Finset (Fin M)) :
    (diagSign A *ᵥ g) v = dnPhase A v * g v := by
  simp only [mulVec, dotProduct, diagSign]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

private lemma diagSign_mul_self (A : Finset (Fin M)) : diagSign A * diagSign A = 1 := by
  refine ext_of_mulVec fun g => ?_
  funext v
  rw [← Matrix.mulVec_mulVec, diagSign_mulVec, diagSign_mulVec, Matrix.one_mulVec, ← mul_assoc,
    dnPhase_mul_self, one_mul]

private lemma diagSign_cre_diagSign (A : Finset (Fin M)) (x : Fin M) :
    diagSign A * cre x * diagSign A = (((-1) ^ (x : ℕ) : ℂ) * sublatticeSign A x) • cre x := by
  refine ext_of_mulVec fun g => ?_
  funext v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, diagSign_mulVec, cre_mulVec,
    diagSign_mulVec, Matrix.smul_mulVec, Pi.smul_apply, cre_mulVec, smul_eq_mul]
  by_cases hx : x ∈ v
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hv : dnPhase A v = ((-1) ^ (x : ℕ) * sublatticeSign A x) * dnPhase A (v.erase x) := by
      unfold dnPhase
      rw [← Finset.mul_prod_erase v _ hx]
    rw [hv]
    linear_combination
      (((-1 : ℂ) ^ (x : ℕ) * sublatticeSign A x) * jwSign x (v.erase x) * g (v.erase x)) *
        dnPhase_mul_self A (v.erase x)
  · simp [hx]

/-- The action of `phDn A` on a function of spin configurations. -/
lemma phDn_mulVec (A : Finset (Fin M)) (F : Finset (Fin (M + M)) → ℂ)
    (u v : Finset (Fin M)) :
    (phDn A *ᵥ F) (spinConf u v) = dnPhase A v * F (spinConf u vᶜ) := by
  simp only [mulVec, dotProduct, phDn, upPart_spinConf, dnPart_spinConf]
  rw [Finset.sum_eq_single (spinConf u vᶜ)]
  · simp [dnPhase]
  · intro w _ hw
    have hnot : ¬ (u = upPart w ∧ v = (dnPart w)ᶜ) := by
      rintro ⟨hu, hv⟩
      apply hw
      rw [← spinConf_parts w, ← hu, hv, compl_compl]
    simp [hnot]
  · simp

private lemma phDn_conjTranspose_mulVec (A : Finset (Fin M)) (F : Finset (Fin (M + M)) → ℂ)
    (u v : Finset (Fin M)) :
    ((phDn A)ᴴ *ᵥ F) (spinConf u v) = dnPhase A vᶜ * F (spinConf u vᶜ) := by
  simp only [mulVec, dotProduct, conjTranspose_apply, phDn, upPart_spinConf, dnPart_spinConf]
  rw [Finset.sum_eq_single (spinConf u vᶜ)]
  · simp only [upPart_spinConf, dnPart_spinConf, and_self, ite_true]
    rw [← dnPhase, star_dnPhase]
  · intro w _ hw
    have hnot : ¬ (upPart w = u ∧ dnPart w = vᶜ) := by
      rintro ⟨hu, hv⟩
      apply hw
      rw [← spinConf_parts w, hu, hv]
    simp [hnot]
  · simp

private lemma phDn_mulVec_tens (A : Finset (Fin M)) (f g : Finset (Fin M) → ℂ) :
    phDn A *ᵥ tens f g = tens f ((diagSign A * ph) *ᵥ g) := by
  refine funext_spin fun u v => ?_
  rw [phDn_mulVec, tens_spinConf, tens_spinConf, ← Matrix.mulVec_mulVec, diagSign_mulVec,
    ph_mulVec]
  ring

private lemma phDn_conjTranspose_mulVec_tens (A : Finset (Fin M)) (f g : Finset (Fin M) → ℂ) :
    (phDn A)ᴴ *ᵥ tens f g = tens f ((ph * diagSign A) *ᵥ g) := by
  refine funext_spin fun u v => ?_
  rw [phDn_conjTranspose_mulVec, tens_spinConf, tens_spinConf, ← Matrix.mulVec_mulVec, ph_mulVec,
    diagSign_mulVec]
  ring

private lemma ext_of_mulVec_tens {X Y : FockOp (M + M)}
    (h : ∀ f g : Finset (Fin M) → ℂ, X *ᵥ tens f g = Y *ᵥ tens f g) : X = Y := by
  refine ext_of_mulVec fun v => ?_
  have hsingle : ∀ w : Finset (Fin (M + M)), X *ᵥ Pi.single w 1 = Y *ᵥ Pi.single w 1 := by
    intro w
    rw [← spinConf_parts w, ← tens_single]
    exact h _ _
  have hv : v = ∑ w : Finset (Fin (M + M)), v w • Pi.single w 1 := by
    funext w'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hsingle w]

/-! ### P1: Unitarity and basis action -/

/-- `phDn A` is unitary: `Φ Φ† = 1`. -/
theorem phDn_mul_conjTranspose (A : Finset (Fin M)) : phDn A * (phDn A)ᴴ = 1 := by
  refine ext_of_mulVec fun F => funext_spin fun u v => ?_
  rw [← Matrix.mulVec_mulVec, phDn_mulVec, phDn_conjTranspose_mulVec, compl_compl,
    Matrix.one_mulVec, ← mul_assoc, dnPhase_mul_self, one_mul]

/-- `Φ† Φ = 1`. -/
lemma phDn_conjTranspose_mul (A : Finset (Fin M)) : (phDn A)ᴴ * phDn A = 1 := by
  refine ext_of_mulVec fun F => funext_spin fun u v => ?_
  rw [← Matrix.mulVec_mulVec, phDn_conjTranspose_mulVec, phDn_mulVec, compl_compl,
    Matrix.one_mulVec, ← mul_assoc, dnPhase_mul_self, one_mul]

/-- Action of `phDn A` on a spin-configuration basis vector. -/
theorem phDn_mulVec_single (A : Finset (Fin M)) (u v : Finset (Fin M)) :
    phDn A *ᵥ Pi.single (spinConf u v) 1 =
      (∏ x ∈ vᶜ, (-1) ^ (x : ℕ) * sublatticeSign A x) • Pi.single (spinConf u vᶜ) 1 := by
  refine funext_spin fun u' v' => ?_
  rw [phDn_mulVec, Pi.smul_apply, smul_eq_mul]
  by_cases h : u' = u ∧ v' = vᶜ
  · obtain ⟨rfl, rfl⟩ := h
    simp [dnPhase]
  · have h1 : spinConf u' v'ᶜ ≠ spinConf u v := by
      intro he
      obtain ⟨hu, hv⟩ := spinConf_inj.mp he
      exact h ⟨hu, by rw [← hv, compl_compl]⟩
    have h2 : spinConf u' v' ≠ spinConf u vᶜ := fun he => h (spinConf_inj.mp he)
    simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-! ### P2: Operator transformations -/

private lemma phDn_conj_mul (A : Finset (Fin M)) (X Y : FockOp (M + M)) :
    phDn A * (X * Y) * (phDn A)ᴴ = (phDn A * X * (phDn A)ᴴ) * (phDn A * Y * (phDn A)ᴴ) := by
  calc phDn A * (X * Y) * (phDn A)ᴴ
      = phDn A * X * 1 * Y * (phDn A)ᴴ := by noncomm_ring
    _ = phDn A * X * ((phDn A)ᴴ * phDn A) * Y * (phDn A)ᴴ := by rw [phDn_conjTranspose_mul]
    _ = (phDn A * X * (phDn A)ᴴ) * (phDn A * Y * (phDn A)ᴴ) := by noncomm_ring

/-- `phDn A` leaves spin-up annihilation operators invariant. -/
theorem phDn_ann_upM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * ann (upM x) * (phDn A)ᴴ = ann (upM x) := by
  refine ext_of_mulVec_tens fun f g => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, phDn_conjTranspose_mulVec_tens,
    ann_upM_mulVec_tens, phDn_mulVec_tens, Matrix.mulVec_mulVec]
  have hid : (diagSign A * ph) * (ph * diagSign A) = 1 := by
    calc (diagSign A * ph) * (ph * diagSign A)
        = diagSign A * (ph * ph) * diagSign A := by noncomm_ring
      _ = diagSign A * diagSign A := by rw [ph_mul_ph, mul_one]
      _ = 1 := diagSign_mul_self A
  rw [hid, Matrix.one_mulVec, ann_upM_mulVec_tens]

/-- `phDn A` leaves spin-up creation operators invariant. -/
lemma phDn_cre_upM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * cre (upM x) * (phDn A)ᴴ = cre (upM x) := by
  have h := congrArg Matrix.conjTranspose (phDn_ann_upM A x)
  simpa [ann, conjTranspose_mul, mul_assoc] using h

/-- `phDn A` maps `c_{x↓}` to `ε_A(x) c†_{x↓}`. -/
theorem phDn_ann_dnM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * ann (dnM x) * (phDn A)ᴴ = sublatticeSign A x • cre (dnM x) := by
  refine ext_of_mulVec_tens fun f g => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, phDn_conjTranspose_mulVec_tens,
    ann_dnM_mulVec_tens, phDn_mulVec_tens, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hconj : diagSign A * ph * ann x * (ph * diagSign A) = sublatticeSign A x • cre x := by
    calc diagSign A * ph * ann x * (ph * diagSign A)
        = diagSign A * (ph * ann x * ph) * diagSign A := by noncomm_ring
      _ = diagSign A * (((-1) ^ (x : ℕ) : ℂ) • cre x) * diagSign A := by rw [ph_ann_ph]
      _ = ((-1) ^ (x : ℕ) : ℂ) • (diagSign A * cre x * diagSign A) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = ((-1) ^ (x : ℕ) : ℂ) • ((((-1) ^ (x : ℕ) : ℂ) * sublatticeSign A x) • cre x) := by
            rw [diagSign_cre_diagSign]
      _ = sublatticeSign A x • cre x := by
            rw [smul_smul, ← mul_assoc, sign_mul_self, one_mul]
  rw [hconj, Matrix.smul_mulVec, tens_smul_right, Matrix.smul_mulVec, cre_dnM_mulVec_tens]

/-- `phDn A` maps `c†_{x↓}` to `ε_A(x) c_{x↓}`. -/
lemma phDn_cre_dnM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * cre (dnM x) * (phDn A)ᴴ = sublatticeSign A x • ann (dnM x) := by
  have h := congrArg Matrix.conjTranspose (phDn_ann_dnM A x)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    star_sublatticeSign, ann, conjTranspose_conjTranspose, ← mul_assoc] at h
  exact h

/-- `phDn A` leaves `n_{x↑}` invariant. -/
lemma phDn_num_upM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * num (upM x) * (phDn A)ᴴ = num (upM x) := by
  rw [num, phDn_conj_mul, phDn_cre_upM, phDn_ann_upM]

/-- `phDn A` maps `n_{x↓}` to `1 - n_{x↓}`. -/
lemma phDn_num_dnM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * num (dnM x) * (phDn A)ᴴ = 1 - num (dnM x) := by
  rw [num, phDn_conj_mul, phDn_cre_dnM, phDn_ann_dnM, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sublatticeSign_sq, one_smul, eq_sub_iff_add_eq]
  simpa using ann_mul_cre_add (dnM x) (dnM x)

/-- `phDn A` leaves `N↑` invariant. -/
theorem phDn_numUp (A : Finset (Fin M)) : phDn A * numUp * (phDn A)ᴴ = numUp := by
  rw [numUp, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => phDn_num_upM A x

/-- `phDn A` maps `N↓` to `M - N↓`. -/
theorem phDn_numDn (A : Finset (Fin M)) : phDn A * numDn * (phDn A)ᴴ = (M : ℂ) • 1 - numDn := by
  rw [numDn, Finset.mul_sum, Finset.sum_mul]
  simp_rw [phDn_num_dnM]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul ℂ]

/-- `phDn A` maps `S⁺` to the staggered pair-creation operator `Σ_x ε_A(x) c†_{x↑} c†_{x↓}`. -/
theorem phDn_spinPlus (A : Finset (Fin M)) :
    phDn A * spinPlus * (phDn A)ᴴ = ∑ x, sublatticeSign A x • (cre (upM x) * cre (dnM x)) := by
  rw [spinPlus, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [phDn_conj_mul, phDn_cre_upM, phDn_ann_dnM, Matrix.mul_smul]

/-! ### P3: Transformation of the Hubbard Hamiltonian -/

/-- For symmetric hopping `t` connecting only `A` with `Aᶜ`, `phDn A` leaves `spinOneBody t t`
invariant. -/
theorem phDn_spinOneBody (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) :
    phDn A * spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) * (phDn A)ᴴ =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) := by
  have hup : ∀ x y : Fin M,
      phDn A * ((t x y : ℂ) • (cre (upM x) * ann (upM y))) * (phDn A)ᴴ =
        (t x y : ℂ) • (cre (upM x) * ann (upM y)) := by
    intro x y
    rw [Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul, phDn_cre_upM, phDn_ann_upM]
  have hdn : ∀ x y : Fin M,
      phDn A * ((t x y : ℂ) • (cre (dnM x) * ann (dnM y))) * (phDn A)ᴴ =
        (t y x : ℂ) • (cre (dnM y) * ann (dnM x)) := by
    intro x y
    by_cases htxy : t x y = 0
    · have htyx : t y x = 0 := by rw [ht.apply x y]; exact htxy
      simp [htxy, htyx]
    · have hne : x ≠ y := by
        rintro rfl
        have h := hbip x x htxy
        tauto
      have hsign : sublatticeSign A x * sublatticeSign A y = -1 := by
        have h := hbip x y htxy
        unfold sublatticeSign
        by_cases hx : x ∈ A
        · have hy : y ∉ A := h.mp hx
          simp [hx, hy]
        · have hy : y ∈ A := by by_contra hny; exact hx (h.mpr hny)
          simp [hx, hy]
      have hcar : ann (dnM x) * cre (dnM y) = -(cre (dnM y) * ann (dnM x)) := by
        have h := ann_mul_cre_add (dnM x) (dnM y)
        rw [ite_eq_right (fun e => hne (dnM_injective e))] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul, phDn_cre_dnM, phDn_ann_dnM,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, hsign, hcar,
        show (t x y : ℂ) * (-1) = -(t y x : ℂ) by rw [ht.apply x y]; ring, neg_smul, smul_neg,
        neg_neg]
  conv_lhs => rw [spinOneBody, Finset.mul_sum, Finset.sum_mul]
  have hsplit : ∑ x : Fin M, phDn A *
      (∑ y : Fin M, ((t.map ((↑) : ℝ → ℂ)) x y • (cre (upM x) * ann (upM y)) +
        (t.map ((↑) : ℝ → ℂ)) x y • (cre (dnM x) * ann (dnM y)))) * (phDn A)ᴴ =
      (∑ x : Fin M, ∑ y : Fin M, (t x y : ℂ) • (cre (upM x) * ann (upM y))) +
      (∑ x : Fin M, ∑ y : Fin M, (t y x : ℂ) • (cre (dnM y) * ann (dnM x))) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Matrix.map_apply, hup, hdn,
      Finset.sum_add_distrib]
  rw [hsplit]
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun x y => (t y x : ℂ) • (cre (dnM y) * ann (dnM x)))]
  conv_rhs => rw [spinOneBody]
  simp_rw [Finset.sum_add_distrib, Matrix.map_apply]

/-- **Repulsive ↦ attractive**: for bipartite symmetric `t`, `phDn A` maps `hubbardHamPH t U` to
`hubbardHamPH t (-U)`. -/
theorem phDn_hubbardHamPH (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    phDn A * hubbardHamPH t U * (phDn A)ᴴ = hubbardHamPH t (-U) := by
  rw [hubbardHamPH, hubbardHamPH, mul_add, add_mul, phDn_spinOneBody A ht hbip]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, phDn_conj_mul]
  have h1 : phDn A * (num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) * (phDn A)ᴴ =
      num (upM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M)) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, phDn_num_upM,
      phDn_mul_conjTranspose]
  have h2 : phDn A * (num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) * (phDn A)ᴴ =
      -(num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, phDn_num_dnM,
      phDn_mul_conjTranspose]
    have hhalf : (1 : FockOp (M + M)) - (2⁻¹ : ℂ) • (1 : FockOp (M + M)) =
        (2⁻¹ : ℂ) • (1 : FockOp (M + M)) := by
      have hc : ((1 : ℂ) - 2⁻¹) • (1 : FockOp (M + M)) = (2⁻¹ : ℂ) • (1 : FockOp (M + M)) := by
        congr 1; norm_num
      simpa [sub_smul, one_smul] using hc
    calc (1 : FockOp (M + M)) - num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))
        = (1 - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) - num (dnM x) := by abel
      _ = (2⁻¹ : ℂ) • (1 : FockOp (M + M)) - num (dnM x) := by rw [hhalf]
      _ = -(num (dnM x) - (2⁻¹ : ℂ) • (1 : FockOp (M + M))) := by abel
  rw [h1, h2, mul_neg, smul_neg, ← neg_smul]
  simp [Pi.neg_apply]

/-! ### P4: Sector bijection -/

/-- `phDn A` maps the sector `(a, b)` bijectively onto `(a, M - b)` when `b ≤ M`. -/
theorem phDn_mem_upDnSector_iff (A : Finset (Fin M)) {a b : ℕ} (hb : b ≤ M)
    {Ψ : Fock (M + M)} :
    toFockCLM (phDn A) Ψ ∈ upDnSector M a (M - b) ↔ Ψ ∈ upDnSector M a b := by
  rw [mem_upDnSector_iff, mem_upDnSector_iff]
  have heval : ∀ u v : Finset (Fin M),
      toFockCLM (phDn A) Ψ (spinConf u v) = dnPhase A v * Ψ (spinConf u vᶜ) :=
    fun u v => phDn_mulVec A Ψ.ofLp u v
  constructor
  · intro h w hw
    rw [← spinConf_parts w] at hw ⊢
    set u := upPart w
    set v := dnPart w
    have hne : toFockCLM (phDn A) Ψ (spinConf u vᶜ) ≠ 0 := by
      rw [heval, compl_compl]
      exact mul_ne_zero (dnPhase_ne_zero A vᶜ) hw
    have hcard := h (spinConf u vᶜ) hne
    simp only [upPart_spinConf, dnPart_spinConf, card_compl_conf] at hcard ⊢
    have hvM : v.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ v
    exact ⟨hcard.1, by omega⟩
  · intro h w hw
    rw [← spinConf_parts w] at hw ⊢
    set u := upPart w
    set v := dnPart w
    rw [heval] at hw
    have hne : Ψ (spinConf u vᶜ) ≠ 0 := right_ne_zero_of_mul hw
    have hcard := h (spinConf u vᶜ) hne
    simp only [upPart_spinConf, dnPart_spinConf, card_compl_conf] at hcard ⊢
    have hvM : v.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ v
    exact ⟨hcard.1, by omega⟩

end QM.ManyBody
