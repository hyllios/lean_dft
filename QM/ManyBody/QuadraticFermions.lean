/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.BogoliubovVacuum

/-!
# Simple ground states of quadratic fermion Hamiltonians

## Main results

* `QuadraticFermion.vacuum` constructs a Bogoliubov transformation annihilating
  any normalized simple ground state on the full finite Fock space.
* `QuadraticFermion.projector` gives idempotence of its generalized density.
-/

namespace QM.ManyBody

open Matrix
open scoped ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

/-- Linear combinations of constants and even quadratic monomials, including
anomalous terms. Hermiticity is imposed separately. -/
inductive QuadraticFermion : Op → Prop
  | one : QuadraticFermion 1
  | pair (i j : I) : QuadraticFermion (doubledField i * doubledField j)
  | add {A B} : QuadraticFermion A → QuadraticFermion B → QuadraticFermion (A + B)
  | smul (z : ℂ) {A} : QuadraticFermion A → QuadraticFermion (z • A)

namespace QuadraticFermion

lemma zero : QuadraticFermion (0 : Op) := by
  simpa using smul 0 (one (M := M))

lemma neg {A : Op} (h : QuadraticFermion A) : QuadraticFermion (-A) := by
  simpa using smul (-1) h

lemma smul_real (r : ℝ) {A : Op} (h : QuadraticFermion A) : QuadraticFermion (r • A) := by
  simpa only [Complex.coe_smul] using smul (r : ℂ) h

lemma sum {ι : Type*} (s : Finset ι) {A : ι → Op} (h : ∀ i, QuadraticFermion (A i)) :
    QuadraticFermion (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

lemma normal (i j : Fin M) : QuadraticFermion (cre i * ann j) :=
  pair (.inr i) (.inl j)

lemma anomalous (i j : Fin M) : QuadraticFermion (ann i * ann j) :=
  pair (.inl i) (.inl j)

private def parity (M : ℕ) : FockOp M := diagonal fun s => (-1 : ℂ) ^ s.card

private lemma parity_sq : parity M * parity M = 1 := by
  ext s t
  rw [parity, diagonal_mul]
  by_cases h : s = t
  · subst t
    rw [diagonal_apply_eq, ← mul_pow, neg_mul_neg, one_mul, one_pow, Matrix.one_apply_eq]
  · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private lemma odd_field (i : I) :
    parity M * doubledField i = -(doubledField i * parity M) := by
  ext s t
  cases i with
  | inl i =>
    simp only [parity, diagonal_mul, Matrix.neg_apply, mul_diagonal, doubledField, Sum.elim_inl,
      ann_apply]
    split
    · next h => rw [h.2, Finset.card_insert_of_notMem h.1, pow_succ]; ring
    · simp
  | inr i =>
    simp only [parity, diagonal_mul, Matrix.neg_apply, mul_diagonal, doubledField, Sum.elim_inr,
      cre]
    split
    · next h => rw [h.2, Finset.card_insert_of_notMem h.1, pow_succ]; ring
    · simp

private lemma even {H : Op} (h : QuadraticFermion H) :
    parity M * H = H * parity M := by
  induction h with
  | one => simp
  | pair i j =>
    rw [← Matrix.mul_assoc, odd_field, Matrix.neg_mul, Matrix.mul_assoc, odd_field,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  | add _ _ ha hb => rw [Matrix.mul_add, ha, hb, Matrix.add_mul]
  | smul z _ ha => rw [Matrix.mul_smul, ha, Matrix.smul_mul]

private lemma adj_field (i : I) : (doubledField i)ᴴ = doubledField i.swap := by
  cases i <;> simp [doubledField, ann]

lemma adjoint {A : Op} (h : QuadraticFermion A) : QuadraticFermion Aᴴ := by
  induction h with
  | one => rw [conjTranspose_one]; exact one
  | pair i j => rw [conjTranspose_mul, adj_field, adj_field]; exact pair _ _
  | add _ _ h g => rw [conjTranspose_add]; exact h.add g
  | smul z _ h => rw [conjTranspose_smul]; exact smul _ h

private lemma field_car (i j : I) :
    doubledField i * doubledField j + doubledField j * doubledField i =
      if i.swap = j then 1 else 0 := by
  simpa only [adj_field, Sum.swap_swap] using doubledField_car i.swap j

-- The commutator with an even quadratic expression preserves the doubled field.
private lemma closes {H : Op} (h : QuadraticFermion H) :
    ∃ B : Mat, ∀ i, H * doubledField i - doubledField i * H = rotatedField B i := by
  induction h with
  | one => exact ⟨0, by simp [rotatedField]⟩
  | pair j k =>
    let B : Mat := fun i l =>
      (if k.swap = i ∧ j = l then 1 else 0) - (if j.swap = i ∧ k = l then 1 else 0)
    refine ⟨B, fun i => ?_⟩
    have hc : doubledField j * doubledField k * doubledField i -
        doubledField i * (doubledField j * doubledField k) =
        doubledField j * (doubledField k * doubledField i + doubledField i * doubledField k) -
        (doubledField j * doubledField i + doubledField i * doubledField j) * doubledField k := by
      noncomm_ring
    rw [hc, field_car, field_car]
    by_cases h₁ : k.swap = i <;> by_cases h₂ : j.swap = i <;>
      simp [rotatedField, B, h₁, h₂, sub_smul, Finset.sum_sub_distrib, ite_smul]
  | add _ _ ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun i => ?_⟩
    rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm, hA, hB]
    simp [rotatedField, add_smul, Finset.sum_add_distrib]
  | smul z _ ha =>
    obtain ⟨A, hA⟩ := ha
    refine ⟨z • A, fun i => ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hA]
    simp [rotatedField, Finset.smul_sum, smul_smul]

private lemma anti_row (B : Mat) (i j : I) :
    (doubledField i)ᴴ * rotatedField B j + rotatedField B j * (doubledField i)ᴴ =
      B j i • (1 : Op) := by
  rw [rotatedField, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, doubledField_car,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma coeff_eq {x y : ℂ} (h : x • (1 : Op) = y • (1 : Op)) : x = y := by
  simpa using congrArg (fun A : Op => A ∅ ∅) h

private lemma hermitian {H : Op} {B : Mat} (hH : H.IsHermitian)
    (hc : ∀ i, H * doubledField i - doubledField i * H = rotatedField B i) :
    B.IsHermitian := by
  ext i j
  rw [conjTranspose_apply]
  apply coeff_eq (M := M)
  have he := congrArg conjTranspose (anti_row B i j)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_smul, conjTranspose_one] at he
  rw [← he, ← anti_row, ← hc, ← hc, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    hH.eq]
  have hcomm : H * ((doubledField j)ᴴ * doubledField i +
      doubledField i * (doubledField j)ᴴ) =
      ((doubledField j)ᴴ * doubledField i + doubledField i * (doubledField j)ᴴ) * H := by
    rw [doubledField_car]
    split <;> simp
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc] at hcomm ⊢
  linear_combination (norm := abel) -hcomm

private lemma diagonalize {H : Op} (h : QuadraticFermion H) (hH : H.IsHermitian) :
    ∃ (U : Mat) (r : I → ℝ), U ∈ unitaryGroup (I) ℂ ∧
      ∀ i, H * rotatedField U i - rotatedField U i * H = r i • rotatedField U i := by
  obtain ⟨B, hc⟩ := h.closes
  have hb := hermitian hH hc
  let V : Mat := hb.eigenvectorUnitary
  let U := Vᴴ
  have he : U * V = 1 := mem_unitaryGroup_iff'.mp hb.eigenvectorUnitary.property
  have hu : U ∈ unitaryGroup (I) ℂ := by
    apply mem_unitaryGroup_iff.mpr
    change Vᴴ * (Vᴴ)ᴴ = 1
    rwa [conjTranspose_conjTranspose]
  let D := diagonal (fun i => (hb.eigenvalues i : ℂ))
  have hs : B = V * D * U := hb.spectral_theorem
  have hd : U * B = D * U := by
    nth_rw 1 [hs]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.one_mul]
  refine ⟨U, hb.eigenvalues, hu, fun i => ?_⟩
  have hrow : H * rotatedField U i - rotatedField U i * H = rotatedField (U * B) i := by
    rw [rotatedField, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hc, rotatedField, Finset.smul_sum,
      Matrix.mul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [hrow, hd, ← Complex.coe_smul]
  simp only [rotatedField, D, diagonal_mul, Finset.smul_sum, smul_smul]

private lemma odd_rotated (U : Mat) (i : I) :
    parity M * rotatedField U i = -(rotatedField U i * parity M) := by
  simp only [rotatedField, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    odd_field, smul_neg, Finset.sum_neg_distrib]

local notation "Vec" => Finset (Fin M) → ℂ

private lemma kills {H A : Op} {x : Vec} {e r : ℝ}
    (h : QuadraticFermion H) (hp : (H - e • (1 : Op)).PosSemidef)
    (hx : H *ᵥ x = e • x)
    (hs : ∀ y, H *ᵥ y = e • y → ∃ z : ℂ, y = z • x)
    (ho : parity M * A = -(A * parity M))
    (ha : H * A - A * H = r • A) (hr : r ≤ 0) : A *ᵥ x = 0 := by
  have he : (H - e • (1 : Op)) *ᵥ (A *ᵥ x) = r • (A *ᵥ x) := by
    have hh := congrArg (fun L : Op => L *ᵥ x) ha
    simp only [sub_mulVec, ← mulVec_mulVec, hx, mulVec_smul, smul_mulVec] at hh
    rwa [sub_mulVec, smul_mulVec, one_mulVec]
  have hk : (H - e • (1 : Op)) *ᵥ (A *ᵥ x) = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    refine le_antisymm ?_ (hp.dotProduct_mulVec_nonneg _)
    rw [he, dotProduct_smul]
    exact smul_nonpos_of_nonpos_of_nonneg hr (dotProduct_star_self_nonneg _)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hk
  obtain ⟨z, hz⟩ := hs _ hk
  obtain ⟨w, hw⟩ := hs (parity M *ᵥ x) (by
    rw [mulVec_mulVec, ← h.even, ← mulVec_mulVec, hx, mulVec_smul])
  have heq : parity M *ᵥ (A *ᵥ x) = -(parity M *ᵥ (A *ᵥ x)) := by
    conv_lhs => rw [mulVec_mulVec, ho, neg_mulVec, ← mulVec_mulVec, hw, mulVec_smul]
    rw [hz, mulVec_smul,
      hw, smul_comm w z]
  have hz' := neg_eq_self.mp heq.symm
  have := congrArg (fun y => parity M *ᵥ y) hz'
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, parity_sq, Matrix.one_mul, one_mulVec,
    mulVec_zero] using this

-- Every eigenfield or its adjoint annihilates the ground state.
private lemma split_modes {H : Op} {x : Vec} {e : ℝ}
    (h : QuadraticFermion H) (hp : (H - e • (1 : Op)).PosSemidef)
    (hx : H *ᵥ x = e • x)
    (hs : ∀ y, H *ᵥ y = e • y → ∃ z : ℂ, y = z • x) :
    ∃ U : Mat, U ∈ unitaryGroup (I) ℂ ∧
      ∀ i, rotatedField U i *ᵥ x = 0 ∨ (rotatedField U i)ᴴ *ᵥ x = 0 := by
  have hH : H.IsHermitian := by
    have hh := hp.isHermitian.add
      (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint e))
    rwa [sub_add_cancel] at hh
  obtain ⟨U, r, hu, he⟩ := h.diagonalize hH
  refine ⟨U, hu, fun i => ?_⟩
  rcases le_total (r i) 0 with hi | hi
  · exact Or.inl (h.kills hp hx hs (odd_rotated _ _) (he i) hi)
  right
  apply h.kills hp hx hs _ _ (neg_nonpos.mpr hi)
  · have hh := congrArg conjTranspose (odd_rotated U i)
    have hpar : (parity M)ᴴ = parity M := by simp [parity]
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, hpar] at hh
    rw [hh, neg_neg]
  · have hh := congrArg conjTranspose (he i)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_smul,
      hH.eq, star_trivial] at hh
    rw [neg_smul, ← hh, neg_sub]

private lemma trace_rotation {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) {U : Mat}
    (hu : U ∈ unitaryGroup (I) ℂ) :
    ∑ i, (fockDensity Ψ * ((rotatedField U i)ᴴ * rotatedField U i)).trace = (M : ℂ) := by
  have hh : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    rw [transpose_conjTranspose, ← conjTranspose_transpose, ← transpose_mul, h, transpose_one]
  simp_rw [← change_modes]
  change ((Uᵀ)ᴴ * generalizedRDM (fockDensity Ψ) * Uᵀ).trace = _
  rw [trace_mul_cycle, hh, Matrix.one_mul, generalizedRDM_blocks hΨ]
  simp [trace, Fintype.sum_sum_type, nambuMatrix, Finset.sum_sub_distrib]

private lemma select {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) {U : Mat}
    (hu : U ∈ unitaryGroup (I) ℂ)
    (hs : ∀ i, rotatedField U i *ᵥ Ψ.ofLp = 0 ∨ (rotatedField U i)ᴴ *ᵥ Ψ.ofLp = 0) :
    ∃ f : Fin M → (I), Function.Injective f ∧ ∀ i, rotatedField U (f i) *ᵥ Ψ.ofLp = 0 := by
  classical
  let p := fun i => rotatedField U i *ᵥ Ψ.ofLp = 0
  have zero (A B : Op) (h : B *ᵥ Ψ.ofLp = 0) :
      (fockDensity Ψ * (A * B)).trace = 0 := by
    rw [trace_mul_comm, fockDensity, mul_vecMulVec, ← mulVec_mulVec, h]
    simp
  have hd (i : I) : (fockDensity Ψ * ((rotatedField U i)ᴴ * rotatedField U i)).trace =
      1 - (if p i then 1 else 0 : ℂ) := by
    by_cases h : p i
    · simp [zero _ _ h, h]
    have he := rotated_car hu i i
    rw [ite_eq_left rfl, ← eq_sub_iff_add_eq] at he
    rw [he, Matrix.mul_sub, trace_sub, zero _ _ ((hs i).resolve_left h), Matrix.mul_one,
      trace_fockDensity hΨ, ite_eq_right h]
  have hc := trace_rotation hΨ hu
  simp_rw [hd] at hc
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Finset.sum_boole] at hc
  have he : Fintype.card {i // p i} = M := by
    rw [Fintype.card_subtype]
    push_cast at hc
    exact_mod_cast (show ((Finset.univ.filter p).card : ℂ) = M by linear_combination -hc)
  let e := (Fintype.equivOfCardEq ((Fintype.card_fin M).trans he.symm))
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

private def complete (U : Mat) (f : Fin M → (I)) : Mat := fun i j =>
  Sum.elim (fun a => U (f a) j) (fun a => star (U (f a) j.swap)) i

private lemma adj_complete (U : Mat) (f : Fin M → (I)) (i : Fin M) :
    rotatedField (complete U f) (.inr i) = (rotatedField (complete U f) (.inl i))ᴴ := by
  simp only [rotatedField, conjTranspose_sum, conjTranspose_smul, adj_field]
  rw [← Equiv.sum_comp (Equiv.sumComm (Fin M) (Fin M))
    (fun j => star (complete U f (.inl i) j) • doubledField j.swap)]
  apply Finset.sum_congr rfl
  intro j _
  simp [complete]

private lemma canonical {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) {U : Mat}
    (hu : U ∈ unitaryGroup (I) ℂ) {f : Fin M → (I)} (hf : Function.Injective f)
    (hk : ∀ i, rotatedField U (f i) *ᵥ Ψ.ofLp = 0) :
    complete U f ∈ unitaryGroup (I) ℂ := by
  let V := complete U f
  have ha (i : Fin M) : rotatedField V (.inl i) = rotatedField U (f i) := rfl
  have hb (i : Fin M) : rotatedField V (.inr i) = (rotatedField U (f i))ᴴ :=
    adj_complete U f i
  have cross (i j : Fin M) :
      rotatedField U (f i) * rotatedField U (f j) +
        rotatedField U (f j) * rotatedField U (f i) = 0 := by
    have hc := rotated_car_entry V (.inr i) (.inl j)
    rw [hb, conjTranspose_conjTranspose, ha] at hc
    have hh := congrArg (fun L : Op => (fockDensity Ψ * L).trace) hc
    simp only [Matrix.mul_smul, trace_smul, trace_fockDensity hΨ,
      smul_eq_mul, mul_one] at hh
    rw [trace_mul_comm, fockDensity, mul_vecMulVec, add_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, hk, hk, mulVec_zero, mulVec_zero, add_zero] at hh
    rw [hc, ← hh]
    simp
  have car (i j : I) : (rotatedField V i)ᴴ * rotatedField V j +
      rotatedField V j * (rotatedField V i)ᴴ = if i = j then 1 else 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [ha, rotated_car hu, hf.eq_iff]
      | inr j =>
        have hh := congrArg conjTranspose (cross j i)
        simpa [ha, hb] using hh
    | inr i =>
      cases j with
      | inl j => simp [hb, ha, cross]
      | inr j =>
        rw [hb, hb, conjTranspose_conjTranspose, add_comm, rotated_car hu]
        simp [hf.eq_iff, eq_comm]
  have hm : (Vᵀ)ᴴ * Vᵀ = 1 := by
    ext i j
    apply coeff_eq (M := M)
    rw [← rotated_car_entry, car, Matrix.one_apply]
    split <;> simp
  apply mem_unitaryGroup_iff.mpr
  change V * Vᴴ = 1
  apply Matrix.transpose_injective
  rw [transpose_mul, conjTranspose_transpose, ← transpose_conjTranspose, transpose_one]
  exact hm

/-- A simple ground state on the full Fock space is a quasiparticle vacuum. -/
theorem vacuum {H : Op} {e : ℝ} {Ψ : Fock M} (h : QuadraticFermion H)
    (hu : ‖Ψ‖ = 1) (hx : H *ᵥ Ψ.ofLp = e • Ψ.ofLp)
    (hp : (H - e • (1 : Op)).PosSemidef)
    (hs : ∀ y, H *ᵥ y = e • y → ∃ z : ℂ, y = z • Ψ.ofLp) :
    ∃ U : Mat, IsBogoliubovVacuum Ψ U := by
  obtain ⟨U, hU, ht⟩ := h.split_modes hp hx hs
  obtain ⟨f, hf, hk⟩ := select hu hU ht
  exact ⟨complete U f, hu, canonical hu hU hf hk, adj_complete U f, hk⟩

/-- The full generalized density of any simple quadratic ground state is a projector. -/
theorem projector {H : Op} {e : ℝ} {Ψ : Fock M} (h : QuadraticFermion H)
    (hu : ‖Ψ‖ = 1) (hx : H *ᵥ Ψ.ofLp = e • Ψ.ofLp)
    (hp : (H - e • (1 : Op)).PosSemidef)
    (hs : ∀ y, H *ᵥ y = e • y → ∃ z : ℂ, y = z • Ψ.ofLp) :
    generalizedRDM (fockDensity Ψ) * generalizedRDM (fockDensity Ψ) =
      generalizedRDM (fockDensity Ψ) :=
  (h.vacuum hu hx hp hs).choose_spec.projector

end QuadraticFermion

end

end QM.ManyBody
