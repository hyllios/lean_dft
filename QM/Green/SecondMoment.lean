/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import QM.Green.FixedInteraction

/-!
# The second moment of the self-energy

For an eigenstate of a Hermitian `H`, the coefficient `Σ₂ = M₂ - M₁²` of `1/z` in the
high-frequency expansion of the self-energy (S4) is an anticommutator expectation:
`Σ₂ = (⟨Ψ| {R_i, R_j†} |Ψ⟩)_ij` with `R_i = [c_i, H] - Σ_k (M₁)_ik c_k`, the part of `[c_i, H]` that
is not linear in the annihilation operators. Hence `Σ₂ ⪰ 0` (a sum of two Gram matrices). For
`H = h + V`, `R_i = [c_i, V] - Σ_k Σ_HF[γ]_ik c_k` does not involve `h`.

## Main definitions

* `commAnn H i = [c_i, H]`.
* `moment1 H Ψ`, `moment2 H Ψ`: the anticommutator forms of the first two moments.
* `restOp H Ψ i = [c_i, H] - Σ_k (M₁)_ik c_k`.

## Main results

* `moment1_isHermitian`, `moment2_eq`: `M₂_ij = ⟨{[c_i, H], [c_j, H]†}⟩` for an eigenstate.
* `moment2_sub_sq` (**D.1**): `M₂ - M₁² = (⟨{R_i, R_j†}⟩)_ij`.
* `posSemidef_expect_acomm`: such matrices are positive semidefinite.
* `restOp_ham` (**D.1**): for `H = h + V`, `R_i = [c_i, V] - Σ_k Σ_HF[γ]_ik c_k`.
* `tendsto_selfEnergy_second_rest`, `posSemidef_sigma2` (**D.1**): `Σ(z) = Σ_HF + Σ₂/z + o(1/z)`
  with `Σ₂ = (⟨{R_i, R_j†}⟩)_ij ⪰ 0`.
* `acomm_cubic_cubic`: normal ordering of `{c_b† c_d c_c, c_e† c_f† c_g}`.
* `kV`, `expectL_acomm_commV`, `sigma2_eq_kV` (**D.2**): `Σ₂ = K_V[γ, Γ] - Σ_HF[γ] Σ_HF[γ]†`,
  with `K_V` linear in the one- and two-body density matrices (`kV_sum`).
* `tendsto_selfEnergy_second_kV`, `sigma2_eq_of_rdm`, `tendsto_selfEnergy_second_kV_ens` (**D.3**):
  the `1/z` coefficient of the self-energy for fixed `V`, for eigenstates and ensembles.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Adjoints -/

lemma star_ann (i : Fin M) : star (ann i : FockOp M) = cre i := by
  rw [ann, star_eq_conjTranspose, conjTranspose_conjTranspose]

lemma star_cre (i : Fin M) : star (cre i : FockOp M) = ann i := by
  rw [ann, star_eq_conjTranspose]

/-- `[c_i, H]`. -/
def commAnn (H : FockOp M) (i : Fin M) : FockOp M := ann i * H - H * ann i

/-! ### Expectation values -/

lemma expectL_star (Ψ : Fock M) (X : FockOp M) : expectL Ψ (star X) = star (expectL Ψ X) := by
  rw [expectL_apply, expectL_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

lemma expectL_mul (Ψ : Fock M) (X Y : FockOp M) :
    expectL Ψ (X * Y) = inner ℂ (toFockCLM (star X) Ψ) (toFockCLM Y Ψ) := by
  rw [expectL_apply, map_mul, mul_apply_eq_comp, map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma expectL_one {Ψ : Fock M} (hn : ‖Ψ‖ = 1) : expectL Ψ 1 = 1 := by
  rw [expectL_apply, map_one, _root_.one_apply_eq_self, inner_self_eq_norm_sq_to_K, hn]; simp

/-- Anticommutator expectations `(⟨Ψ| {R_i, R_j†} |Ψ⟩)_ij` are positive semidefinite. -/
theorem posSemidef_expect_acomm (Ψ : Fock M) (R : Fin M → FockOp M) :
    (of fun i j => expectL Ψ (acomm (R i) (star (R j)))).PosSemidef := by
  have h : (of fun i j => expectL Ψ (acomm (R i) (star (R j)))) =
      gram ℂ (fun i => toFockCLM (star (R i)) Ψ) + (gram ℂ (fun i => toFockCLM (R i) Ψ))ᵀ := by
    ext i j
    simp only [of_apply, acomm, map_add, Matrix.add_apply, Matrix.transpose_apply, gram_apply,
      expectL_mul, star_star]
  rw [h]
  exact (posSemidef_gram ℂ _).add (posSemidef_gram ℂ _).transpose

section Eigen

variable {H : FockOp M} (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
  (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ)
include hH hΨ

/-- Commutators with `H` have zero expectation in an eigenstate. -/
lemma expectL_comm_H (Y : FockOp M) : expectL Ψ (Y * H - H * Y) = 0 := by
  rw [map_sub, expectL_apply, expectL_apply, map_mul, map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, hΨ, map_smul, inner_smul_right, inner_H_of_eigen hH hΨ,
    sub_self]

/-- In an eigenstate, `⟨{[X, H], B}⟩ = ⟨{X, [H, B]}⟩`. -/
lemma expectL_acomm_comm (X B : FockOp M) :
    expectL Ψ (acomm (X * H - H * X) B) = expectL Ψ (acomm X (H * B - B * H)) := by
  have : acomm (X * H - H * X) B =
      (acomm X B * H - H * acomm X B) + acomm X (H * B - B * H) := by
    simp only [acomm]; noncomm_ring
  rw [this, map_add, expectL_comm_H hH hΨ, zero_add]

omit hΨ in
lemma comm_cre_eq_star (j : Fin M) : H * cre j - cre j * H = star (commAnn H j) := by
  rw [commAnn, star_sub, star_mul, star_mul, star_ann, star_eq_conjTranspose H, hH.eq]

/-- The first moment `(M₁)_ij = ⟨{[c_i, H], c_j†}⟩`. -/
noncomputable def moment1 (H : FockOp M) (Ψ : Fock M) : Matrix (Fin M) (Fin M) ℂ :=
  of fun i j => expectL Ψ (acomm (commAnn H i) (cre j))

/-- The second moment `(M₂)_ij = ⟨{[[c_i, H], H], c_j†}⟩`. -/
noncomputable def moment2 (H : FockOp M) (Ψ : Fock M) : Matrix (Fin M) (Fin M) ℂ :=
  of fun i j => expectL Ψ (acomm (commAnn H i * H - H * commAnn H i) (cre j))

lemma moment1_eq' (i j : Fin M) :
    moment1 H Ψ i j = expectL Ψ (acomm (ann i) (star (commAnn H j))) := by
  rw [moment1, of_apply, commAnn, expectL_acomm_comm hH hΨ, comm_cre_eq_star hH]

lemma moment2_eq (i j : Fin M) :
    moment2 H Ψ i j = expectL Ψ (acomm (commAnn H i) (star (commAnn H j))) := by
  rw [moment2, of_apply, expectL_acomm_comm hH hΨ, comm_cre_eq_star hH]

lemma moment1_isHermitian : (moment1 H Ψ).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, moment1, of_apply, ← expectL_star, star_acomm, star_cre,
    ← moment1_eq' hH hΨ]
  rfl

/-- `R_i = [c_i, H] - Σ_k (M₁)_ik c_k`. -/
noncomputable def restOp (H : FockOp M) (Ψ : Fock M) (i : Fin M) : FockOp M :=
  commAnn H i - ∑ k, moment1 H Ψ i k • ann k

/-- **D.1**: for a normalized eigenstate, `M₂ - M₁² = (⟨{R_i, R_j†}⟩)_ij`. -/
theorem moment2_sub_sq (hn : ‖Ψ‖ = 1) :
    moment2 H Ψ - moment1 H Ψ * moment1 H Ψ =
      of fun i j => expectL Ψ (acomm (restOp H Ψ i) (star (restOp H Ψ j))) := by
  have hm := moment1_isHermitian hH hΨ
  have e1 : ∀ i l, expectL Ψ (acomm (commAnn H i) (cre l)) = moment1 H Ψ i l := fun _ _ => rfl
  have e2 : ∀ k j, expectL Ψ (acomm (ann k) (star (commAnn H j))) = moment1 H Ψ k j :=
    fun k j => (moment1_eq' hH hΨ k j).symm
  have e3 : ∀ k l, expectL Ψ (acomm (ann k) (cre l)) = if k = l then 1 else 0 := by
    intro k l
    rw [acomm, ann_mul_cre_add]
    split_ifs
    · exact expectL_one hn
    · exact map_zero _
  have hstar : ∀ j l, star (moment1 H Ψ j l) = moment1 H Ψ l j := fun j l => by
    rw [← conjTranspose_apply, hm.eq]
  ext i j
  simp only [restOp, star_sub, star_sum, star_smul, star_ann, acomm_sub_left, acomm_sub_right,
    acomm_sum_left, acomm_sum_right, acomm_smul_left, acomm_smul_right, map_sub, map_sum,
    map_smul, e1, e2, e3, hstar, smul_eq_mul, of_apply, Matrix.sub_apply, Matrix.mul_apply,
    ← moment2_eq hH hΨ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self]
  simp

end Eigen

/-! ### `H = h + V` -/

section Ham

variable {h : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

lemma moment1_ham {Ψ : Fock M} (hn : ‖Ψ‖ = 1) : moment1 (ham h V) Ψ = fockMat h V (rdm1 Ψ) := by
  ext i j
  exact expect_anticomm_ham h V hn i j

/-- **D.1 (the rest operator does not involve `h`)**: for `H = h + V`,
`R_i = [c_i, V] - Σ_k Σ_HF[γ]_ik c_k`. -/
theorem restOp_ham {Ψ : Fock M} (hn : ‖Ψ‖ = 1) (i : Fin M) :
    restOp (ham h V) Ψ i =
      (ann i * twoBody V - twoBody V * ann i) - ∑ k, fockMat 0 V (rdm1 Ψ) i k • ann k := by
  rw [restOp, moment1_ham hn, fockMat_eq_add, commAnn]
  have hsplit : ann i * ham h V - ham h V * ann i =
      (ann i * oneBody h - oneBody h * ann i) + (ann i * twoBody V - twoBody V * ann i) := by
    rw [ham, mul_add, add_mul]; abel
  have hsum : ∑ k, (h + fockMat 0 V (rdm1 Ψ)) i k • ann k =
      ∑ k, h i k • ann k + ∑ k, fockMat 0 V (rdm1 Ψ) i k • ann k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.add_apply, add_smul]
  rw [hsplit, comm_ann_oneBody, hsum]
  exact add_sub_add_left_eq_sub _ _ _

/-- **D.1 (the `1/z` term of the self-energy)**: for `H = h + V` and a normalized eigenstate,
`z (Σ(z) - Σ_HF[γ]) → (⟨{R_i, R_j†}⟩)_ij` along `z = iη`. -/
theorem tendsto_selfEnergy_second_rest (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) •
      (selfEnergy h (greenMat (ham h V) Ψ) (I * η) - (fockMat h V (rdm1 Ψ) - h))) atTop
      (𝓝 (of fun i j =>
        expectL Ψ (acomm (restOp (ham h V) Ψ i) (star (restOp (ham h V) Ψ j))))) := by
  have hlim := tendsto_selfEnergy_second h V hH hΨ hn
  have hM2 : ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k =
      moment2 (ham h V) Ψ := by
    rw [sum_lehmannPole_sq_smul_weight_eq hH hΨ]
    ext i j
    simp only [moment2, of_apply, acomm, commAnn]
  have key : ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k -
      fockMat h V (rdm1 Ψ) * fockMat h V (rdm1 Ψ) =
      of fun i j => expectL Ψ (acomm (restOp (ham h V) Ψ i) (star (restOp (ham h V) Ψ j))) := by
    rw [hM2, ← moment1_ham hn, moment2_sub_sq hH hΨ hn]
  rw [← key]
  exact hlim

/-- **D.1 (`Σ₂ ⪰ 0`)**: the `1/z` coefficient of the self-energy of an eigenstate of `h + V` is
positive semidefinite. -/
theorem posSemidef_sigma2 (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    (moment2 (ham h V) Ψ - moment1 (ham h V) Ψ * moment1 (ham h V) Ψ).PosSemidef := by
  rw [moment2_sub_sq hH hΨ hn]
  exact posSemidef_expect_acomm Ψ _

end Ham

/-! ### D.2: normal ordering of `{[c_i, V], [c_j, V]†}` -/

/-- `{c_b† c_d c_c, c_g} = δ_gb c_d c_c`. -/
lemma anticomm_cubic_ann (b c d g : Fin M) :
    cre b * ann d * ann c * ann g + ann g * (cre b * ann d * ann c) =
      if g = b then ann d * ann c else 0 := by
  have e1 := ann_mul_ann_mul_ann (M := M) g d c
  calc cre b * ann d * ann c * ann g + ann g * (cre b * ann d * ann c)
      = cre b * (ann d * ann c * ann g) + (ann g * cre b) * ann d * ann c := by
        simp only [mul_assoc]
    _ = _ := by
      have e2 : cre b * ann g * ann d * ann c = cre b * (ann d * ann c * ann g) := by
        rw [← e1]; simp only [mul_assoc]
      rw [ann_mul_cre_eq, sub_mul, sub_mul, e2]
      split_ifs <;> simp

lemma acomm_triple {α : Type*} [Ring α] (X Y₁ Y₂ Y₃ : α) :
    X * (Y₁ * Y₂ * Y₃) + Y₁ * Y₂ * Y₃ * X =
      (X * Y₁ + Y₁ * X) * Y₂ * Y₃ - Y₁ * (X * Y₂ + Y₂ * X) * Y₃ + Y₁ * Y₂ * (X * Y₃ + Y₃ * X) := by
  noncomm_ring

/-- `c_b† c_d c_f† c_g = δ_df c_b† c_g + c_b† c_f† c_g c_d`. -/
lemma cre_ann_cre_ann (b d f g : Fin M) :
    cre b * ann d * (cre f * ann g) =
      (if d = f then cre b * ann g else 0) + cre b * cre f * ann g * ann d := by
  have : cre b * ann d * (cre f * ann g) = cre b * (ann d * cre f) * ann g := by
    simp only [mul_assoc]
  rw [this, ann_mul_cre_eq, mul_sub, sub_mul, mul_assoc (cre b * cre f), ann_mul_ann_eq]
  split_ifs <;> simp [mul_assoc, sub_eq_add_neg]

lemma comb5 {α : Type*} [AddCommGroup α] (A B C D E : α) :
    A - B - (C - D) + E = A - B - C + D + E := by abel

/-- **Normal ordering**: `{c_b† c_d c_c, c_e† c_f† c_g}` is a combination of `c†c` and `c†c†cc`. -/
lemma acomm_cubic_cubic (b c d e f g : Fin M) :
    acomm (cre b * ann d * ann c) (cre e * cre f * ann g) =
      (if c = e then (if d = f then cre b * ann g else 0) + cre b * cre f * ann g * ann d else 0) -
        (if d = e then (if c = f then cre b * ann g else 0) + cre b * cre f * ann g * ann c
          else 0) -
        (if c = f then cre e * cre b * ann d * ann g else 0) +
        (if d = f then cre e * cre b * ann c * ann g else 0) +
        (if g = b then cre e * cre f * ann d * ann c else 0) := by
  rw [acomm, acomm_triple, anticomm_cubic, anticomm_cubic, anticomm_cubic_ann]
  have k1 : ∀ (p : Prop) [Decidable p] (x y : Fin M),
      (if p then cre b * ann x else (0 : FockOp M)) * cre f * ann g =
        if p then (if x = f then cre b * ann g else 0) + cre b * cre f * ann g * ann x else 0 := by
    intro p _ x y
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; rw [mul_assoc, cre_ann_cre_ann]
    · simp only [hp, ↓reduceIte, zero_mul]
  have k2 : ∀ (p : Prop) [Decidable p] (x : Fin M),
      cre e * (if p then cre b * ann x else (0 : FockOp M)) * ann g =
        if p then cre e * cre b * ann x * ann g else 0 := by
    intro p _ x
    by_cases hp : p
    · simp only [hp, ↓reduceIte, mul_assoc]
    · simp only [hp, ↓reduceIte, mul_zero, zero_mul]
  have k3 : cre e * cre f * (if g = b then ann d * ann c else (0 : FockOp M)) =
      if g = b then cre e * cre f * ann d * ann c else 0 := by
    split_ifs
    · simp only [mul_assoc]
    · simp
  rw [sub_mul, sub_mul, k1 _ d d, k1 _ c c, mul_sub, sub_mul, k2, k2, k3]
  exact comb5 _ _ _ _ _

/-- The expectation of `{c_b† c_d c_c, c_e† c_f† c_g}` in terms of `γ` and `Γ`. -/
def tExp (γ : Matrix (Fin M) (Fin M) ℂ) (Γ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (b c d e f g : Fin M) : ℂ :=
  (if c = e then (if d = f then γ b g else 0) + Γ (b, f) (d, g) else 0) -
    (if d = e then (if c = f then γ b g else 0) + Γ (b, f) (c, g) else 0) -
    (if c = f then Γ (e, b) (g, d) else 0) + (if d = f then Γ (e, b) (g, c) else 0) +
    (if g = b then Γ (e, f) (c, d) else 0)

lemma expectL_quartic (Ψ : Fock M) (a b x y : Fin M) :
    expectL Ψ (cre a * cre b * ann x * ann y) = rdm2 Ψ (a, b) (y, x) := by
  rw [expectL_apply, rdm2]
  simp only [map_mul, mul_apply_eq_comp]
  rfl

lemma expectL_acomm_cubic (Ψ : Fock M) (b c d e f g : Fin M) :
    expectL Ψ (acomm (cre b * ann d * ann c) (cre e * cre f * ann g)) =
      tExp (rdm1 Ψ) (rdm2 Ψ) b c d e f g := by
  rw [acomm_cubic_cubic]
  simp only [map_add, map_sub, apply_ite (expectL Ψ), map_zero, expectL_cre_ann, expectL_quartic,
    tExp]

lemma star_cubic (b c d : Fin M) : star (cre b * ann d * ann c) = cre c * cre d * ann b := by
  rw [star_mul, star_mul, star_ann, star_ann, star_cre, mul_assoc]

/-- The bracket of `K_V`: the four `δ`-weighted terms of `⟨{[c_i, V], [c_j, V]†}⟩` for one
pair of matrix elements `V_{ab,cd}`, `V_{a'b',c'd'}`. -/
def kBracket (γ : Matrix (Fin M) (Fin M) ℂ) (Γ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j a b c d a' b' c' d' : Fin M) : ℂ :=
  (if i = a then (if j = a' then tExp γ Γ b c d c' d' b' else 0) -
      (if j = b' then tExp γ Γ b c d c' d' a' else 0) else 0) -
    (if i = b then (if j = a' then tExp γ Γ a c d c' d' b' else 0) -
      (if j = b' then tExp γ Γ a c d c' d' a' else 0) else 0)

/-- `K_V[γ, Γ]_ij = ⟨{[c_i, V], [c_j, V]†}⟩`, written out. -/
noncomputable def kV (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (γ : Matrix (Fin M) (Fin M) ℂ)
    (Γ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  of fun i j => (2⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ d, V (a, b) (c, d) * ((2⁻¹ : ℂ) *
    ∑ a', ∑ b', ∑ c', ∑ d', star (V (a', b') (c', d')) * kBracket γ Γ i j a b c d a' b' c' d')

lemma expectL_bracket (Ψ : Fock M) (i j a b c d a' b' c' d' : Fin M) :
    expectL Ψ (acomm ((if i = a then cre b * ann d * ann c else 0) -
        (if i = b then cre a * ann d * ann c else 0))
      ((if j = a' then cre c' * cre d' * ann b' else 0) -
        (if j = b' then cre c' * cre d' * ann a' else 0))) =
      kBracket (rdm1 Ψ) (rdm2 Ψ) i j a b c d a' b' c' d' := by
  simp only [acomm_sub_left, acomm_sub_right, acomm_ite_left, acomm_ite_right, map_sub,
    apply_ite (expectL Ψ), map_zero, expectL_acomm_cubic, kBracket]
  split_ifs <;> ring

/-- `⟨{[c_i, V], [c_j, V]†}⟩ = K_V[γ, Γ]_ij`. -/
theorem expectL_acomm_commV (Ψ : Fock M) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (i j : Fin M) :
    expectL Ψ (acomm (ann i * twoBody V - twoBody V * ann i)
      (star (ann j * twoBody V - twoBody V * ann j))) = kV V (rdm1 Ψ) (rdm2 Ψ) i j := by
  rw [comm_ann_twoBody, comm_ann_twoBody, star_smul, acomm_smul_left, acomm_smul_right,
    map_smul, map_smul]
  simp only [star_sum, star_smul, star_sub, apply_ite star, star_zero, star_cubic]
  simp only [acomm_sum_left]
  simp only [acomm_smul_left, acomm_sum_right, acomm_smul_right, map_sum, map_smul,
    expectL_bracket, smul_eq_mul, kV, of_apply]
  simp only [star_inv₀, star_ofNat, Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **D.2 (explicit form of `Σ₂`)**: for a normalized eigenstate of `h + V`,
`Σ₂ = M₂ - M₁² = K_V[γ, Γ] - Σ_HF[γ] Σ_HF[γ]†`: it depends only on `V`, `γ` and `Γ`. -/
theorem sigma2_eq_kV {h : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    moment2 (ham h V) Ψ - moment1 (ham h V) Ψ * moment1 (ham h V) Ψ =
      kV V (rdm1 Ψ) (rdm2 Ψ) - fockMat 0 V (rdm1 Ψ) * (fockMat 0 V (rdm1 Ψ))ᴴ := by
  set S := fockMat 0 V (rdm1 Ψ)
  set X : Fin M → FockOp M := fun i => ann i * twoBody V - twoBody V * ann i
  have hham : ham 0 V = twoBody V := by simp [ham, oneBody]
  have f1 : ∀ i l, expectL Ψ (acomm (X i) (cre l)) = S i l := by
    intro i l
    have := expect_anticomm_ham 0 V hn i l
    rw [hham] at this
    exact this
  have f2 : ∀ k j, expectL Ψ (acomm (ann k) (star (X j))) = star (S j k) := by
    intro k j
    rw [← star_cre, ← star_acomm, expectL_star, f1]
  have f3 : ∀ k l, expectL Ψ (acomm (ann k) (cre l)) = if k = l then 1 else 0 := by
    intro k l
    rw [acomm, ann_mul_cre_add]
    split_ifs
    · exact expectL_one hn
    · exact map_zero _
  have f4 : ∀ i j, expectL Ψ (acomm (X i) (star (X j))) = kV V (rdm1 Ψ) (rdm2 Ψ) i j :=
    fun i j => expectL_acomm_commV Ψ V i j
  rw [moment2_sub_sq hH hΨ hn]
  ext i j
  rw [of_apply, restOp_ham hn, restOp_ham hn]
  change expectL Ψ (acomm (X i - ∑ k, S i k • ann k) (star (X j - ∑ k, S j k • ann k))) = _
  simp only [star_sub, star_sum, star_smul, star_ann, acomm_sub_left, acomm_sub_right,
    acomm_sum_left, acomm_sum_right, acomm_smul_left, acomm_smul_right, map_sub, map_sum,
    map_smul, f1, f2, f3, f4, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
    conjTranspose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp

/-- **D.3 (the `1/z` term of the self-energy for fixed `V`)**: for an eigenstate of `h + V`,
`z (Σ(z) - Σ_HF[γ]) → K_V[γ, Γ] - Σ_HF[γ] Σ_HF[γ]†` along `z = iη`. A Green's function with a given
`V` must therefore have `Σ₂ = K_V[γ, Γ] - Σ_HF[γ] Σ_HF[γ]† ⪰ 0` for the `(γ, Γ)` of some state. -/
theorem tendsto_selfEnergy_second_kV {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hH : (ham h V).IsHermitian) {Ψ : Fock M}
    {E₀ : ℝ} (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) •
      (selfEnergy h (greenMat (ham h V) Ψ) (I * η) - (fockMat h V (rdm1 Ψ) - h))) atTop
      (𝓝 (kV V (rdm1 Ψ) (rdm2 Ψ) - fockMat 0 V (rdm1 Ψ) * (fockMat 0 V (rdm1 Ψ))ᴴ)) := by
  have hlim := tendsto_selfEnergy_second h V hH hΨ hn
  have hM2 : ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k =
      moment2 (ham h V) Ψ := by
    rw [sum_lehmannPole_sq_smul_weight_eq hH hΨ]
    ext i j
    simp only [moment2, of_apply, acomm, commAnn]
  have key : ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k -
      fockMat h V (rdm1 Ψ) * fockMat h V (rdm1 Ψ) =
      kV V (rdm1 Ψ) (rdm2 Ψ) - fockMat 0 V (rdm1 Ψ) * (fockMat 0 V (rdm1 Ψ))ᴴ := by
    rw [hM2, ← moment1_ham hn, sigma2_eq_kV hH hΨ hn]
  rw [← key]
  exact hlim

/-- **D.3 (`Σ₂` sees only `γ` and `Γ`)**: with `V` fixed, eigenstates of `h + V` and of `h' + V`
with the same one- and two-body density matrices have the same `Σ₂`, and it is positive
semidefinite. -/
theorem sigma2_eq_of_rdm {h h' : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hH : (ham h V).IsHermitian)
    (hH' : (ham h' V).IsHermitian) {Ψ Ψ' : Fock M} {E E' : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hΨ' : toFockCLM (ham h' V) Ψ' = (E' : ℂ) • Ψ') (hn' : ‖Ψ'‖ = 1)
    (h1 : rdm1 Ψ = rdm1 Ψ') (h2 : rdm2 Ψ = rdm2 Ψ') :
    moment2 (ham h V) Ψ - moment1 (ham h V) Ψ * moment1 (ham h V) Ψ =
      moment2 (ham h' V) Ψ' - moment1 (ham h' V) Ψ' * moment1 (ham h' V) Ψ' := by
  rw [sigma2_eq_kV hH hΨ hn, sigma2_eq_kV hH' hΨ' hn', h1, h2]

/-! ### Ensembles -/

lemma tExp_add (γ γ' : Matrix (Fin M) (Fin M) ℂ) (Γ Γ' : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (b c d e f g : Fin M) :
    tExp (γ + γ') (Γ + Γ') b c d e f g = tExp γ Γ b c d e f g + tExp γ' Γ' b c d e f g := by
  simp only [tExp, Matrix.add_apply]
  split_ifs <;> ring

lemma tExp_smul (w : ℂ) (γ : Matrix (Fin M) (Fin M) ℂ)
    (Γ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (b c d e f g : Fin M) :
    tExp (w • γ) (w • Γ) b c d e f g = w * tExp γ Γ b c d e f g := by
  simp only [tExp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma kBracket_add (γ γ' : Matrix (Fin M) (Fin M) ℂ)
    (Γ Γ' : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (i j a b c d a' b' c' d' : Fin M) :
    kBracket (γ + γ') (Γ + Γ') i j a b c d a' b' c' d' =
      kBracket γ Γ i j a b c d a' b' c' d' + kBracket γ' Γ' i j a b c d a' b' c' d' := by
  simp only [kBracket, tExp_add]
  split_ifs <;> ring

lemma kBracket_smul (w : ℂ) (γ : Matrix (Fin M) (Fin M) ℂ)
    (Γ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (i j a b c d a' b' c' d' : Fin M) :
    kBracket (w • γ) (w • Γ) i j a b c d a' b' c' d' =
      w * kBracket γ Γ i j a b c d a' b' c' d' := by
  simp only [kBracket, tExp_smul]
  split_ifs <;> ring

/-- `K_V` as a linear map of `(γ, Γ)`. -/
noncomputable def kVLin (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (Matrix (Fin M) (Fin M) ℂ × Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) →ₗ[ℂ]
      Matrix (Fin M) (Fin M) ℂ where
  toFun p := kV V p.1 p.2
  map_add' p q := by
    ext i j
    simp only [Prod.fst_add, Prod.snd_add, kV, of_apply, Matrix.add_apply, kBracket_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' w p := by
    ext i j
    simp only [Prod.smul_fst, Prod.smul_snd, kV, of_apply, Matrix.smul_apply, kBracket_smul,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    repeat' refine Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma kV_sum {ι : Type*} [Fintype ι] (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (w : ι → ℂ)
    (γ : ι → Matrix (Fin M) (Fin M) ℂ) (Γ : ι → Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    kV V (∑ k, w k • γ k) (∑ k, w k • Γ k) = ∑ k, w k • kV V (γ k) (Γ k) := by
  calc kV V (∑ k, w k • γ k) (∑ k, w k • Γ k) = kVLin V (∑ k, w k • (γ k, Γ k)) := by
        change kV V _ _ = kV V _ _
        congr 1 <;> simp [Prod.fst_sum, Prod.snd_sum]
    _ = ∑ k, w k • kVLin V (γ k, Γ k) := by rw [map_sum]; simp only [map_smul]
    _ = ∑ k, w k • kV V (γ k) (Γ k) := rfl

/-- **D.3 (ensembles)**: for an ensemble of normalized eigenstates of one `h + V` (Hermitian `h`),
`z (Σ(z) - Σ_HF[γ]) → K_V[γ, Γ] - Σ_HF[γ] Σ_HF[γ]†` along `z = iη`, with `γ`, `Γ` the ensemble
density matrices. -/
theorem tendsto_selfEnergy_second_kV_ens {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hh : h.IsHermitian)
    (hH : (ham h V).IsHermitian) {n : ℕ} {w : Fin n → ℝ} (hw1 : ∑ k, w k = 1) {Ψ : Fin n → Fock M}
    {E : Fin n → ℝ} (hΨ : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k)
    (hn : ∀ k, ‖Ψ k‖ = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) •
      (selfEnergy h (greenEns (ham h V) w Ψ) (I * η) - (fockMat h V (rdm1Ens w Ψ) - h))) atTop
      (𝓝 (kV V (rdm1Ens w Ψ) (rdm2Ens w Ψ) -
        fockMat 0 V (rdm1Ens w Ψ) * (fockMat 0 V (rdm1Ens w Ψ))ᴴ)) := by
  set ω : Fin n × (Finset (Fin M) ⊕ Finset (Fin M)) → ℝ := fun p => lehmannPole hH (E p.1) p.2
  set W : Fin n × (Finset (Fin M) ⊕ Finset (Fin M)) → Matrix (Fin M) (Fin M) ℂ :=
    fun p => (w p.1 : ℂ) • lehmannWeight hH (Ψ p.1) p.2
  have hlim := tendsto_lehmann_inv_second (ω := ω) (W := W) (sum_ens_weight hH hw1 hn)
  -- the moments of the ensemble
  set S : Fin n → Matrix (Fin M) (Fin M) ℂ := fun k => fockMat 0 V (rdm1 (Ψ k))
  have hw1' : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]
  have hS : ∑ k, (w k : ℂ) • S k = fockMat 0 V (rdm1Ens w Ψ) := sum_smul_fockMat 0 V hw1 _
  have hSH : ∀ k, (S k).IsHermitian := by
    intro k
    have hm := moment1_isHermitian hH (hΨ k)
    rw [moment1_ham (hn k), fockMat_eq_add] at hm
    have : S k = (h + S k) - h := by abel
    rw [this]
    exact hm.sub hh
  have hM1 : ∑ p, (ω p : ℂ) • W p = fockMat h V (rdm1Ens w Ψ) := by
    rw [rdm1Ens, ← sum_smul_fockMat h V hw1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_lehmannPole_smul_weight h V hH (hΨ k) (hn k), Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  have hM2k : ∀ k, ∑ l, ((lehmannPole hH (E k) l : ℝ) : ℂ) ^ 2 • lehmannWeight hH (Ψ k) l =
      kV V (rdm1 (Ψ k)) (rdm2 (Ψ k)) + (h * h + h * S k + S k * h) := by
    intro k
    have h2 := sigma2_eq_kV hH (hΨ k) (hn k)
    rw [moment1_ham (hn k), fockMat_eq_add, (hSH k).eq] at h2
    have hM2 : ∑ l, ((lehmannPole hH (E k) l : ℝ) : ℂ) ^ 2 • lehmannWeight hH (Ψ k) l =
        moment2 (ham h V) (Ψ k) := by
      rw [sum_lehmannPole_sq_smul_weight_eq hH (hΨ k)]
      ext i j
      simp only [moment2, of_apply, acomm, commAnn]
    rw [hM2, eq_add_of_sub_eq h2]
    noncomm_ring
  have hM2 : ∑ p, ((ω p : ℂ) ^ 2) • W p = kV V (rdm1Ens w Ψ) (rdm2Ens w Ψ) +
      (h * h + h * fockMat 0 V (rdm1Ens w Ψ) + fockMat 0 V (rdm1Ens w Ψ) * h) := by
    rw [Fintype.sum_prod_type]
    have : ∀ k, ∑ l, ((ω (k, l) : ℂ) ^ 2) • W (k, l) = (w k : ℂ) •
        (kV V (rdm1 (Ψ k)) (rdm2 (Ψ k)) + (h * h + h * S k + S k * h)) := by
      intro k
      rw [← hM2k k, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
    simp only [this]
    rw [← hS, rdm1Ens, rdm2Ens, kV_sum]
    simp only [smul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    rw [← Finset.sum_smul, hw1', one_smul]
  have hSbar : (fockMat 0 V (rdm1Ens w Ψ)).IsHermitian := by
    rw [← hS, IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_smul, (hSH k).eq, Complex.star_def, Complex.conj_ofReal]
  rw [hM1, hM2] at hlim
  have key : kV V (rdm1Ens w Ψ) (rdm2Ens w Ψ) +
      (h * h + h * fockMat 0 V (rdm1Ens w Ψ) + fockMat 0 V (rdm1Ens w Ψ) * h) -
      fockMat h V (rdm1Ens w Ψ) * fockMat h V (rdm1Ens w Ψ) =
      kV V (rdm1Ens w Ψ) (rdm2Ens w Ψ) -
        fockMat 0 V (rdm1Ens w Ψ) * (fockMat 0 V (rdm1Ens w Ψ))ᴴ := by
    rw [fockMat_eq_add h V (rdm1Ens w Ψ), hSbar.eq]
    noncomm_ring
  rw [key] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [selfEnergy, greenEns_eq_lehmann hH hΨ (by simpa using hη), ← hM1]
  congr 1
  abel

/-- The second self-energy coefficient is positive semidefinite for any probability
mixture of normalized eigenstates. The correction to the mean of the pure-state
coefficients is the matrix variance of the static self-energy. -/
theorem posSemidef_sigma2_ens {h : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hH : (ham h V).IsHermitian)
    {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {Ψ : Fin n → Fock M} {E : Fin n → ℝ}
    (he : ∀ k, toFockCLM (ham h V) (Ψ k) = (E k : ℂ) • Ψ k) (hn : ∀ k, ‖Ψ k‖ = 1) :
    (kV V (rdm1Ens w Ψ) (rdm2Ens w Ψ) -
      fockMat 0 V (rdm1Ens w Ψ) * (fockMat 0 V (rdm1Ens w Ψ))ᴴ).PosSemidef := by
  let S k := fockMat 0 V (rdm1 (Ψ k))
  let B := fockMat 0 V (rdm1Ens w Ψ)
  let K k := kV V (rdm1 (Ψ k)) (rdm2 (Ψ k))
  have hs : ∑ k, (w k : ℂ) • S k = B := sum_smul_fockMat 0 V hw1 _
  have hs' := congrArg Matrix.conjTranspose hs
  simp only [conjTranspose_sum, conjTranspose_smul, Complex.star_def, conj_ofReal] at hs'
  have h1 : ∑ k, (w k : ℂ) = 1 := by rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]
  have hk k : (K k - S k * (S k)ᴴ).PosSemidef := by
    have H := posSemidef_sigma2 hH (he k) (hn k)
    rwa [sigma2_eq_kV hH (he k) (hn k)] at H
  have aux k : K k - S k * (S k)ᴴ + (S k - B) * (S k - B)ᴴ =
      K k - S k * Bᴴ - B * (S k)ᴴ + B * Bᴴ := by rw [conjTranspose_sub]; noncomm_ring
  have H := Matrix.posSemidef_sum Finset.univ (fun k _ =>
    ((hk k).add (posSemidef_self_mul_conjTranspose (S k - B))).smul
      (show 0 ≤ (w k : ℂ) by exact_mod_cast hw k))
  simp only [aux, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at H
  rw [← Finset.sum_smul, h1, one_smul] at H
  have hleft : ∑ k, (w k : ℂ) • (S k * Bᴴ) = B * Bᴴ := by rw [← hs]; simp [Finset.sum_mul]
  have hright : ∑ k, (w k : ℂ) • (B * (S k)ᴴ) = B * Bᴴ := by
    conv_rhs => rhs; rw [← hs']
    rw [Finset.mul_sum]
    simp only [Matrix.mul_smul]
  rw [hleft, hright, sub_add_cancel] at H
  simpa only [rdm1Ens, rdm2Ens, kV_sum, K, B] using H

end QM.Green
