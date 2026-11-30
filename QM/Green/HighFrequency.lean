/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.SelfEnergy
import QM.ManyBody.HartreeFockAufbau

/-!
# The high-frequency limit of the self-energy

The first moment of the spectral weights of an eigenstate is
`Σ_k ω_k W_k = ⟨Ψ| {[c_i, H], c_j†} |Ψ⟩`. For
`H = Σ h_ij c_i† c_j + ½ Σ V_{ij,kl} c_i† c_j† c_l c_k` the anticommutator is a one-body operator,
and its expectation value is exactly the Fock matrix `F(γ) = h + Σ_HF[γ]` of the one-body density
matrix of the state (no factorization is involved).
Since `G(z) = 1/z + M₁/z² + O(z⁻³)`, the self-energy tends to `M₁ - h = Σ_HF[γ]` as `z → i∞`.

## Main results

* `acomm X Y = XY + YX` and its algebra.
* `ann_mul_quartic`, `anticomm_cubic`, `anticomm_comm_ham`: the anticommutator algebra;
  `{[c_i, H], c_j†}` is a one-body operator.
* `expect_anticomm_ham`: `⟨Ψ| {[c_i, H], c_j†} |Ψ⟩ = F(γ)_ij`.
* `sum_lehmannPole_smul_weight_eq`: `Σ_k ω_k W_k = ⟨Ψ| {[c_i, H], c_j†} |Ψ⟩` for an eigenstate.
* `sum_lehmannPole_smul_weight` (**S3, first moment**): `Σ_k ω_k W_k = F(γ)` for `H = h + V`.
* `tendsto_lehmann_inv`: `z - G(z)⁻¹ → Σ_k ω_k W_k` along `z = iη`.
* `tendsto_selfEnergy` (**S3, high-frequency limit**): `Σ(iη) → F(γ) - h` as `η → ∞`.
* `sum_lehmannPole_sq_smul_weight_eq` (**S4, second moment**):
  `Σ_k ω_k² W_k = ⟨Ψ| {[[c_i, H], H], c_j†} |Ψ⟩`.
* `tendsto_lehmann_inv_second`, `tendsto_selfEnergy_second` (**S4**): `Σ(z) = Σ_HF + Σ₂/z + o(1/z)`
  with `Σ₂ = M₂ - M₁²`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

variable {M : ℕ}

/-! ### Anticommutator algebra -/

/-- The anticommutator `{X, Y} = XY + YX`. -/
def acomm (X Y : FockOp M) : FockOp M := X * Y + Y * X

lemma acomm_sub_left (X Y Z : FockOp M) : acomm (X - Y) Z = acomm X Z - acomm Y Z := by
  simp only [acomm]; noncomm_ring

lemma acomm_sub_right (X Y Z : FockOp M) : acomm X (Y - Z) = acomm X Y - acomm X Z := by
  simp only [acomm]; noncomm_ring

lemma acomm_smul_left (c : ℂ) (X Z : FockOp M) : acomm (c • X) Z = c • acomm X Z := by
  simp only [acomm, smul_mul_assoc, mul_smul_comm, smul_add]

lemma acomm_smul_right (c : ℂ) (X Z : FockOp M) : acomm X (c • Z) = c • acomm X Z := by
  simp only [acomm, smul_mul_assoc, mul_smul_comm, smul_add]

lemma acomm_sum_left {ι : Type*} (s : Finset ι) (f : ι → FockOp M) (Z : FockOp M) :
    acomm (∑ k ∈ s, f k) Z = ∑ k ∈ s, acomm (f k) Z := by
  simp only [acomm, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

lemma acomm_sum_right {ι : Type*} (s : Finset ι) (X : FockOp M) (f : ι → FockOp M) :
    acomm X (∑ k ∈ s, f k) = ∑ k ∈ s, acomm X (f k) := by
  simp only [acomm, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

lemma star_acomm (X Y : FockOp M) : star (acomm X Y) = acomm (star Y) (star X) := by
  simp only [acomm, star_add, star_mul]

lemma acomm_ite_left (p : Prop) [Decidable p] (X Y : FockOp M) :
    acomm (if p then X else 0) Y = if p then acomm X Y else 0 := by
  split_ifs <;> simp [acomm]

lemma acomm_ite_right (p : Prop) [Decidable p] (X Y : FockOp M) :
    acomm X (if p then Y else 0) = if p then acomm X Y else 0 := by
  split_ifs <;> simp [acomm]

/-- `c_i (c_a† c_b† c_d c_c) = δ_ia c_b† c_d c_c - δ_ib c_a† c_d c_c + (c_a† c_b† c_d c_c) c_i`. -/
lemma ann_mul_quartic (i a b c d : Fin M) :
    ann i * (cre a * cre b * ann d * ann c) =
      (if i = a then cre b * ann d * ann c else 0) -
        (if i = b then cre a * ann d * ann c else 0) +
        cre a * cre b * ann d * ann c * ann i := by
  have e1 : ann i * cre a * cre b = (if i = a then cre b else 0) -
      (if i = b then cre a else 0) + cre a * cre b * ann i := by
    rw [ann_mul_cre_eq, sub_mul, mul_assoc (cre a), ann_mul_cre_eq, mul_sub, ← mul_assoc]
    split_ifs <;> simp <;> abel
  have e2 := ann_mul_ann_mul_ann (M := M) i d c
  calc ann i * (cre a * cre b * ann d * ann c)
      = (ann i * cre a * cre b) * ann d * ann c := by simp only [mul_assoc]
    _ = _ := by
      rw [e1]
      simp only [add_mul, sub_mul, mul_assoc]
      rw [← mul_assoc (ann i) (ann d) (ann c), e2]
      split_ifs <;> simp [mul_assoc]

/-- `{c_b† c_d c_c, c_j†} = δ_cj c_b† c_d - δ_dj c_b† c_c`. -/
lemma anticomm_cubic (b c d j : Fin M) :
    cre b * ann d * ann c * cre j + cre j * (cre b * ann d * ann c) =
      (if c = j then cre b * ann d else 0) - (if d = j then cre b * ann c else 0) := by
  have e1 : ann d * ann c * cre j = (if c = j then ann d else 0) -
      (if d = j then ann c else 0) + cre j * ann d * ann c := by
    rw [mul_assoc, ann_mul_cre_eq, mul_sub, ← mul_assoc, ann_mul_cre_eq, sub_mul, mul_assoc]
    split_ifs <;> simp <;> abel
  have e2 : cre j * cre b = -(cre b * cre j) := cre_mul_cre_eq j b
  calc cre b * ann d * ann c * cre j + cre j * (cre b * ann d * ann c)
      = cre b * (ann d * ann c * cre j) + (cre j * cre b) * ann d * ann c := by
        simp only [mul_assoc]
    _ = _ := by
      rw [e1, e2]
      split_ifs <;> simp [mul_add, mul_sub, mul_assoc]

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- `[c_i, Σ h_ab c_a† c_b] = Σ_l h_il c_l`. -/
lemma comm_ann_oneBody (i : Fin M) :
    ann i * oneBody h - oneBody h * ann i = ∑ l, h i l • ann l := by
  rw [ann_mul_oneBody]; abel

/-- `[c_i, V̂] = ½ Σ V_{ab,cd} (δ_ia c_b† c_d c_c - δ_ib c_a† c_d c_c)`. -/
lemma comm_ann_twoBody (i : Fin M) :
    ann i * twoBody V - twoBody V * ann i =
      (2⁻¹ : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, V (a, b) (c, d) •
        ((if i = a then cre b * ann d * ann c else 0) -
          (if i = b then cre a * ann d * ann c else 0)) := by
  simp only [twoBody, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ann_mul_quartic, smul_add, Finset.sum_add_distrib]
  rw [add_sub_cancel_right]

/-- **The anticommutator of the commutator**: `{[c_i, H], c_j†}` is a one-body operator,
`h_ij + ½ Σ V_{ab,cd} (δ_ia (δ_cj c_b† c_d - δ_dj c_b† c_c)`
`- δ_ib (δ_cj c_a† c_d - δ_dj c_a† c_c))`. -/
lemma anticomm_comm_ham (i j : Fin M) :
    (ann i * ham h V - ham h V * ann i) * cre j + cre j * (ann i * ham h V - ham h V * ann i) =
      h i j • (1 : FockOp M) + (2⁻¹ : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, V (a, b) (c, d) •
        ((if i = a then (if c = j then cre b * ann d else 0) -
            (if d = j then cre b * ann c else 0) else 0) -
          (if i = b then (if c = j then cre a * ann d else 0) -
            (if d = j then cre a * ann c else 0) else 0)) := by
  have hsplit : ann i * ham h V - ham h V * ann i =
      (ann i * oneBody h - oneBody h * ann i) + (ann i * twoBody V - twoBody V * ann i) := by
    rw [ham, mul_add, add_mul]; abel
  rw [hsplit, comm_ann_oneBody, comm_ann_twoBody, add_mul, mul_add]
  have h1 : (∑ l, h i l • ann l) * cre j + cre j * ∑ l, h i l • ann l = h i j • (1 : FockOp M) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, ann_mul_cre_add, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∀ a b c d : Fin M,
      ((if i = a then cre b * ann d * ann c else 0) -
          (if i = b then cre a * ann d * ann c else 0)) * cre j +
        cre j * ((if i = a then cre b * ann d * ann c else 0) -
            (if i = b then cre a * ann d * ann c else 0)) =
        (if i = a then (if c = j then cre b * ann d else 0) -
            (if d = j then cre b * ann c else 0) else 0) -
          (if i = b then (if c = j then cre a * ann d else 0) -
            (if d = j then cre a * ann c else 0) else 0) := by
    intro a b c d
    change acomm _ _ = _
    rw [acomm_sub_left, acomm_ite_left, acomm_ite_left, acomm, acomm, anticomm_cubic,
      anticomm_cubic]
  rw [add_add_add_comm, h1]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, ← smul_add,
    ← Finset.sum_add_distrib, h2]

/-- The expectation value `X ↦ ⟨Ψ, X Ψ⟩` as a linear map. -/
noncomputable def expectL (Ψ : Fock M) : FockOp M →ₗ[ℂ] ℂ where
  toFun X := inner ℂ Ψ (toFockCLM X Ψ)
  map_add' X Y := by rw [map_add, _root_.add_apply, inner_add_right]
  map_smul' c X := by rw [map_smul, _root_.smul_apply, inner_smul_right]; rfl

lemma expectL_apply (Ψ : Fock M) (X : FockOp M) :
    expectL Ψ X = inner ℂ Ψ (toFockCLM X Ψ) := rfl

lemma expectL_cre_ann (Ψ : Fock M) (b d : Fin M) : expectL Ψ (cre b * ann d) = rdm1 Ψ b d := by
  rw [expectL_apply, map_mul, rdm1]; rfl

/-- **The expectation of `{[c_i, H], c_j†}` is the Fock matrix** of the exact one-body density
matrix: `⟨Ψ| {[c_i, H], c_j†} |Ψ⟩ = F(γ)_ij` for a normalized `Ψ`. -/
theorem expect_anticomm_ham {Ψ : Fock M} (hΨ : ‖Ψ‖ = 1) (i j : Fin M) :
    expectL Ψ ((ann i * ham h V - ham h V * ann i) * cre j +
        cre j * (ann i * ham h V - ham h V * ann i)) = fockMat h V (rdm1 Ψ) i j := by
  have h1 : expectL Ψ 1 = 1 := by
    rw [expectL_apply, map_one, _root_.one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΨ]; simp
  rw [anticomm_comm_ham, map_add, map_smul, map_smul, h1, map_sum]
  simp only [map_sum, map_smul, map_sub, apply_ite (expectL Ψ), map_zero, expectL_cre_ann,
    smul_eq_mul, mul_one, fockMat, of_apply]
  congr 1
  congr 1
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, add_mul, sub_mul,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-! ### The first moment of the spectral weights -/

section Moment

variable {H : FockOp M} (hH : H.IsHermitian)
include hH

/-- `Σ_n ⟨a, φ_n⟩ ⟨φ_n, b⟩ E_n = ⟨a, H b⟩` over an eigenbasis of `H`. -/
lemma sum_inner_mul_inner_eigen (a b : Fock M) :
    ∑ n, inner ℂ a (hH.eigenvectorBasis n) * inner ℂ (hH.eigenvectorBasis n) b *
      ((hH.eigenvalues n : ℝ) : ℂ) = inner ℂ a (toFockCLM H b) := by
  conv_rhs => rw [← hH.eigenvectorBasis.sum_repr' b]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, toFockCLM_eigenvectorBasis hH n, smul_smul, inner_smul_right]
  ring

lemma inner_H_of_eigen {Ψ : Fock M} {E₀ : ℝ} (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) (w : Fock M) :
    inner ℂ Ψ (toFockCLM H w) = E₀ * inner ℂ Ψ w := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (toFockCLM_isSelfAdjoint hH).star_eq, hΨ, inner_smul_left, Complex.conj_ofReal]

/-- **The first moment in terms of a commutator**: for an eigenstate,
`Σ_k ω_k W_k = ⟨Ψ| {[c_i, H], c_j†} |Ψ⟩`. -/
theorem sum_lehmannPole_smul_weight_eq {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) :
    ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) • lehmannWeight hH Ψ k = Matrix.of fun i j =>
      expectL Ψ ((ann i * H - H * ann i) * cre j + cre j * (ann i * H - H * ann i)) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_sum_type, of_apply, expectL_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [lehmannPole, lehmannWeight]
  have hp : ∑ n, ((hH.eigenvalues n - E₀ : ℝ) : ℂ) * (inner ℂ Ψ (annOp i (hH.eigenvectorBasis n)) *
      inner ℂ (hH.eigenvectorBasis n) (creOp j Ψ)) =
      inner ℂ (creOp i Ψ) (toFockCLM H (creOp j Ψ)) - E₀ * inner ℂ (creOp i Ψ) (creOp j Ψ) := by
    rw [← sum_inner_mul_inner_eigen hH, ← hH.eigenvectorBasis.sum_inner_mul_inner, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_annOp]; push_cast; ring
  have hm : ∑ m, ((E₀ - hH.eigenvalues m : ℝ) : ℂ) * (inner ℂ Ψ (creOp j (hH.eigenvectorBasis m)) *
      inner ℂ (hH.eigenvectorBasis m) (annOp i Ψ)) =
      E₀ * inner ℂ (annOp j Ψ) (annOp i Ψ) - inner ℂ (annOp j Ψ) (toFockCLM H (annOp i Ψ)) := by
    rw [← sum_inner_mul_inner_eigen hH, ← hH.eigenvectorBasis.sum_inner_mul_inner, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_creOp]; push_cast; ring
  rw [hp, hm]
  simp only [map_add, map_mul, map_sub, _root_.add_apply, _root_.sub_apply, mul_apply_eq_comp,
    inner_add_right, inner_sub_right]
  change _ = inner ℂ Ψ (annOp i (toFockCLM H (creOp j Ψ))) -
      inner ℂ Ψ (toFockCLM H (annOp i (creOp j Ψ))) +
      (inner ℂ Ψ (creOp j (annOp i (toFockCLM H Ψ))) -
        inner ℂ Ψ (creOp j (toFockCLM H (annOp i Ψ))))
  simp only [inner_annOp i Ψ, inner_creOp j Ψ, inner_H_of_eigen hH hΨ, hΨ, map_smul,
    inner_smul_right]

end Moment

/-- **S3 (first moment)**: for `H = h + V` and a normalized eigenstate,
`Σ_k ω_k W_k = F(γ) = h + Σ_HF[γ]`, the Fock matrix of the exact one-body density matrix. -/
theorem sum_lehmannPole_smul_weight (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) • lehmannWeight hH Ψ k = fockMat h V (rdm1 Ψ) := by
  rw [sum_lehmannPole_smul_weight_eq hH hΨ]
  ext i j
  rw [of_apply, expect_anticomm_ham h V hn i j]

/-! ### The high-frequency limit -/

open Filter Topology

lemma tendsto_inv_I_mul_sub (ω : ℝ) :
    Tendsto (fun η : ℝ => ((I * η : ℂ) - ω)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨2 / ε, fun η hη => ?_⟩
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hnorm : η ≤ ‖(I * η : ℂ) - ω‖ := by
    have := Complex.abs_im_le_norm ((I * η : ℂ) - ω)
    simpa [abs_of_pos hη0] using this
  rw [dist_zero_right, norm_inv]
  calc ‖(I * η : ℂ) - ω‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη0 hnorm
    _ ≤ (2 / ε)⁻¹ := inv_anti₀ (by positivity) hη
    _ < ε := by rw [inv_div]; linarith

lemma tendsto_I_mul_div (ω : ℝ) :
    Tendsto (fun η : ℝ => (I * η : ℂ) * ((I * η : ℂ) - ω)⁻¹) atTop (𝓝 1) := by
  have h := ((tendsto_inv_I_mul_sub ω).const_mul (ω : ℂ)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hne : (I * η : ℂ) - ω ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  field_simp
  ring

lemma tendsto_I_mul_mul_div (ω : ℝ) :
    Tendsto (fun η : ℝ => (I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω)⁻¹ - 1)) atTop
      (𝓝 (ω : ℂ)) := by
  have h := (tendsto_I_mul_div ω).const_mul (ω : ℂ)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hne : (I * η : ℂ) - ω ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  field_simp
  ring

/-- The matrix inverse is continuous at `1`: if `A → 1` then `A⁻¹ → 1`. -/
lemma tendsto_inv_of_tendsto_one {α : Type*} {l : Filter α} {A : α → Matrix (Fin M) (Fin M) ℂ}
    (hA : Tendsto A l (𝓝 1)) : Tendsto (fun x => (A x)⁻¹) l (𝓝 1) := by
  have hdet : Tendsto (fun x => (A x).det) l (𝓝 1) := by
    have := ((continuous_id.matrix_det).tendsto 1).comp hA
    simpa [Function.comp_def] using this
  have hadj : Tendsto (fun x => (A x).adjugate) l (𝓝 1) := by
    have := ((continuous_id.matrix_adjugate).tendsto 1).comp hA
    simpa [Function.comp_def] using this
  have h := (hdet.inv₀ one_ne_zero).smul hadj
  rw [inv_one, one_smul] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  show _ = (A x)⁻¹
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- If `A → 1`, then eventually `det A ≠ 0`. -/
lemma eventually_det_ne_zero {α : Type*} {l : Filter α} {A : α → Matrix (Fin M) (Fin M) ℂ}
    (hA : Tendsto A l (𝓝 1)) : ∀ᶠ x in l, (A x).det ≠ 0 := by
  have hdet : Tendsto (fun x => (A x).det) l (𝓝 1) := by
    have := ((continuous_id.matrix_det).tendsto 1).comp hA
    simpa [Function.comp_def] using this
  exact hdet.eventually (isOpen_ne.mem_nhds one_ne_zero)

/-- **The high-frequency expansion of a Lehmann sum**: with `G(z) = Σ_k W_k / (z - ω_k)` and
`Σ_k W_k = 1`, `z - G(z)⁻¹ → Σ_k ω_k W_k` as `z = iη`, `η → ∞`. -/
theorem tendsto_lehmann_inv {ι : Type*} [Fintype ι] {W : ι → Matrix (Fin M) (Fin M) ℂ}
    {ω : ι → ℝ} (hsum : ∑ k, W k = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k)⁻¹) atTop (𝓝 (∑ k, (ω k : ℂ) • W k)) := by
  set A : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η =>
    ∑ k, ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹) • W k
  set B : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η =>
    ∑ k, ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹ - 1)) • W k
  have hA : Tendsto A atTop (𝓝 1) := by
    rw [← hsum]
    refine tendsto_finsetSum _ fun k _ => ?_
    simpa using (tendsto_I_mul_div (ω k)).smul_const (W k)
  have hB : Tendsto B atTop (𝓝 (∑ k, (ω k : ℂ) • W k)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_I_mul_mul_div (ω k)).smul_const (W k)
  have hAinv := tendsto_inv_of_tendsto_one hA
  have hprod := hAinv.mul hB
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_det_ne_zero hA, eventually_gt_atTop 0] with η hd hη
  have hz : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
  have hAdet : IsUnit (A η).det := isUnit_iff_ne_zero.mpr hd
  have hAG : A η = (I * η : ℂ) • ∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k := by
    simp only [A, Finset.smul_sum, smul_smul]
  have hBA : B η = (I * η : ℂ) • (A η - 1) := by
    simp only [B, A, ← hsum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by module
  have hGinv : (∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k)⁻¹ = (I * η : ℂ) • (A η)⁻¹ := by
    have hG : ∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k = (I * η : ℂ)⁻¹ • A η := by
      rw [hAG, smul_smul, inv_mul_cancel₀ hz, one_smul]
    have := invertibleOfNonzero (inv_ne_zero hz)
    rw [hG, Matrix.inv_smul (A := A η) ((I * η : ℂ)⁻¹) hAdet, invOf_eq_inv, inv_inv]
  rw [hGinv, hBA, mul_smul_comm, mul_sub, mul_one, nonsing_inv_mul _ hAdet, smul_sub]

/-- **S3 (high-frequency limit of the self-energy)**: for `H = h + V` and a normalized eigenstate,
`Σ(iη) → F(γ) - h = Σ_HF[γ]` as `η → ∞`: the static limit of the exact self-energy is the
Hartree–Fock self-energy of the exact one-body density matrix. -/
theorem tendsto_selfEnergy (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    Tendsto (fun η : ℝ => selfEnergy h (greenMat (ham h V) Ψ) (I * η)) atTop
      (𝓝 (fockMat h V (rdm1 Ψ) - h)) := by
  have hlim := (tendsto_lehmann_inv (ω := lehmannPole hH E₀) (sum_lehmannWeight hH hn)).sub_const h
  rw [sum_lehmannPole_smul_weight h V hH hΨ hn] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [selfEnergy, greenMat_eq_lehmann hH hΨ (by simpa using hη)]
  abel

/-! ### The second moment and the next order of the expansion (S4) -/

section SecondMoment

variable {H : FockOp M} (hH : H.IsHermitian)
include hH

/-- `Σ_n ⟨a, φ_n⟩ ⟨φ_n, b⟩ E_n² = ⟨a, H² b⟩` over an eigenbasis of `H`. -/
lemma sum_inner_mul_inner_eigen_sq (a b : Fock M) :
    ∑ n, inner ℂ a (hH.eigenvectorBasis n) * inner ℂ (hH.eigenvectorBasis n) b *
      ((hH.eigenvalues n : ℝ) : ℂ) ^ 2 = inner ℂ a (toFockCLM H (toFockCLM H b)) := by
  conv_rhs => rw [← hH.eigenvectorBasis.sum_repr' b]
  rw [map_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_smul, toFockCLM_eigenvectorBasis hH n, map_smul,
    toFockCLM_eigenvectorBasis hH n, smul_smul, smul_smul, inner_smul_right]
  ring

/-- **S4 (second moment)**: for an eigenstate, `Σ_k ω_k² W_k = ⟨Ψ| {[[c_i, H], H], c_j†} |Ψ⟩`. -/
theorem sum_lehmannPole_sq_smul_weight_eq {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) :
    ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k = Matrix.of fun i j =>
      expectL Ψ (((ann i * H - H * ann i) * H - H * (ann i * H - H * ann i)) * cre j +
        cre j * ((ann i * H - H * ann i) * H - H * (ann i * H - H * ann i))) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_sum_type, of_apply, expectL_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [lehmannPole, lehmannWeight]
  have hp : ∑ n, ((hH.eigenvalues n - E₀ : ℝ) : ℂ) ^ 2 *
      (inner ℂ Ψ (annOp i (hH.eigenvectorBasis n)) * inner ℂ (hH.eigenvectorBasis n) (creOp j Ψ)) =
      inner ℂ (creOp i Ψ) (toFockCLM H (toFockCLM H (creOp j Ψ))) -
        2 * E₀ * inner ℂ (creOp i Ψ) (toFockCLM H (creOp j Ψ)) +
        E₀ ^ 2 * inner ℂ (creOp i Ψ) (creOp j Ψ) := by
    rw [← sum_inner_mul_inner_eigen_sq hH, ← sum_inner_mul_inner_eigen hH,
      ← hH.eigenvectorBasis.sum_inner_mul_inner, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_annOp]; push_cast; ring
  have hm : ∑ m, ((E₀ - hH.eigenvalues m : ℝ) : ℂ) ^ 2 *
      (inner ℂ Ψ (creOp j (hH.eigenvectorBasis m)) * inner ℂ (hH.eigenvectorBasis m) (annOp i Ψ)) =
      E₀ ^ 2 * inner ℂ (annOp j Ψ) (annOp i Ψ) -
        2 * E₀ * inner ℂ (annOp j Ψ) (toFockCLM H (annOp i Ψ)) +
        inner ℂ (annOp j Ψ) (toFockCLM H (toFockCLM H (annOp i Ψ))) := by
    rw [← sum_inner_mul_inner_eigen_sq hH, ← sum_inner_mul_inner_eigen hH,
      ← hH.eigenvectorBasis.sum_inner_mul_inner, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_creOp]; push_cast; ring
  rw [hp, hm]
  have ha : toFockCLM (ann i) = annOp i := rfl
  have hc : toFockCLM (cre j) = creOp j := rfl
  simp only [map_add, map_mul, map_sub, _root_.add_apply, _root_.sub_apply, mul_apply_eq_comp,
    inner_add_right, inner_sub_right, ha, hc]
  simp only [inner_annOp i Ψ, inner_creOp j Ψ, inner_H_of_eigen hH hΨ, hΨ, map_smul,
    inner_smul_right]
  ring

end SecondMoment

lemma tendsto_I_mul_cube_div (ω : ℝ) :
    Tendsto (fun η : ℝ => (I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω)⁻¹ - 1) -
      ω)) atTop (𝓝 ((ω : ℂ) ^ 2)) := by
  have h := (tendsto_I_mul_div ω).const_mul ((ω : ℂ) ^ 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hne : (I * η : ℂ) - ω ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  field_simp
  ring

/-- **The next order of the high-frequency expansion**: with `M₁ = Σ_k ω_k W_k` and
`M₂ = Σ_k ω_k² W_k`, `z (z - G(z)⁻¹ - M₁) → M₂ - M₁²` along `z = iη`. -/
theorem tendsto_lehmann_inv_second {ι : Type*} [Fintype ι] {W : ι → Matrix (Fin M) (Fin M) ℂ}
    {ω : ι → ℝ} (hsum : ∑ k, W k = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) • ((I * η : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      (∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k)⁻¹ - ∑ k, (ω k : ℂ) • W k)) atTop
      (𝓝 (∑ k, ((ω k : ℂ) ^ 2) • W k - (∑ k, (ω k : ℂ) • W k) * ∑ k, (ω k : ℂ) • W k)) := by
  set M₁ := ∑ k, (ω k : ℂ) • W k
  set A : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η =>
    ∑ k, ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹) • W k
  set B : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η =>
    ∑ k, ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹ - 1)) • W k
  set C : ℝ → Matrix (Fin M) (Fin M) ℂ := fun η =>
    ∑ k, ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) * ((I * η : ℂ) - ω k)⁻¹ - 1) - ω k)) • W k
  have hA : Tendsto A atTop (𝓝 1) := by
    rw [← hsum]
    refine tendsto_finsetSum _ fun k _ => ?_
    simpa using (tendsto_I_mul_div (ω k)).smul_const (W k)
  have hB : Tendsto B atTop (𝓝 M₁) :=
    tendsto_finsetSum _ fun k _ => (tendsto_I_mul_mul_div (ω k)).smul_const (W k)
  have hC : Tendsto C atTop (𝓝 (∑ k, ((ω k : ℂ) ^ 2) • W k)) :=
    tendsto_finsetSum _ fun k _ => (tendsto_I_mul_cube_div (ω k)).smul_const (W k)
  have hAinv := tendsto_inv_of_tendsto_one hA
  have hlim := hAinv.mul (hC.sub (hB.mul_const M₁))
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_det_ne_zero hA, eventually_gt_atTop 0] with η hd hη
  have hz : (I * η : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hη.ne')
  have hAdet : IsUnit (A η).det := isUnit_iff_ne_zero.mpr hd
  have hAG : ∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k = (I * η : ℂ)⁻¹ • A η := by
    simp only [A, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hBA : B η = (I * η : ℂ) • (A η - 1) := by
    simp only [B, A, ← hsum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by module
  have hCB : C η = (I * η : ℂ) • (B η - M₁) := by
    simp only [C, B, M₁, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by module
  have hGinv : (∑ k, ((I * η : ℂ) - ω k)⁻¹ • W k)⁻¹ = (I * η : ℂ) • (A η)⁻¹ := by
    have := invertibleOfNonzero (inv_ne_zero hz)
    rw [hAG, Matrix.inv_smul (A := A η) ((I * η : ℂ)⁻¹) hAdet, invOf_eq_inv, inv_inv]
  have hAA : (A η)⁻¹ * A η = 1 := nonsing_inv_mul _ hAdet
  rw [hGinv, hCB, hBA]
  simp only [smul_sub, mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, mul_one, hAA,
    smul_smul, ← mul_assoc]
  module

/-- **S4 (the next order of the self-energy)**: for `H = h + V` and a normalized eigenstate,
`z (Σ(z) - Σ_HF[γ]) → M₂ - F(γ)²` along `z = iη`, where `M₂ = Σ_k ω_k² W_k` is the second moment
(`sum_lehmannPole_sq_smul_weight_eq`). So `Σ(z) = Σ_HF + Σ₂/z + o(1/z)` with `Σ₂ = M₂ - M₁²`. -/
theorem tendsto_selfEnergy_second (hH : (ham h V).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1) :
    Tendsto (fun η : ℝ => (I * η : ℂ) •
      (selfEnergy h (greenMat (ham h V) Ψ) (I * η) - (fockMat h V (rdm1 Ψ) - h))) atTop
      (𝓝 (∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k -
        fockMat h V (rdm1 Ψ) * fockMat h V (rdm1 Ψ))) := by
  have hlim := tendsto_lehmann_inv_second (ω := lehmannPole hH E₀) (sum_lehmannWeight hH hn)
  rw [sum_lehmannPole_smul_weight h V hH hΨ hn] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [selfEnergy, greenMat_eq_lehmann hH hΨ (by simpa using hη)]
  congr 1
  abel

end QM.Green
