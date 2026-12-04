/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The random-phase approximation as ring coupled cluster

Let `A` and `B` be real symmetric matrices with `A + B ≻ 0` and `A - B ≻ 0` (a stable RPA
problem). With `S = A - B` and `J = S^{1/2}`, the RPA excitation energies `Ω_k` are the
eigenvalues of `N = (J (A + B) J)^{1/2}`.

The ring coupled-cluster doubles amplitudes solve the Riccati equation
`B + A T + T A + T B T = 0`. It has exactly one symmetric solution with `‖T‖ < 1`, i.e.
`1 - T²` positive definite, and for that solution `½ tr(B T) = ½ (Σ Ω_k - tr A)`. The left side is
the ring-CCD correlation energy and the right side the RPA plasmon formula
(Scuseria, Henderson and Sorensen, J. Chem. Phys. 129, 231101 (2008)).

The solution is built from the RPA eigenvector blocks `X = (J + J⁻¹N)/2` and `Y = (J - J⁻¹N)/2`
as `T = Y X⁻¹`. Uniqueness reduces to a Sylvester equation whose coefficients are similar to
positive definite matrices.

## Main results

* `existsUnique_ringRiccati`: existence and uniqueness of the stabilizing symmetric solution.
* `ringCCD_energy`: the energy identity `½ tr(B T) = ½ (tr N - tr A)`.
-/

namespace QM.ManyBody

open Matrix
open scoped MatrixOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

section Helpers

omit [Fintype m] [DecidableEq m] in
private lemma conjT (M : Matrix m m ℝ) : Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial M

omit [Fintype m] [DecidableEq m] in
private lemma posSemidef_isSymm {M : Matrix m m ℝ} (h : M.PosSemidef) : M.IsSymm :=
  isHermitian_iff_isSymm.1 h.isHermitian

/-- The square root of a positive definite real matrix: symmetric, squares back, invertible. -/
private lemma sqrt_spec {M : Matrix m m ℝ} (h : M.PosDef) :
    (CFC.sqrt M).PosDef ∧ (CFC.sqrt M).IsSymm ∧ CFC.sqrt M * CFC.sqrt M = M := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M :=
    CFC.sqrt_mul_sqrt_self M (nonneg_iff_posSemidef.2 h.posSemidef)
  have hpsd : (CFC.sqrt M).PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)
  have hu : IsUnit (CFC.sqrt M) := by
    have : IsUnit (CFC.sqrt M * CFC.sqrt M) := by rw [hsq]; exact h.isUnit
    exact isUnit_of_mul_isUnit_left this
  exact ⟨(hpsd.posDef_iff_mulVec_injective).2 (mulVec_injective_iff_isUnit.2 hu),
    posSemidef_isSymm hpsd, hsq⟩

private lemma inv_isSymm {M : Matrix m m ℝ} (h : M.IsSymm) : M⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, h.eq]

private lemma posDef_of_unit_congr {C X : Matrix m m ℝ} (hC : C.PosDef) (hX : IsUnit X) :
    (Xᵀ * C * X).PosDef := by
  simpa [conjT] using hC.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hX)

/-- If `C₁ E + E C₂ = 0` with `C₁, C₂` positive definite, then `E = 0`. -/
private lemma sylvester_zero {C₁ C₂ E : Matrix m m ℝ} (h₁ : C₁.PosDef) (h₂ : C₂.PosDef)
    (h : C₁ * E + E * C₂ = 0) : E = 0 := by
  have p₁ : (Eᵀ * C₁ * E).PosSemidef := by
    simpa [conjT] using h₁.posSemidef.conjTranspose_mul_mul_same E
  have p₂ : (E * C₂ * Eᵀ).PosSemidef := by
    simpa [conjT] using h₂.posSemidef.conjTranspose_mul_mul_same Eᵀ
  have hsum : trace (Eᵀ * C₁ * E) + trace (E * C₂ * Eᵀ) = 0 := by
    have : trace (Eᵀ * (C₁ * E + E * C₂)) = 0 := by rw [h, Matrix.mul_zero, trace_zero]
    rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc Eᵀ C₁ E, trace_mul_comm Eᵀ (E * C₂)] at this
    exact this
  have h0 : trace (Eᵀ * C₁ * E) = 0 := by
    have := p₁.trace_nonneg; have := p₂.trace_nonneg
    linarith
  have hz : Eᵀ * C₁ * E = 0 := p₁.trace_eq_zero_iff.1 h0
  ext i j
  by_contra hne
  have hx : E *ᵥ Pi.single j 1 ≠ 0 := by
    intro h0'
    apply hne
    have := congrFun h0' i
    simpa [mulVec_single] using this
  have hpos := h₁.dotProduct_mulVec_pos hx
  have : star (E *ᵥ Pi.single j 1) ⬝ᵥ (C₁ *ᵥ (E *ᵥ Pi.single j 1)) =
      Pi.single j 1 ⬝ᵥ ((Eᵀ * C₁ * E) *ᵥ Pi.single j 1) := by
    simp only [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [this, hz, zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

end Helpers

variable {A B : Matrix m m ℝ}

/-- For a solution of the Riccati equation, `(1 - T²)(A + B T)` is the positive definite
matrix `A + B T + T B + T A T`. -/
private lemma riccati_factor (hP : (A + B).PosDef)
    (hS : (A - B).PosDef) {T : Matrix m m ℝ} (hT : T.IsSymm) (hTT : (1 - T * T).PosDef)
    (hR : B + A * T + T * A + T * B * T = 0) :
    (A + B * T + T * B + T * A * T).PosDef ∧
      (1 - T * T) * (A + B * T) = A + B * T + T * B + T * A * T := by
  constructor
  · have hu : IsUnit (1 + T) := by
      have : IsUnit ((1 - T) * (1 + T)) := by
        rw [show (1 - T) * (1 + T) = 1 - T * T by noncomm_ring]; exact hTT.isUnit
      exact isUnit_of_mul_isUnit_right this
    have h1 : ((1 + T)ᵀ * (A + B) * (1 + T)).PosDef := posDef_of_unit_congr hP hu
    have h2 : ((1 - T)ᵀ * (A - B) * (1 - T)).PosSemidef := by
      have h := hS.posSemidef.conjTranspose_mul_mul_same (1 - T)
      rwa [conjT] at h
    have hsum := h1.add_posSemidef h2
    have hpT : (1 + T)ᵀ = 1 + T := by rw [transpose_add, transpose_one, hT.eq]
    have hmT : (1 - T)ᵀ = 1 - T := by rw [transpose_sub, transpose_one, hT.eq]
    have heq : (1 + T)ᵀ * (A + B) * (1 + T) + (1 - T)ᵀ * (A - B) * (1 - T) =
        (2 : ℝ) • (A + B * T + T * B + T * A * T) := by
      rw [hpT, hmT, two_smul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [heq] at hsum
    have := hsum.smul (show (0 : ℝ) < 1 / 2 by norm_num)
    rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
  · have : (1 - T * T) * (A + B * T) - (A + B * T + T * B + T * A * T) =
        -(T * (B + A * T + T * A + T * B * T)) := by noncomm_ring
    rw [hR, Matrix.mul_zero, neg_zero, sub_eq_zero] at this
    exact this

/-- The stabilizing symmetric solution of the ring-CCD Riccati equation is unique. -/
private lemma ringRiccati_unique (hA : A.IsSymm) (hB : B.IsSymm) (hP : (A + B).PosDef)
    (hS : (A - B).PosDef) {T₁ T₂ : Matrix m m ℝ} (h₁ : T₁.IsSymm) (hT₁ : (1 - T₁ * T₁).PosDef)
    (hR₁ : B + A * T₁ + T₁ * A + T₁ * B * T₁ = 0) (h₂ : T₂.IsSymm) (hT₂ : (1 - T₂ * T₂).PosDef)
    (hR₂ : B + A * T₂ + T₂ * A + T₂ * B * T₂ = 0) : T₁ = T₂ := by
  obtain ⟨hK₁, hf₁⟩ := riccati_factor hP hS h₁ hT₁ hR₁
  obtain ⟨hK₂, hf₂⟩ := riccati_factor hP hS h₂ hT₂ hR₂
  set K₁ := A + B * T₁ + T₁ * B + T₁ * A * T₁
  set K₂ := A + B * T₂ + T₂ * B + T₂ * A * T₂
  set M₁ := (1 - T₁ * T₁)⁻¹
  set M₂ := (1 - T₂ * T₂)⁻¹
  have hM₁ : M₁.PosDef := hT₁.inv
  have hM₂ : M₂.PosDef := hT₂.inv
  have hK₁s : K₁.IsSymm := posSemidef_isSymm hK₁.posSemidef
  have hM₁s : M₁.IsSymm := posSemidef_isSymm hM₁.posSemidef
  -- `A + B T = M K`
  have hR (T K M : Matrix m m ℝ) (hTT : (1 - T * T).PosDef) (hM : M = (1 - T * T)⁻¹)
      (hf : (1 - T * T) * (A + B * T) = K) : A + B * T = M * K := by
    rw [hM, ← hf, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hTT.isUnit),
      Matrix.one_mul]
  have e₁ := hR T₁ K₁ M₁ hT₁ rfl hf₁
  have e₂ := hR T₂ K₂ M₂ hT₂ rfl hf₂
  -- the Sylvester equation for the difference
  set D := T₁ - T₂
  have hsyl : (A + T₁ * B) * D + D * (A + B * T₂) = 0 := by
    have : (A + T₁ * B) * D + D * (A + B * T₂) =
        (B + A * T₁ + T₁ * A + T₁ * B * T₁) - (B + A * T₂ + T₂ * A + T₂ * B * T₂) := by
      simp only [D]; noncomm_ring
    rw [this, hR₁, hR₂, sub_zero]
  have ht : A + T₁ * B = K₁ * M₁ := by
    have := congrArg Matrix.transpose e₁
    rwa [transpose_add, transpose_mul, transpose_mul, hA.eq, hB.eq, h₁.eq, hK₁s.eq,
      hM₁s.eq] at this
  rw [ht, e₂] at hsyl
  -- symmetrize with square roots
  obtain ⟨hF₁, hF₁s, hF₁2⟩ := sqrt_spec hM₁
  obtain ⟨hF₂, hF₂s, hF₂2⟩ := sqrt_spec hM₂
  set F₁ := CFC.sqrt M₁
  set F₂ := CFC.sqrt M₂
  have hC₁ : (F₁ * K₁ * F₁).PosDef := by simpa [hF₁s.eq] using posDef_of_unit_congr hK₁ hF₁.isUnit
  have hC₂ : (F₂ * K₂ * F₂).PosDef := by simpa [hF₂s.eq] using posDef_of_unit_congr hK₂ hF₂.isUnit
  have hE : (F₁ * K₁ * F₁) * (F₁ * D * F₂) + (F₁ * D * F₂) * (F₂ * K₂ * F₂) = 0 := by
    have : (F₁ * K₁ * F₁) * (F₁ * D * F₂) + (F₁ * D * F₂) * (F₂ * K₂ * F₂) =
        F₁ * (K₁ * (F₁ * F₁) * D + D * ((F₂ * F₂) * K₂)) * F₂ := by noncomm_ring
    rw [this, hF₁2, hF₂2, hsyl, Matrix.mul_zero, Matrix.zero_mul]
  have hE0 := sylvester_zero hC₁ hC₂ hE
  have hD : D = 0 := by
    have := congrArg (fun Z => F₁⁻¹ * Z * F₂⁻¹) hE0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hF₁.isUnit), Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hF₂.isUnit),
      Matrix.mul_one] at this
  exact sub_eq_zero.1 hD

/-- The constructed solution and the trace identity it satisfies. -/
private lemma ringRiccati_exists (hP : (A + B).PosDef)
    (hS : (A - B).PosDef) :
    ∃ T : Matrix m m ℝ, T.IsSymm ∧ (1 - T * T).PosDef ∧
      B + A * T + T * A + T * B * T = 0 ∧
      trace (A + B * T) = trace (CFC.sqrt (CFC.sqrt (A - B) * (A + B) * CFC.sqrt (A - B))) := by
  obtain ⟨hJ, hJs, hJ2⟩ := sqrt_spec hS
  set J := CFC.sqrt (A - B)
  have hJPJ : (J * (A + B) * J).PosDef := by simpa [hJs.eq] using posDef_of_unit_congr hP hJ.isUnit
  obtain ⟨hN, hNs, hN2⟩ := sqrt_spec hJPJ
  set N := CFC.sqrt (J * (A + B) * J)
  set Ji := J⁻¹
  have hJu : IsUnit J.det := (isUnit_iff_isUnit_det _).1 hJ.isUnit
  have hJiJ : Ji * J = 1 := nonsing_inv_mul _ hJu
  have hJJi : J * Ji = 1 := mul_nonsing_inv _ hJu
  have hJiJ' (Z : Matrix m m ℝ) : Ji * (J * Z) = Z := by
    rw [← Matrix.mul_assoc, hJiJ, Matrix.one_mul]
  have hJJi' (Z : Matrix m m ℝ) : J * (Ji * Z) = Z := by
    rw [← Matrix.mul_assoc, hJJi, Matrix.one_mul]
  have hJis : Jiᵀ = Ji := (inv_isSymm hJs).eq
  -- RPA eigenvector blocks
  set X := J + Ji * N
  set Y := J - Ji * N
  have hPU : (A + B) * J = Ji * N * N := by
    rw [Matrix.mul_assoc, hN2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJiJ, Matrix.one_mul]
  have hSV : (A - B) * (Ji * N) = J * N := by
    rw [← hJ2, Matrix.mul_assoc, hJJi']
  have hX : A * X + B * Y = X * N := by
    calc A * X + B * Y = (A + B) * J + (A - B) * (Ji * N) := by
          simp only [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = Ji * N * N + J * N := by rw [hPU, hSV]
      _ = X * N := by simp only [X, Matrix.add_mul]; abel
  have hY : B * X + A * Y = -(Y * N) := by
    calc B * X + A * Y = (A + B) * J - (A - B) * (Ji * N) := by
          simp only [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = Ji * N * N - J * N := by rw [hPU, hSV]
      _ = -(Y * N) := by simp only [Y, Matrix.sub_mul]; abel
  -- `X` is invertible
  have hXeq : X = Ji * ((A - B) + N) := by
    rw [Matrix.mul_add, ← hJ2, hJiJ']
  have hXd : IsUnit X.det := by
    rw [hXeq, det_mul]
    exact (isUnit_nonsing_inv_det J hJu).mul
      ((isUnit_iff_isUnit_det _).1 (hS.add_posSemidef hN.posSemidef).isUnit)
  set Xi := X⁻¹
  have hXiX : Xi * X = 1 := nonsing_inv_mul _ hXd
  have hXXi : X * Xi = 1 := mul_nonsing_inv _ hXd
  set T := Y * Xi
  have hTX : T * X = Y := by rw [Matrix.mul_assoc, hXiX, Matrix.mul_one]
  -- transposes of the blocks
  have hXt : Xᵀ = J + N * Ji := by
    simp only [X, transpose_add, transpose_mul, hJs.eq, hNs.eq, hJis]
  have hYt : Yᵀ = J - N * Ji := by
    simp only [Y, transpose_sub, transpose_mul, hJs.eq, hNs.eq, hJis]
  have hsymXY : Xᵀ * Y = Yᵀ * X := by
    rw [hXt, hYt]
    simp only [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hJJi', hJiJ, Matrix.mul_one]
    abel
  have hnorm : Xᵀ * X - Yᵀ * Y = (4 : ℝ) • N := by
    rw [hXt, hYt]
    simp only [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hJJi', hJiJ, Matrix.mul_one]
    module
  have hXtu : IsUnit Xᵀ.det := by rw [det_transpose]; exact hXd
  have hTs : T.IsSymm := by
    show Tᵀ = T
    have h1 : Tᵀ = Xiᵀ * Yᵀ := by simp only [T, transpose_mul]
    have hXit : Xiᵀ = (Xᵀ)⁻¹ := transpose_nonsing_inv X
    calc Tᵀ = (Xᵀ)⁻¹ * (Yᵀ * X) * Xi := by
          rw [h1, hXit, Matrix.mul_assoc, Matrix.mul_assoc, hXXi, Matrix.mul_one]
      _ = (Xᵀ)⁻¹ * (Xᵀ * Y) * Xi := by rw [hsymXY]
      _ = T := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hXtu, Matrix.one_mul]
  refine ⟨T, hTs, ?_, ?_, ?_⟩
  · -- `1 - T² = X⁻ᵀ (XᵀX - YᵀY) X⁻¹`
    have hTT : 1 - T * T = Xiᵀ * ((4 : ℝ) • N) * Xi := by
      rw [← hnorm]
      have hXit : Xiᵀ * Xᵀ = 1 := by rw [← transpose_mul, hXXi, transpose_one]
      calc 1 - T * T = 1 - Tᵀ * T := by rw [hTs.eq]
        _ = Xiᵀ * Xᵀ * (X * Xi) - Xiᵀ * Yᵀ * (Y * Xi) := by
          rw [hXit, hXXi, Matrix.one_mul]; simp only [T, transpose_mul, Matrix.mul_assoc]
        _ = Xiᵀ * (Xᵀ * X - Yᵀ * Y) * Xi := by noncomm_ring
    rw [hTT]
    exact posDef_of_unit_congr (hN.smul (by norm_num)) ((isUnit_iff_isUnit_det _).2
      (isUnit_nonsing_inv_det X hXd))
  · -- the Riccati equation, multiplied by `X`
    have h : (B + A * T + T * A + T * B * T) * X = 0 := by
      have : (B + A * T + T * A + T * B * T) * X =
          (B * X + A * (T * X)) + T * (A * X + B * (T * X)) := by noncomm_ring
      rw [this, hTX, hX, hY, ← Matrix.mul_assoc, hTX]
      abel
    have := congrArg (· * Xi) h
    simpa only [Matrix.mul_assoc, hXXi, Matrix.mul_one, Matrix.zero_mul] using this
  · -- `A + B T = X N X⁻¹`
    have h : A + B * T = X * N * Xi := by
      have : (A + B * T) * X = X * N := by
        rw [Matrix.add_mul, Matrix.mul_assoc, hTX, hX]
      rw [← this, Matrix.mul_assoc, hXXi, Matrix.mul_one]
    rw [h, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hXiX, Matrix.mul_one]

/-- **Ring-CCD Riccati equation.** For a stable RPA problem (`A + B ≻ 0`, `A - B ≻ 0`) the
equation `B + A T + T A + T B T = 0` has exactly one symmetric solution with `1 - T²` positive
definite. -/
theorem existsUnique_ringRiccati (hA : A.IsSymm) (hB : B.IsSymm) (hP : (A + B).PosDef)
    (hS : (A - B).PosDef) :
    ∃! T : Matrix m m ℝ, T.IsSymm ∧ (1 - T * T).PosDef ∧ B + A * T + T * A + T * B * T = 0 := by
  obtain ⟨T, hTs, hTT, hR, -⟩ := ringRiccati_exists hP hS
  exact ⟨T, ⟨hTs, hTT, hR⟩, fun T' ⟨h₁, h₂, h₃⟩ =>
    ringRiccati_unique hA hB hP hS h₁ h₂ h₃ hTs hTT hR⟩

/-- **RPA equals ring-CCD.** For the stabilizing solution, the ring-CCD correlation energy
`½ tr(B T)` equals the RPA plasmon formula `½ (Σ Ω_k - tr A)`, where `Σ Ω_k` is the trace of
`N = ((A - B)^{1/2} (A + B) (A - B)^{1/2})^{1/2}`. -/
theorem ringCCD_energy (hA : A.IsSymm) (hB : B.IsSymm) (hP : (A + B).PosDef)
    (hS : (A - B).PosDef) {T : Matrix m m ℝ} (hT : T.IsSymm) (hTT : (1 - T * T).PosDef)
    (hR : B + A * T + T * A + T * B * T = 0) :
    (1 / 2 : ℝ) * trace (B * T) = (1 / 2 : ℝ) *
      (trace (CFC.sqrt (CFC.sqrt (A - B) * (A + B) * CFC.sqrt (A - B))) - trace A) := by
  obtain ⟨T₀, hT₀s, hT₀T, hR₀, htr⟩ := ringRiccati_exists hP hS
  obtain rfl := ringRiccati_unique hA hB hP hS hT hTT hR hT₀s hT₀T hR₀
  rw [← htr, trace_add]
  ring

end QM.ManyBody
