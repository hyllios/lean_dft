/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.GroundState
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Zero-temperature fluctuation–dissipation in imaginary frequency

For a real symmetric Hamiltonian `H` with a normalized ground state `ψ` of energy `E`, put
`K = H - E` and `δX = X - ⟨X⟩`. The response of `⟨A⟩` to a perturbation coupling to `B`, at
imaginary frequency `iω`, is
`χ_AB(iω) = -2 ⟨δA ψ, K (K² + ω²)⁻¹ δB ψ⟩`. In an eigenbasis of `H` with excitation energies
`Ω_n` this is the Lehmann sum `-Σ_n 2 Ω_n ⟨0|A|n⟩⟨n|B|0⟩ / (Ω_n² + ω²)`.

## Main results

* `imagResponse` defines `χ_AB(iω)`.
* `integral_imagResponse`: if the ground state is nondegenerate, then `χ_AB` is integrable on
  `(0, ∞)` and `∫₀^∞ χ_AB(iω) dω = -π (⟨AB⟩ - ⟨A⟩⟨B⟩)`.
-/

namespace QM.Finite

open Matrix MeasureTheory Set Real

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The imaginary-frequency response function
`χ_AB(iω) = -2 ⟨δA ψ, K (K² + ω²)⁻¹ δB ψ⟩` with `K = H - ⟨H⟩` and `δX = X - ⟨X⟩`. -/
noncomputable def imagResponse (H : Matrix d d ℝ) (ψ : d → ℝ) (A B : Matrix d d ℝ) (ω : ℝ) : ℝ :=
  -2 * (((A - qf A ψ • 1) *ᵥ ψ) ⬝ᵥ (((H - qf H ψ • 1) *
    ((H - qf H ψ • 1) * (H - qf H ψ • 1) + (ω ^ 2) • 1)⁻¹) *ᵥ ((B - qf B ψ • 1) *ᵥ ψ)))

section Spectral

variable {K : Matrix d d ℝ}

omit [Fintype d] [DecidableEq d] in
private lemma isHermitian_of_isSymm (hK : K.IsSymm) : K.IsHermitian := isHermitian_iff_isSymm.2 hK

omit [DecidableEq d] in
private lemma dot_self_nonneg (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The eigenvectors of a real symmetric matrix as plain vectors. -/
private noncomputable def ev (hK : K.IsSymm) (k : d) : d → ℝ :=
  WithLp.ofLp ((isHermitian_of_isSymm hK).eigenvectorBasis k)

private lemma mulVec_ev (hK : K.IsSymm) (k : d) :
    K *ᵥ ev hK k = (isHermitian_of_isSymm hK).eigenvalues k • ev hK k :=
  (isHermitian_of_isSymm hK).mulVec_eigenvectorBasis k

private lemma ev_dot_ev (hK : K.IsSymm) (k l : d) :
    ev hK k ⬝ᵥ ev hK l = if k = l then 1 else 0 := by
  have h := (isHermitian_of_isSymm hK).eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have := h l k
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [ev, ev, this]
  by_cases hkl : k = l <;> simp [hkl, eq_comm]

private lemma expand (hK : K.IsSymm) (x : d → ℝ) : x = ∑ k, (ev hK k ⬝ᵥ x) • ev hK k := by
  have h := ((isHermitian_of_isSymm hK).eigenvectorBasis).sum_repr' (WithLp.toLp 2 x)
  have h' := congrArg WithLp.ofLp h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at h'
  conv_lhs => rw [← h']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm]
  rfl

private lemma dot_eq_sum (hK : K.IsSymm) (x y : d → ℝ) :
    x ⬝ᵥ y = ∑ k, (ev hK k ⬝ᵥ x) * (ev hK k ⬝ᵥ y) := by
  conv_lhs => rw [expand hK y]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm x (ev hK k), mul_comm]

variable {ω : ℝ}

private lemma det_ne_zero (hK : K.IsSymm) (hω : ω ≠ 0) : (K * K + (ω ^ 2) • 1).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hQ⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hq : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) + ω ^ 2 * (v ⬝ᵥ v) = 0 := by
    have := congrArg (v ⬝ᵥ ·) hQ
    simp only [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
    rwa [dotProduct_mulVec, ← mulVec_transpose, hK.eq] at this
  have h1 : 0 ≤ (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := dot_self_nonneg _
  have h2 : 0 ≤ v ⬝ᵥ v := dot_self_nonneg _
  have hω2 : 0 < ω ^ 2 := by positivity
  have : v ⬝ᵥ v = 0 := by nlinarith
  exact hv (dotProduct_self_eq_zero.1 this)

private lemma resolvent_mulVec_ev (hK : K.IsSymm) (hω : ω ≠ 0) (k : d) :
    (K * (K * K + (ω ^ 2) • 1)⁻¹) *ᵥ ev hK k =
      ((isHermitian_of_isSymm hK).eigenvalues k /
        ((isHermitian_of_isSymm hK).eigenvalues k ^ 2 + ω ^ 2)) • ev hK k := by
  set lam := (isHermitian_of_isSymm hK).eigenvalues k
  set Q := K * K + (ω ^ 2) • 1
  have hQ : Q *ᵥ ev hK k = (lam ^ 2 + ω ^ 2) • ev hK k := by
    simp only [Q, add_mulVec, ← mulVec_mulVec, mulVec_ev hK, mulVec_smul, smul_mulVec,
      one_mulVec, smul_smul, add_smul, sq]
    rfl
  have hne : lam ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hinv : Q⁻¹ *ᵥ ev hK k = (lam ^ 2 + ω ^ 2)⁻¹ • ev hK k := by
    have h := congrArg (Q⁻¹ *ᵥ ·) hQ
    simp only [mulVec_mulVec, mulVec_smul] at h
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne_zero hK hω)), one_mulVec] at h
    conv_rhs => rw [h]
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [← mulVec_mulVec, hinv, mulVec_smul, mulVec_ev hK, smul_smul, div_eq_inv_mul]

private lemma dot_resolvent (hK : K.IsSymm) (hω : ω ≠ 0) (x y : d → ℝ) :
    x ⬝ᵥ ((K * (K * K + (ω ^ 2) • 1)⁻¹) *ᵥ y) =
      ∑ k, (isHermitian_of_isSymm hK).eigenvalues k /
        ((isHermitian_of_isSymm hK).eigenvalues k ^ 2 + ω ^ 2) *
          ((ev hK k ⬝ᵥ x) * (ev hK k ⬝ᵥ y)) := by
  conv_lhs => rw [expand hK y]
  simp only [mulVec_sum, mulVec_smul, resolvent_mulVec_ev hK hω, smul_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm x]
  ring

end Spectral

/-- `∫₀^∞ λ / (λ² + ω²) dω = π/2` for `λ > 0`. -/
private lemma integral_lorentz {lam : ℝ} (hl : 0 < lam) :
    IntegrableOn (fun ω : ℝ => lam / (lam ^ 2 + ω ^ 2)) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), lam / (lam ^ 2 + ω ^ 2) = π / 2 := by
  have heq : (fun ω : ℝ => lam / (lam ^ 2 + ω ^ 2)) =
      fun ω => lam⁻¹ * (1 + (lam⁻¹ * ω) ^ 2)⁻¹ := by
    funext ω
    field_simp
  rw [heq]
  refine ⟨(((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hl.ne')).const_mul
    lam⁻¹)).integrableOn, ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹) 0
    (inv_pos.2 hl)]
  simp only [mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero, inv_inv,
    smul_eq_mul]
  field_simp

/-- **Zero-temperature fluctuation–dissipation theorem.** For a nondegenerate normalized
ground state, the imaginary-frequency response integrates to `-π` times the ground-state
covariance. -/
theorem integral_imagResponse {H A B : Matrix d d ℝ} (hH : H.IsSymm) (hA : A.IsSymm)
    {ψ : d → ℝ} (hψ : IsGroundState H ψ) (hn : ψ ⬝ᵥ ψ = 1)
    (hnd : ∀ φ, IsGroundState H φ → ∃ c : ℝ, φ = c • ψ) :
    IntegrableOn (imagResponse H ψ A B) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), imagResponse H ψ A B ω =
        -π * (ψ ⬝ᵥ ((A * B) *ᵥ ψ) - qf A ψ * qf B ψ) := by
  set E := qf H ψ
  set K := H - E • (1 : Matrix d d ℝ) with hKdef
  have hK : K.IsSymm := hH.sub (isSymm_one.smul E)
  set a := (A - qf A ψ • 1) *ᵥ ψ
  set b := (B - qf B ψ • 1) *ᵥ ψ
  set lam := (isHermitian_of_isSymm hK).eigenvalues
  -- `K` is positive semidefinite
  have hqf (φ : d → ℝ) : φ ⬝ᵥ (K *ᵥ φ) = qf H φ - E * (φ ⬝ᵥ φ) := by
    simp [K, qf, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
  have hpsd (φ : d → ℝ) : 0 ≤ φ ⬝ᵥ (K *ᵥ φ) := by
    have := hψ.2 φ
    rw [hn, mul_one] at this
    rw [hqf]
    linarith
  have hlam (k : d) : lam k = ev hK k ⬝ᵥ (K *ᵥ ev hK k) := by
    rw [mulVec_ev hK, dotProduct_smul]
    simp [ev_dot_ev hK, lam]
  have hlam0 (k : d) : 0 ≤ lam k := hlam k ▸ hpsd _
  -- the components along zero modes vanish
  have hψa : ψ ⬝ᵥ a = 0 := by
    simp [a, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hn, qf]
  have hzero (k : d) (hk : lam k = 0) : ev hK k ⬝ᵥ a = 0 := by
    have hKe : K *ᵥ ev hK k = 0 := by
      rw [mulVec_ev hK, show (isHermitian_of_isSymm hK).eigenvalues k = 0 from hk, zero_smul]
    have hee : ev hK k ⬝ᵥ ev hK k = 1 := by simp [ev_dot_ev hK]
    have hgs : IsGroundState H (ev hK k) := by
      refine ⟨fun h0 => by simp [h0] at hee, fun φ => ?_⟩
      have h1 : qf H (ev hK k) = E := by
        have := hqf (ev hK k)
        rw [hKe, dotProduct_zero, hee] at this
        linarith
      have h2 := hpsd φ
      rw [hqf] at h2
      rw [h1, hee]
      linarith
    obtain ⟨c, hc⟩ := hnd _ hgs
    rw [hc, smul_dotProduct, hψa, smul_zero]
  -- pointwise spectral form
  set f : d → ℝ → ℝ := fun k ω => lam k / (lam k ^ 2 + ω ^ 2)
  have hpt : EqOn (imagResponse H ψ A B)
      (fun ω => ∑ k, (-2 * ((ev hK k ⬝ᵥ a) * (ev hK k ⬝ᵥ b))) * f k ω) (Ioi 0) := by
    intro ω hω
    simp only [imagResponse]
    rw [dot_resolvent hK (ne_of_gt hω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, lam]
    ring
  have hint (k : d) : IntegrableOn (f k) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), (-2 * ((ev hK k ⬝ᵥ a) * (ev hK k ⬝ᵥ b))) * f k ω =
        -π * ((ev hK k ⬝ᵥ a) * (ev hK k ⬝ᵥ b)) := by
    rcases (hlam0 k).lt_or_eq with hpos | hz
    · obtain ⟨hi, hv⟩ := integral_lorentz hpos
      refine ⟨hi, ?_⟩
      rw [integral_const_mul, hv]
      ring
    · have hf : f k = 0 := by funext ω; simp [f, ← hz]
      refine ⟨by rw [hf]; exact integrableOn_zero, ?_⟩
      rw [hzero k hz.symm]
      simp
  have hsum : IntegrableOn
      (fun ω => ∑ k, (-2 * ((ev hK k ⬝ᵥ a) * (ev hK k ⬝ᵥ b))) * f k ω) (Ioi 0) :=
    integrable_finsetSum _ fun k _ => (hint k).1.const_mul _
  refine ⟨hsum.congr_fun hpt.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_finsetSum _ fun k _ => (hint k).1.const_mul _]
  simp only [fun k => (hint k).2]
  rw [← Finset.mul_sum, ← dot_eq_sum hK]
  -- the covariance
  have hsym (v w : d → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
  congr 1
  simp only [a, b, qf, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym ψ, hn, ← mulVec_mulVec]
  ring

end QM.Finite
