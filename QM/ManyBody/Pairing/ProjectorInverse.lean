/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.EmptyModes
import QM.ManyBody.Pairing.StrictBounds

/-!
# Realizing generalized projectors with a simple quadratic ground state

## Main results

* `projector_iff` characterizes all full generalized densities of simple
  quadratic ground states on finite Fock space.
-/

namespace QM.ManyBody.Nambu
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M
local notation "Vec" => Finset (Fin M) → ℂ

private lemma binary {d : Type*} [Fintype d] [DecidableEq d] {P : Matrix d d ℂ}
    (hh : P.IsHermitian) (hi : P * P = P) (i : d) :
    hh.eigenvalues i = 0 ∨ hh.eigenvalues i = 1 := by
  have hn : (hh.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h
    have he : hh.eigenvectorBasis i = 0 := WithLp.ofLp_injective _ h
    simpa [he] using hh.eigenvectorBasis.orthonormal.norm_eq_one i
  have he := congrArg (fun A => A *ᵥ (hh.eigenvectorBasis i).ofLp) hi
  simp only [← mulVec_mulVec, hh.mulVec_eigenvectorBasis, mulVec_smul, smul_smul] at he
  have h := smul_left_injective ℝ hn he
  exact mul_eq_zero.mp (show hh.eigenvalues i * (hh.eigenvalues i - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self]) |>.imp_right sub_eq_zero.mp

lemma pure_projection {P : Op} (hh : P.IsHermitian) (hi : P * P = P) (ht : P.trace = 1) :
    ∃ Ψ : Fock M, ‖Ψ‖ = 1 ∧ P *ᵥ Ψ.ofLp = Ψ.ofLp ∧ P = fockDensity Ψ := by
  have hex : ∃ i, hh.eigenvalues i ≠ 0 := by
    by_contra! h
    simp [hh.trace_eq_sum_eigenvalues, h] at ht
  obtain ⟨i, hi'⟩ := hex
  let Ψ := hh.eigenvectorBasis i
  have hu : ‖Ψ‖ = 1 := hh.eigenvectorBasis.orthonormal.norm_eq_one i
  have he : P *ᵥ Ψ.ofLp = Ψ.ofLp := by
    rw [show Ψ = hh.eigenvectorBasis i from rfl, hh.mulVec_eigenvectorBasis,
      (binary hh hi i).resolve_left hi', one_smul]
  refine ⟨Ψ, hu, he, ?_⟩
  let D := fockDensity Ψ
  have hd : D.IsHermitian := (posSemidef_vecMulVec_self_star Ψ.ofLp).isHermitian
  have hm : P * D = D := by unfold D fockDensity; rw [mul_vecMulVec, he]
  have hm' : D * P = D := by
    simpa only [conjTranspose_mul, hh.eq, hd.eq] using congrArg conjTranspose hm
  have htr : D.trace = 1 := trace_fockDensity hu
  have hd' : D * D = D := by
    unfold D fockDensity at htr ⊢
    rw [trace_vecMulVec, dotProduct_comm] at htr
    rw [vecMulVec_mul_vecMulVec, htr, one_smul]
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  change trace ((P - D)ᴴ * (P - D)) = 0
  rw [conjTranspose_sub, hh.eq, hd.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hi, hm, hm', hd', sub_self, sub_zero, trace_sub, ht, htr, sub_self]

variable {G V : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}

lemma trace_compatible (hc : Compatible G) : G.trace = M := by
  rw [trace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have he (i : Fin M) : G (.inl i) (.inl i) + G (.inr i) (.inr i) = 1 := by
    simpa using hc (.inl i) (.inl i)
  simp [he]

private lemma count (hh : G.IsHermitian) (hi : G * G = G) (hc : Compatible G) :
    (Finset.univ.filter (fun i => hh.eigenvalues i = 0)).card = M := by
  have hd (i : I) : (hh.eigenvalues i : ℂ) =
      1 - (if hh.eigenvalues i = 0 then 1 else 0 : ℂ) := by
    rcases binary hh hi i with h | h <;> simp [h]
  have he := trace_compatible hc
  rw [hh.trace_eq_sum_eigenvalues] at he
  change ∑ i, (hh.eigenvalues i : ℂ) = M at he
  simp_rw [hd] at he
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Finset.sum_boole] at he
  push_cast at he
  exact_mod_cast (show ((Finset.univ.filter (fun i => hh.eigenvalues i = 0)).card : ℂ) = M by
    linear_combination -he)

private lemma density {p : (I) → ℝ} (hu : V ∈ unitaryGroup (I) ℂ) (hc : Compatible G)
    (hd : Diagonalizes G V p) (hp : ∀ i, p i = 0 ∨ p i = 1)
    {P : Op} (hh : P.IsHermitian) (ht : P.trace = 1)
    (hk : ∀ i, p i = 0 → mode V i * P = 0) :
    generalizedRDM P = G := by
  apply recover hu hd
  intro i j
  rcases hp j with hj | hj
  · rw [trace_mul_comm, Matrix.mul_assoc, hk j hj, Matrix.mul_zero]
    simp [hj]
  rcases hp i with hi | hi
  · have hn : i ≠ j := by rintro rfl; linarith
    have hz : P * (mode V i)ᴴ = 0 := by
      simpa only [conjTranspose_mul, hh.eq, conjTranspose_zero] using
        congrArg conjTranspose (hk i hi)
    rw [← Matrix.mul_assoc, hz, Matrix.zero_mul, trace_zero, ite_eq_right hn]
  have hae : (mode V i)ᴴ * P = 0 := by
    conv_lhs => rw [← expand hu i]
    rw [conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul]
    by_cases h : overlap V k i = 0
    · simp [h]
    rw [hk k (by linarith [partners hc hd k i h]), smul_zero]
  have hz : mode V j * (mode V i)ᴴ * P = 0 := by
    rw [Matrix.mul_assoc, hae, Matrix.mul_zero]
  rw [trace_mul_comm, eq_sub_of_add_eq (mixed hu i j), Matrix.sub_mul, hz, sub_zero, hj]
  split <;> simp [ht]

/-- The energy counts occupied modes that should be empty. -/
def penalty (V : Mat) (s : Finset (I)) : Op :=
  ∑ i ∈ s, (mode V i)ᴴ * mode V i

lemma penalty_pos (V : Mat) (s : Finset (I)) : (penalty V s).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self (mode V i)).nonneg

lemma penalty_kernel (V : Mat) (s : Finset (I)) (x : Vec) :
    penalty V s *ᵥ x = 0 ↔ ∀ i ∈ s, mode V i *ᵥ x = 0 := by
  have hp (i : I) := posSemidef_conjTranspose_mul_self (mode V i)
  rw [← (penalty_pos V s).dotProduct_mulVec_zero_iff, penalty, sum_mulVec, dotProduct_sum,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hp i).dotProduct_mulVec_nonneg x]
  simp_rw [(hp _).dotProduct_mulVec_zero_iff, conjTranspose_mul_self_mulVec_eq_zero]

theorem realize_projector (hh : G.IsHermitian) (hi : G * G = G) (hc : Compatible G) :
    let V : Mat := hh.eigenvectorUnitary
    let H := penalty V (Finset.univ.filter (fun i => hh.eigenvalues i = 0))
    ∃ Ψ : Fock M, ‖Ψ‖ = 1 ∧ generalizedRDM (fockDensity Ψ) = G ∧ H *ᵥ Ψ.ofLp = 0 ∧
      ∀ y, H *ᵥ y = 0 → ∃ z : ℂ, y = z • Ψ.ofLp := by
  let V : Mat := hh.eigenvectorUnitary
  let s := Finset.univ.filter (fun i => hh.eigenvalues i = 0)
  have hu : V ∈ unitaryGroup (I) ℂ := hh.eigenvectorUnitary.property
  have hs : ∀ i ∈ s, ∀ j ∈ s, overlap V i j = 0 := by
    intro i hi j hj
    by_contra hn
    linarith [partners hc (eigenbasis hh) i j hn,
      (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  obtain ⟨P, hP, hp, ht, hk, hf⟩ := empty_modes hu s hs
  have hcard : s.card = M := count hh hi hc
  rw [hcard] at ht
  have htr : P.trace = 1 := mul_left_cancel₀ (by norm_num : (2 : ℂ) ^ M ≠ 0)
    (ht.trans (mul_one _).symm)
  obtain ⟨Ψ, hΨ, he, hd⟩ := pure_projection hP hp htr
  refine ⟨Ψ, hΨ, ?_, (penalty_kernel V s _).2 ?_, fun y hy => ?_⟩
  · rw [← hd]
    exact density hu hc (eigenbasis hh) (binary hh hi) hP htr (fun i h =>
      hk i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro i hi
    rw [← he, mulVec_mulVec, hk i hi, zero_mulVec]
  · have h := hf y ((penalty_kernel V s y).1 hy)
    rw [hd, fockDensity, vecMulVec_mulVec] at h
    refine ⟨star Ψ.ofLp ⬝ᵥ y, h.symm.trans ?_⟩
    ext i
    exact mul_comm _ _

/-- Exact range with unrestricted quadratic fields and a simple ground state. -/
theorem projector_iff :
    (∃ (H : Op) (e : ℝ) (Ψ : Fock M), QuadraticFermion H ∧ ‖Ψ‖ = 1 ∧
      H *ᵥ Ψ.ofLp = e • Ψ.ofLp ∧ (H - e • (1 : Op)).PosSemidef ∧
      (∀ y, H *ᵥ y = e • y → ∃ z : ℂ, y = z • Ψ.ofLp) ∧
      generalizedRDM (fockDensity Ψ) = G) ↔ G.IsHermitian ∧ G * G = G ∧ Compatible G := by
  constructor
  · rintro ⟨H, e, Ψ, hq, hu, he, hp, hs, rfl⟩
    exact ⟨(generalizedRDM_posSemidef (posSemidef_vecMulVec_self_star Ψ.ofLp)).isHermitian,
      hq.projector hu he hp hs, compatible (trace_fockDensity hu)⟩
  · rintro ⟨hh, hi, hc⟩
    obtain ⟨Ψ, hu, hd, he, hs⟩ := realize_projector hh hi hc
    let V : Mat := hh.eigenvectorUnitary
    let s := Finset.univ.filter (fun i => hh.eigenvalues i = 0)
    refine ⟨penalty V s, 0, Ψ, QuadraticFermion.sum s (mode_quadratic V), hu, ?_, ?_, ?_, hd⟩
    · rwa [zero_smul]
    · rw [zero_smul, sub_zero]
      exact penalty_pos V s
    · simpa only [zero_smul] using hs

end
end QM.ManyBody.Nambu
