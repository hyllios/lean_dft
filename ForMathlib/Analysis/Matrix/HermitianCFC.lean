/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The functional calculus of a Hermitian matrix in an eigenbasis

For a Hermitian matrix `A` and `f : ℝ → ℝ`, the continuous functional calculus `cfc f A` acts on
every eigenvector by `f` of its eigenvalue. Hence it is `Σ_k f(E_k) |φ_k⟩⟨φ_k|` in *every*
orthonormal eigenbasis `φ_k` of `A`, not only in the one chosen by `Matrix.IsHermitian.cfc`.

## Main results

* `Matrix.IsHermitian.cfc_mulVec_of_mulVec_eq`: if `A v = E v`, then `f(A) v = f(E) v`.
* `Matrix.IsHermitian.cfc_eq_sum`: `f(A) = Σ_k f(E_k) |φ_k⟩⟨φ_k|` for every orthonormal
  eigenbasis `φ_k` of `A` with eigenvalues `E_k`.
* `Matrix.IsHermitian.exp_smul_eq`, `Matrix.IsHermitian.exp_smul_eq_sum`: the same for the matrix
  exponential `e^{zA}`, `z ∈ 𝕜`.
* `Matrix.IsHermitian.trace_cfc`: `Tr f(A) = Σ_k f(E_k)`.
* `Matrix.IsHermitian.convexOn_le_dotProduct_cfc` (**Peierls–Jensen**): `f(⟨u, A u⟩) ≤ ⟨u, f(A) u⟩`
  for convex `f` and a unit vector `u`; `mulVec_eq_of_strictConvexOn_eq`: for strictly convex `f`,
  equality holds only for eigenvectors.
-/

namespace Matrix.IsHermitian

open Unitary

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- A function of the eigenvalues, `U g(D) U†`, acts on an eigenvector `v` (`A v = E v`)
as `g(E)`. -/
theorem conj_diagonal_mulVec_of_mulVec_eq (hA : A.IsHermitian) {v : n → 𝕜} {E : ℝ}
    (hv : A *ᵥ v = (E : 𝕜) • v) (g : ℝ → 𝕜) :
    ((hA.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (g ∘ hA.eigenvalues) *
      star (hA.eigenvectorUnitary : Matrix n n 𝕜)) *ᵥ v = g E • v := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hUs : U * star U = 1 := Unitary.coe_mul_star_self _
  have hsU : star U * U = 1 := Unitary.coe_star_mul_self _
  set w := star U *ᵥ v
  have hw : ∀ i, (hA.eigenvalues i : 𝕜) * w i = E * w i := by
    have h := congrArg (star U *ᵥ ·) hv
    conv_lhs at h => rw [hA.spectral_theorem]
    rw [conjStarAlgAut_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, hsU, one_mul,
      ← mulVec_mulVec, mulVec_smul] at h
    intro i
    have := congrFun h i
    simp only [mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hd : diagonal (g ∘ hA.eigenvalues) *ᵥ w = g E • w := by
    funext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : w i = 0
    · simp [h0]
    · have : hA.eigenvalues i = E := by
        exact_mod_cast mul_right_cancel₀ h0 (hw i)
      simp [this]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change U *ᵥ (diagonal _ *ᵥ w) = _
  rw [hd, mulVec_smul, mulVec_mulVec, hUs, one_mulVec]

/-- **Functional calculus on an eigenvector**: if `A v = E v`, then `f(A) v = f(E) v`. -/
theorem cfc_mulVec_of_mulVec_eq (hA : A.IsHermitian) {v : n → 𝕜} {E : ℝ}
    (hv : A *ᵥ v = (E : 𝕜) • v) (f : ℝ → ℝ) : cfc f A *ᵥ v = (f E : 𝕜) • v := by
  have h := conj_diagonal_mulVec_of_mulVec_eq hA hv (fun x => (f x : 𝕜))
  rw [hA.cfc_eq, IsHermitian.cfc, conjStarAlgAut_apply]
  exact h

/-- **Exponential of a Hermitian matrix**: `e^{zA} = U diag(e^{zλ_i}) U†`. -/
theorem exp_smul_eq (hA : A.IsHermitian) (z : 𝕜) :
    NormedSpace.exp (z • A) = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal ((fun x : ℝ => NormedSpace.exp (z * x)) ∘ hA.eigenvalues) *
      star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU : IsUnit U := (Unitary.toUnits hA.eigenvectorUnitary).isUnit
  have hinv : star U = U⁻¹ :=
    (Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self hA.eigenvectorUnitary)).symm
  have hK : z • A = U * diagonal (fun i => z * (hA.eigenvalues i : 𝕜)) * U⁻¹ := by
    have hD : (diagonal fun i => z * (hA.eigenvalues i : 𝕜)) =
        z • diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [← diagonal_smul]; rfl
    conv_lhs => rw [hA.spectral_theorem]
    rw [conjStarAlgAut_apply, hD, Matrix.mul_smul, Matrix.smul_mul, hinv]
  rw [hK, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hinv]
  congr 3
  funext i
  rw [Pi.coe_exp]
  rfl

/-- **Exponential on an eigenvector**: if `A v = E v`, then `e^{zA} v = e^{zE} v`. -/
theorem exp_smul_mulVec_of_mulVec_eq (hA : A.IsHermitian) {v : n → 𝕜} {E : ℝ}
    (hv : A *ᵥ v = (E : 𝕜) • v) (z : 𝕜) :
    NormedSpace.exp (z • A) *ᵥ v = NormedSpace.exp (z * E) • v := by
  rw [exp_smul_eq hA]
  exact conj_diagonal_mulVec_of_mulVec_eq hA hv _

omit [DecidableEq n] in
/-- The rank-one projector `|u⟩⟨u|` applied to `v` is `⟨u, v⟩ u`. -/
lemma vecMulVec_star_mulVec (u v : EuclideanSpace 𝕜 n) :
    vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u)) *ᵥ WithLp.ofLp v =
      inner 𝕜 u v • WithLp.ofLp u := by
  rw [vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact op_smul_eq_smul _ _

variable {ι : Type*} [Fintype ι]

omit [DecidableEq n] in
/-- A matrix that acts diagonally on an orthonormal basis, `X φ_k = c_k φ_k`, is
`Σ_k c_k |φ_k⟩⟨φ_k|`. -/
theorem _root_.Matrix.eq_sum_of_mulVec_eq {X : Matrix n n 𝕜}
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n)) {c : ι → 𝕜}
    (hX : ∀ k, X *ᵥ WithLp.ofLp (b k) = c k • WithLp.ofLp (b k)) :
    X = ∑ k, c k • vecMulVec (WithLp.ofLp (b k)) (star (WithLp.ofLp (b k))) := by
  classical
  let B : Module.Basis ι 𝕜 (n → 𝕜) := b.toBasis.map (WithLp.linearEquiv 2 𝕜 (n → 𝕜))
  have hB : ∀ l, B l = WithLp.ofLp (b l) := fun l => by simp [B]
  refine Matrix.toLin'.injective (B.ext fun l => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hB, hX l, Matrix.sum_mulVec]
  simp_rw [smul_mulVec, vecMulVec_star_mulVec, orthonormal_iff_ite.mp b.orthonormal, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Spectral decomposition in any eigenbasis**: `f(A) = Σ_k f(E_k) |φ_k⟩⟨φ_k|` for every
orthonormal eigenbasis `φ_k` of `A` with eigenvalues `E_k`. -/
theorem cfc_eq_sum (hA : A.IsHermitian) (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n))
    {E : ι → ℝ} (hb : ∀ k, A *ᵥ WithLp.ofLp (b k) = (E k : 𝕜) • WithLp.ofLp (b k)) (f : ℝ → ℝ) :
    cfc f A = ∑ k, (f (E k) : 𝕜) • vecMulVec (WithLp.ofLp (b k)) (star (WithLp.ofLp (b k))) :=
  eq_sum_of_mulVec_eq b fun k => cfc_mulVec_of_mulVec_eq hA (hb k) f

/-- `e^{zA} = Σ_k e^{zE_k} |φ_k⟩⟨φ_k|` in any orthonormal eigenbasis. -/
theorem exp_smul_eq_sum (hA : A.IsHermitian) (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n))
    {E : ι → ℝ} (hb : ∀ k, A *ᵥ WithLp.ofLp (b k) = (E k : 𝕜) • WithLp.ofLp (b k)) (z : 𝕜) :
    NormedSpace.exp (z • A) =
      ∑ k, NormedSpace.exp (z * E k) • vecMulVec (WithLp.ofLp (b k)) (star (WithLp.ofLp (b k))) :=
  eq_sum_of_mulVec_eq b fun k => exp_smul_mulVec_of_mulVec_eq hA (hb k) z

omit [DecidableEq n] in
/-- `Tr |u⟩⟨u| = ‖u‖²`; for a unit vector it is `1`. -/
lemma trace_vecMulVec_star {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) :
    trace (vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u))) = 1 := by
  have h : inner 𝕜 u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct, trace, dotProduct]
  simp [vecMulVec_apply]

/-- **Trace of a function of a matrix**: `Tr f(A) = Σ_k f(E_k)` in any orthonormal eigenbasis. -/
theorem trace_cfc (hA : A.IsHermitian) (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n))
    {E : ι → ℝ} (hb : ∀ k, A *ᵥ WithLp.ofLp (b k) = (E k : 𝕜) • WithLp.ofLp (b k)) (f : ℝ → ℝ) :
    trace (cfc f A) = ∑ k, (f (E k) : 𝕜) := by
  rw [cfc_eq_sum hA b hb, trace_sum]
  simp_rw [trace_smul, trace_vecMulVec_star (b.orthonormal.1 _), smul_eq_mul, mul_one]

/-- **Expectation values of `f(A)`**: `⟨u, f(A) u⟩ = Σ_k |⟨φ_k, u⟩|² f(E_k)`. -/
theorem dotProduct_cfc_eq_sum (hA : A.IsHermitian) (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n))
    {E : ι → ℝ} (hb : ∀ k, A *ᵥ WithLp.ofLp (b k) = (E k : 𝕜) • WithLp.ofLp (b k)) (f : ℝ → ℝ)
    (u : EuclideanSpace 𝕜 n) :
    star (WithLp.ofLp u) ⬝ᵥ (cfc f A *ᵥ WithLp.ofLp u) =
      ((∑ k, ‖inner 𝕜 (b k) u‖ ^ 2 * f (E k) : ℝ) : 𝕜) := by
  rw [cfc_eq_sum hA b hb, Matrix.sum_mulVec, dotProduct_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, vecMulVec_star_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, ← inner_conj_symm,
    RCLike.conj_mul, RCLike.norm_conj]
  ring

omit [DecidableEq n] in
/-- The expectation value of `A` itself: `⟨u, A u⟩ = Σ_k |⟨φ_k, u⟩|² E_k`. -/
theorem dotProduct_mulVec_eq_sum (hA : A.IsHermitian)
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 n)) {E : ι → ℝ}
    (hb : ∀ k, A *ᵥ WithLp.ofLp (b k) = (E k : 𝕜) • WithLp.ofLp (b k)) (u : EuclideanSpace 𝕜 n) :
    star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) =
      ((∑ k, ‖inner 𝕜 (b k) u‖ ^ 2 * E k : ℝ) : 𝕜) := by
  classical
  have h := dotProduct_cfc_eq_sum hA b hb id u
  rwa [cfc_id ℝ A hA.isSelfAdjoint] at h

/-- **Peierls–Jensen inequality**: for a unit vector `u` and a convex `f`,
`f(⟨u, A u⟩) ≤ ⟨u, f(A) u⟩`. -/
theorem convexOn_le_dotProduct_cfc (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1) :
    f (RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u))) ≤
      RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (cfc f A *ᵥ WithLp.ofLp u)) := by
  have hb := fun i => (show A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i) =
      ((hA.eigenvalues i : ℝ) : 𝕜) • WithLp.ofLp (hA.eigenvectorBasis i) by
    rw [hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  rw [dotProduct_mulVec_eq_sum hA _ hb, dotProduct_cfc_eq_sum hA _ hb, RCLike.ofReal_re,
    RCLike.ofReal_re]
  have hw : ∑ k, ‖inner 𝕜 (hA.eigenvectorBasis k) u‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.sum_sq_norm_inner_right, hu, one_pow]
  have := hf.map_sum_le (t := Finset.univ) (w := fun k => ‖inner 𝕜 (hA.eigenvectorBasis k) u‖ ^ 2)
    (p := hA.eigenvalues) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

/-- **Equality in Peierls–Jensen**: for a strictly convex `f`, `f(⟨u, A u⟩) = ⟨u, f(A) u⟩` forces
`u` to be an eigenvector of `A`, with eigenvalue `⟨u, A u⟩`. -/
theorem mulVec_eq_of_strictConvexOn_eq (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1)
    (heq : f (RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u))) =
      RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (cfc f A *ᵥ WithLp.ofLp u))) :
    A *ᵥ WithLp.ofLp u =
      ((RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)) : ℝ) : 𝕜) • WithLp.ofLp u := by
  set b := hA.eigenvectorBasis
  have hb := fun i => (show A *ᵥ WithLp.ofLp (b i) =
      ((hA.eigenvalues i : ℝ) : 𝕜) • WithLp.ofLp (b i) by
    rw [hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  set w := fun k => ‖inner 𝕜 (b k) u‖ ^ 2
  rw [dotProduct_mulVec_eq_sum hA _ hb, dotProduct_cfc_eq_sum hA _ hb, RCLike.ofReal_re,
    RCLike.ofReal_re] at heq
  rw [dotProduct_mulVec_eq_sum hA _ hb, RCLike.ofReal_re]
  have hw : ∑ k, w k = 1 := by
    simp only [w]; rw [b.sum_sq_norm_inner_right, hu, one_pow]
  have hall := (hf.map_sum_eq_iff' (t := Finset.univ) (w := w) (p := hA.eigenvalues)
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)).mp (by simpa [smul_eq_mul] using heq)
  set m := ∑ k, w k * hA.eigenvalues k
  have hm : ∀ k, inner 𝕜 (b k) u ≠ 0 → hA.eigenvalues k = m := fun k hk => by
    have := hall k (Finset.mem_univ k) (by simp [w, hk])
    simpa [smul_eq_mul] using this
  have hu' : WithLp.ofLp u = ∑ k, inner 𝕜 (b k) u • WithLp.ofLp (b k) := by
    conv_lhs => rw [← b.sum_repr' u]
    simp
  rw [hu', mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, hb k, smul_smul, smul_smul]
  by_cases hk : inner 𝕜 (b k) u = 0
  · simp [hk]
  · rw [hm k hk, mul_comm]

end Matrix.IsHermitian
