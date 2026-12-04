/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QuantumInfo.Entropy.Relative
import QM.Finite.KMS

/-!
# The Gibbs variational principle

For a Hermitian `K`, `β > 0` and every density matrix `ρ`,
`Tr(ρ K) - β⁻¹ S(ρ) ≥ F = -β⁻¹ log Tr e^{-βK}`, with equality only for the Gibbs state. The
entropy is Physlib's von Neumann entropy `Sᵥₙ`.

The proof is elementary. In an eigenbasis `ψ_i` of `ρ` (eigenvalues `r_i`) put
`a_i = ⟨ψ_i, K ψ_i⟩`. The classical Gibbs inequality gives
`β Tr(ρK) - S(ρ) = Σ_i r_i (β a_i + log r_i) ≥ -log Σ_i e^{-βa_i}`, and the Peierls–Jensen
inequality `e^{-βa_i} ≤ ⟨ψ_i, e^{-βK} ψ_i⟩` gives `Σ_i e^{-βa_i} ≤ Z`. In the equality case every
`ψ_i` is an eigenvector of `K` (strict convexity) and `r_i` are the Boltzmann weights, so `ρ` is the
Gibbs state; this is where the strict form of Klein's inequality would otherwise be needed.

## Main results

* `freeEnergy_le` (**B4.6**, Gibbs variational principle): `F ≤ Tr(ρK) - β⁻¹ S(ρ)`.
* `freeEnergy_eq_iff` (**B4.6**, equality case): equality iff `ρ` is the Gibbs state.
* `peierls_bogoliubov` (**B4.7**): `F(K) ≤ F(K₀) + Tr(ρ₀ (K - K₀))` with `ρ₀` the Gibbs state of
  `K₀`; equivalently `log Tr e^{A+B} ≥ log Tr e^{A} + Tr(B e^{A}) / Tr e^{A}`.
-/

namespace QM.Finite

open Matrix
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}

/-! ### Expectation values in an orthonormal basis -/

omit [DecidableEq d] in
/-- `Tr(|u⟩⟨u| A) = ⟨u, A u⟩`. -/
lemma trace_proj_mul (u : EuclideanSpace ℂ d) (A : Matrix d d ℂ) :
    trace (proj u * A) = star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) := by
  rw [trace_mul_comm, proj, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- `Σ_i |ψ_i⟩⟨ψ_i| = 1` for an orthonormal basis. -/
lemma sum_proj_eq_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) : ∑ i, proj (b i) = 1 := by
  have := Matrix.eq_sum_of_mulVec_eq (X := (1 : Matrix d d ℂ)) b (c := fun _ => 1)
    fun k => by simp
  simpa using this.symm

omit [DecidableEq d] in
/-- `Tr A = Σ_i ⟨ψ_i, A ψ_i⟩` in any orthonormal basis. -/
lemma trace_eq_sum_dotProduct {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) (A : Matrix d d ℂ) :
    trace A = ∑ i, star (WithLp.ofLp (b i)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b i)) := by
  classical
  conv_lhs => rw [← Matrix.one_mul A, ← sum_proj_eq_one b]
  rw [Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun i _ => trace_proj_mul _ _

/-! ### The state in its eigenbasis -/

section State

variable (ρ : MState d) {ι : Type*} [Fintype ι]
  (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {r : ι → ℝ}
  (hb : ∀ k, ρ.M.mat *ᵥ WithLp.ofLp (b k) = (r k : ℂ) • WithLp.ofLp (b k))
include hb

/-- `ρ = Σ_k r_k |ψ_k⟩⟨ψ_k|`. -/
lemma MState_eq_sum : ρ.M.mat = ∑ k, (r k : ℂ) • proj (b k) :=
  Matrix.eq_sum_of_mulVec_eq b hb

/-- `Tr(ρ A) = Σ_k r_k ⟨ψ_k, A ψ_k⟩`. -/
lemma trace_MState_mul (A : Matrix d d ℂ) :
    trace (ρ.M.mat * A) =
      ∑ k, (r k : ℂ) * (star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b k))) := by
  rw [MState_eq_sum ρ b hb, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, trace_proj_mul, smul_eq_mul]

/-- The eigenvalues of a density matrix are nonnegative. -/
lemma MState_eigen_nonneg (k : ι) : 0 ≤ r k := by
  have hpsd : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have h := hpsd.dotProduct_mulVec_nonneg (WithLp.ofLp (b k))
  rw [hb k, dotProduct_smul, smul_eq_mul] at h
  have hn : star (WithLp.ofLp (b k)) ⬝ᵥ WithLp.ofLp (b k) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 k]
    simp
  rw [hn, mul_one] at h
  exact_mod_cast h

/-- The eigenvalues of a density matrix add up to one. -/
lemma MState_eigen_sum : ∑ k, r k = 1 := by
  have h := trace_MState_mul ρ b hb 1
  rw [Matrix.mul_one] at h
  have htr : trace ρ.M.mat = 1 := by
    have := ρ.tr
    rw [HermitianMat.trace_eq_re_trace] at this
    refine Complex.ext this ?_
    have hH := ρ.M.H
    rw [hH.trace_eq_sum_eigenvalues]
    simp [Complex.im_sum]
  have hn : ∀ k, star (WithLp.ofLp (b k)) ⬝ᵥ ((1 : Matrix d d ℂ) *ᵥ WithLp.ofLp (b k)) = 1 := by
    intro k
    rw [one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp
  simp only [hn, mul_one] at h
  rw [htr] at h
  exact_mod_cast h.symm

/-- `S(ρ) = Σ_k -r_k log r_k`. -/
lemma Sᵥₙ_eq_sum : Sᵥₙ ρ = ∑ k, Real.negMulLog (r k) := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, HermitianMat.trace_eq_re_trace, HermitianMat.mat_cfc,
    ρ.M.H.trace_cfc b hb, map_sum]
  exact Finset.sum_congr rfl fun k _ => RCLike.ofReal_re _

end State

/-! ### The variational principle -/

/-- `x ↦ e^{-βx}` is strictly convex for `β ≠ 0`. -/
lemma strictConvexOn_exp_neg_mul {β : ℝ} (hβ : β ≠ 0) :
    StrictConvexOn ℝ Set.univ fun x : ℝ => Real.exp (-β * x) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hne : -β * x ≠ -β * y := fun h => hxy (mul_left_cancel₀ (neg_ne_zero.mpr hβ) h)
  have := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne ha hb hab
  simp only [smul_eq_mul] at this ⊢
  convert this using 2
  ring

variable (hK : K.IsHermitian)
include hK

/-- The energies `a_i = ⟨ψ_i, K ψ_i⟩` of the eigenvectors of `ρ`, and the chain of inequalities
`β F ≤ -log Σ_i e^{-βa_i} ≤ β Tr(ρK) - S(ρ)`. -/
private lemma chain [Nonempty d] {β : ℝ} (hβ : 0 < β) (ρ : MState d) :
    let b := ρ.M.H.eigenvectorBasis
    let a := fun i => (star (WithLp.ofLp (b i)) ⬝ᵥ (K *ᵥ WithLp.ofLp (b i))).re
    (∑ i, Real.exp (-β * a i) ≤ partitionFn K β) ∧
      β * (trace (ρ.M.mat * K)).re - Sᵥₙ ρ =
        ∑ i, ρ.M.H.eigenvalues i * (β * a i + Real.log (ρ.M.H.eigenvalues i)) := by
  intro b a
  have hb : ∀ k, ρ.M.mat *ᵥ WithLp.ofLp (b k) =
      ((ρ.M.H.eigenvalues k : ℝ) : ℂ) • WithLp.ofLp (b k) :=
    mulVec_eigenvectorBasis' ρ.M.H
  constructor
  · rw [partitionFn, trace_eq_sum_dotProduct b, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hK.convexOn_le_dotProduct_cfc (strictConvexOn_exp_neg_mul hβ.ne').convexOn
      (b.orthonormal.1 i)
    exact this
  · rw [trace_MState_mul ρ b hb, Sᵥₙ_eq_sum ρ b hb, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Real.negMulLog]
    ring

/-- **B4.6 (Gibbs variational principle)**: for `β > 0` and every density matrix `ρ`,
`F = -β⁻¹ log Tr e^{-βK} ≤ Tr(ρK) - β⁻¹ S(ρ)`. -/
theorem freeEnergy_le [Nonempty d] {β : ℝ} (hβ : 0 < β) (ρ : MState d) :
    freeEnergy K β ≤ (trace (ρ.M.mat * K)).re - β⁻¹ * Sᵥₙ ρ := by
  obtain ⟨h1, h2⟩ := chain hK hβ ρ
  set b := ρ.M.H.eigenvectorBasis
  have hb : ∀ k, ρ.M.mat *ᵥ WithLp.ofLp (b k) =
      ((ρ.M.H.eigenvalues k : ℝ) : ℂ) • WithLp.ofLp (b k) :=
    mulVec_eigenvectorBasis' ρ.M.H
  have hg := Real.neg_log_sum_exp_le (MState_eigen_nonneg ρ b hb) (MState_eigen_sum ρ b hb)
    (fun i => β * (star (WithLp.ofLp (b i)) ⬝ᵥ (K *ᵥ WithLp.ofLp (b i))).re)
  simp only [neg_mul] at h1 hg
  have hpos : 0 < ∑ i, Real.exp (-(β * (star (WithLp.ofLp (b i)) ⬝ᵥ
      (K *ᵥ WithLp.ofLp (b i))).re)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := Real.log_le_log hpos h1
  have e1 : β * freeEnergy K β = -Real.log (partitionFn K β) := by
    rw [freeEnergy]; field_simp
  have e2 : β * ((trace (ρ.M.mat * K)).re - β⁻¹ * Sᵥₙ ρ) =
      β * (trace (ρ.M.mat * K)).re - Sᵥₙ ρ := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hβ
  rw [e1, e2, h2]
  linarith

/-- The Gibbs state attains the bound: `Tr(ρ_β K) - β⁻¹ S(ρ_β) = F`. -/
theorem freeEnergy_gibbsState [Nonempty d] {β : ℝ} (hβ : 0 < β) :
    (trace ((gibbsState hK β).M.mat * K)).re - β⁻¹ * Sᵥₙ (gibbsState hK β) = freeEnergy K β := by
  set b := hK.eigenvectorBasis
  set E := hK.eigenvalues
  have hbK := mulVec_eigenvectorBasis' hK
  set p := fun k => Real.exp (-(β * E k)) / ∑ l, Real.exp (-(β * E l))
  have hb : ∀ k, (gibbsState hK β).M.mat *ᵥ WithLp.ofLp (b k) =
      ((p k : ℝ) : ℂ) • WithLp.ofLp (b k) := by
    intro k
    rw [gibbsState_mat, gibbs, smul_mulVec, boltzmann,
      hK.cfc_mulVec_of_mulVec_eq (E := E k) (hbK k), smul_smul, partitionFn_eq_sum_eigenvalues hK]
    congr 1
    simp only [p, neg_mul]
    push_cast
    rw [mul_comm]
    congr 1
    exact (Complex.ofReal_exp _).trans (by push_cast; rfl)
  have hp0 : ∀ k, 0 ≤ p k := fun k => by positivity
  have hp1 : ∑ k, p k = 1 := by
    simp only [p]
    rw [← Finset.sum_div, div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty).ne']
  have heq := (Real.neg_log_sum_exp_eq_iff hp0 hp1 (fun k => β * E k)).mpr fun k => rfl
  have htr := trace_MState_mul (gibbsState hK β) b hb K
  have hS := Sᵥₙ_eq_sum (gibbsState hK β) b hb
  have hE : ∀ k, star (WithLp.ofLp (b k)) ⬝ᵥ (K *ᵥ WithLp.ofLp (b k)) = (E k : ℂ) := by
    intro k
    rw [hbK k, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp [E]
  simp only [hE] at htr
  have e1 : β * freeEnergy K β = -Real.log (partitionFn K β) := by
    rw [freeEnergy]; field_simp
  rw [partitionFn_eq_sum_eigenvalues hK] at e1
  simp only [neg_mul] at e1
  refine mul_left_cancel₀ hβ.ne' ?_
  rw [e1, heq, mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, htr, hS, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog]
  ring

/-- **B4.6 (equality case)**: `Tr(ρK) - β⁻¹ S(ρ) = F` holds only for the Gibbs state. -/
theorem freeEnergy_eq_iff [Nonempty d] {β : ℝ} (hβ : 0 < β) (ρ : MState d) :
    (trace (ρ.M.mat * K)).re - β⁻¹ * Sᵥₙ ρ = freeEnergy K β ↔ ρ = gibbsState hK β := by
  refine ⟨fun h => ?_, fun h => h ▸ freeEnergy_gibbsState hK hβ⟩
  obtain ⟨h1, h2⟩ := chain hK hβ ρ
  set b := ρ.M.H.eigenvectorBasis
  set r := ρ.M.H.eigenvalues
  set a := fun i => (star (WithLp.ofLp (b i)) ⬝ᵥ (K *ᵥ WithLp.ofLp (b i))).re
  have hb : ∀ k, ρ.M.mat *ᵥ WithLp.ofLp (b k) = ((r k : ℝ) : ℂ) • WithLp.ofLp (b k) :=
    mulVec_eigenvectorBasis' ρ.M.H
  have hr0 := MState_eigen_nonneg ρ b hb
  have hr1 := MState_eigen_sum ρ b hb
  have hg := Real.neg_log_sum_exp_le hr0 hr1 (fun i => β * a i)
  have hpos : 0 < ∑ i, Real.exp (-(β * a i)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [neg_mul] at h1
  have hlog := Real.log_le_log hpos h1
  have e1 : β * freeEnergy K β = -Real.log (partitionFn K β) := by
    rw [freeEnergy]; field_simp
  have e2 : β * ((trace (ρ.M.mat * K)).re - β⁻¹ * Sᵥₙ ρ) =
      β * (trace (ρ.M.mat * K)).re - Sᵥₙ ρ := by field_simp
  have hmain : -Real.log (partitionFn K β) = ∑ i, r i * (β * a i + Real.log (r i)) := by
    rw [← e1, ← h, e2, h2]
  -- both inequalities are equalities
  have hA : -Real.log (∑ i, Real.exp (-(β * a i))) = ∑ i, r i * (β * a i + Real.log (r i)) := by
    linarith
  have hZ : ∑ i, Real.exp (-(β * a i)) = partitionFn K β := by
    have hZpos := partitionFn_pos hK β
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr hZpos) (by linarith)
  have hr := (Real.neg_log_sum_exp_eq_iff hr0 hr1 (fun i => β * a i)).mp hA
  -- every eigenvector of `ρ` is an eigenvector of `K`
  have hterm : ∀ i, Real.exp (-β * a i) =
      (star (WithLp.ofLp (b i)) ⬝ᵥ (boltzmann K β *ᵥ WithLp.ofLp (b i))).re := by
    have hle : ∀ i, Real.exp (-β * a i) ≤
        (star (WithLp.ofLp (b i)) ⬝ᵥ (boltzmann K β *ᵥ WithLp.ofLp (b i))).re := fun i =>
      hK.convexOn_le_dotProduct_cfc (strictConvexOn_exp_neg_mul hβ.ne').convexOn
        (b.orthonormal.1 i)
    have hsum : ∑ i, ((star (WithLp.ofLp (b i)) ⬝ᵥ (boltzmann K β *ᵥ WithLp.ofLp (b i))).re -
        Real.exp (-β * a i)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Complex.re_sum, ← trace_eq_sum_dotProduct b, ← partitionFn,
        ← hZ]
      simp [neg_mul]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)] at hsum
    exact fun i => (sub_eq_zero.mp (hsum i (Finset.mem_univ i))).symm
  have hKb : ∀ i, K *ᵥ WithLp.ofLp (b i) = ((a i : ℝ) : ℂ) • WithLp.ofLp (b i) := fun i =>
    hK.mulVec_eq_of_strictConvexOn_eq (strictConvexOn_exp_neg_mul hβ.ne') (b.orthonormal.1 i)
      (hterm i)
  -- conclusion
  apply MState.ext
  apply Subtype.ext
  change ρ.M.mat = gibbs K β
  rw [MState_eq_sum ρ b hb, gibbs_eq_sum hK b hKb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr i]
  simp only [neg_mul]

/-- **B4.7 (Peierls–Bogoliubov / Gibbs–Bogoliubov inequality)**: for Hermitian `K`, `K₀` and
`β > 0`, `F(K) ≤ F(K₀) + Tr(ρ₀ (K - K₀))` with `ρ₀` the Gibbs state of `K₀`. -/
theorem peierls_bogoliubov [Nonempty d] {K₀ : Matrix d d ℂ} (hK₀ : K₀.IsHermitian) {β : ℝ}
    (hβ : 0 < β) :
    freeEnergy K β ≤ freeEnergy K₀ β + (trace (gibbs K₀ β * (K - K₀))).re := by
  have h := freeEnergy_le hK hβ (gibbsState hK₀ β)
  have h0 := freeEnergy_gibbsState hK₀ hβ
  rw [gibbsState_mat] at h h0
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  linarith

omit hK in
/-- **B4.7, exponential form**: `log Tr e^{A+B} ≥ log Tr e^{A} + Tr(B e^{A}) / Tr e^{A}` for
Hermitian `A`, `B`. -/
theorem log_trace_exp_add_ge [Nonempty d] {A B : Matrix d d ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    Real.log (trace (NormedSpace.exp A)).re + (trace (B * NormedSpace.exp A)).re /
      (trace (NormedSpace.exp A)).re ≤ Real.log (trace (NormedSpace.exp (A + B))).re := by
  have hA' : (-A).IsHermitian := hA.neg
  have hAB : (-(A + B)).IsHermitian := (hA.add hB).neg
  have h := peierls_bogoliubov hAB hA' one_pos
  have hexp : ∀ X : Matrix d d ℂ, X.IsHermitian →
      boltzmann (-X) 1 = NormedSpace.exp X := fun X hX => by
    rw [boltzmann_eq_exp hX.neg]; congr 1; push_cast; simp
  have hZ : ∀ X : Matrix d d ℂ, X.IsHermitian →
      partitionFn (-X) 1 = (trace (NormedSpace.exp X)).re := fun X hX => by
    rw [partitionFn, hexp X hX]
  simp only [freeEnergy, inv_one, neg_mul, one_mul, gibbs, hZ A hA, hZ (A + B) (hA.add hB),
    hexp A hA, Matrix.smul_mul, trace_smul, smul_eq_mul] at h
  rw [show -(A + B) - -A = -B by abel, Matrix.mul_neg, trace_neg, mul_neg, Complex.neg_re,
    trace_mul_comm] at h
  have hZpos : 0 < (trace (NormedSpace.exp A)).re := by
    rw [← hZ A hA]; exact partitionFn_pos hA' 1
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at h
  rw [div_eq_inv_mul]
  linarith

/-! ### The relative entropy to the Gibbs state -/

/-- `log ρ_β = -βK - log Z`. -/
lemma cfc_log_gibbs [Nonempty d] (β : ℝ) :
    cfc Real.log (gibbs K β) = -((β : ℂ) • K) - ((Real.log (partitionFn K β) : ℝ) : ℂ) • 1 := by
  set b := hK.eigenvectorBasis
  have hbK := mulVec_eigenvectorBasis' hK
  set Z := partitionFn K β
  have hZ : 0 < Z := partitionFn_pos hK β
  have hg : ∀ k, gibbs K β *ᵥ WithLp.ofLp (b k) =
      ((Real.exp (-β * hK.eigenvalues k) / Z : ℝ) : ℂ) • WithLp.ofLp (b k) := by
    intro k
    rw [gibbs, smul_mulVec, boltzmann,
      hK.cfc_mulVec_of_mulVec_eq (E := hK.eigenvalues k) (hbK k), smul_smul]
    congr 1
    rw [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    rfl
  have h1 := Matrix.eq_sum_of_mulVec_eq b fun k =>
    (gibbs_isHermitian (K := K) β).cfc_mulVec_of_mulVec_eq (hg k) Real.log
  have h2 := Matrix.eq_sum_of_mulVec_eq (X := -((β : ℂ) • K) - ((Real.log Z : ℝ) : ℂ) • 1) b
    (c := fun k => ((-β * hK.eigenvalues k - Real.log Z : ℝ) : ℂ)) fun k => by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hbK k, smul_smul,
        ← neg_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  exact (Real.log_div (Real.exp_pos _).ne' hZ.ne').trans (by rw [Real.log_exp]; rfl)

/-- **B4.6 (relative-entropy form)**: `Tr(ρK) - β⁻¹ S(ρ) - F = β⁻¹ D(ρ ‖ ρ_β)`, with Physlib's
quantum relative entropy `𝐃`. -/
theorem qRelativeEnt_gibbsState [Nonempty d] {β : ℝ} (hβ : 0 < β) (ρ : MState d) :
    (𝐃(ρ‖gibbsState hK β)).toReal =
      β * ((trace (ρ.M.mat * K)).re - β⁻¹ * Sᵥₙ ρ - freeEnergy K β) := by
  have hns : HermitianMat.NonSingular (gibbsState hK β).M :=
    HermitianMat.nonSingular_of_posDef (gibbs_posDef hK β)
  have hker : (gibbsState hK β).M.ker ≤ ρ.M.ker := by
    rw [HermitianMat.nonSingular_ker_bot]; exact bot_le
  have hD := qRelativeEnt_ker hker
  have hne : 𝐃(ρ‖gibbsState hK β) ≠ ⊤ := qRelativeEnt_ne_top
  rw [← EReal.coe_ennreal_toReal hne] at hD
  have hD' := EReal.coe_eq_coe_iff.mp hD
  rw [hD', inner_sub_right, real_inner_comm, ← neg_neg (inner ℝ ρ.M.log ρ.M),
    ← Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_eq_re_trace]
  have hlog : (gibbsState hK β).M.log.mat = cfc Real.log (gibbs K β) := by
    rw [HermitianMat.log, HermitianMat.mat_cfc]; rfl
  rw [hlog, cfc_log_gibbs hK β, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_neg, trace_smul, trace_smul]
  have htr : trace ρ.M.mat = 1 := by
    have := ρ.tr
    rw [HermitianMat.trace_eq_re_trace] at this
    refine Complex.ext this ?_
    rw [ρ.M.H.trace_eq_sum_eigenvalues]
    simp [Complex.im_sum]
  rw [htr]
  have e1 : β * freeEnergy K β = -Real.log (partitionFn K β) := by
    rw [freeEnergy]; field_simp
  rw [mul_sub, e1, mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  simp only [smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.sub_re, Complex.neg_re,
    Complex.re_ofReal_mul]
  rw [Complex.ofReal_re]
  ring

/-- **Strict Klein inequality for Gibbs states**: `D(ρ ‖ ρ_β) = 0` only for `ρ = ρ_β`. -/
theorem qRelativeEnt_gibbsState_eq_zero_iff [Nonempty d] {β : ℝ} (hβ : 0 < β) (ρ : MState d) :
    𝐃(ρ‖gibbsState hK β) = 0 ↔ ρ = gibbsState hK β := by
  have hne : 𝐃(ρ‖gibbsState hK β) ≠ ⊤ := by
    have : HermitianMat.NonSingular (gibbsState hK β).M :=
      HermitianMat.nonSingular_of_posDef (gibbs_posDef hK β)
    exact qRelativeEnt_ne_top
  rw [← freeEnergy_eq_iff hK hβ]
  constructor
  · intro h
    have h0 := qRelativeEnt_gibbsState hK hβ ρ
    rw [h, ENNReal.toReal_zero] at h0
    have := (mul_eq_zero.mp h0.symm).resolve_left hβ.ne'
    linarith
  · intro h
    have h0 := qRelativeEnt_gibbsState hK hβ ρ
    rw [h, sub_self, mul_zero] at h0
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hne

end QM.Finite
