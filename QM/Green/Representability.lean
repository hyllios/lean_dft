/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.SelfEnergy
import QM.ManyBody.HartreeFock

/-!
# Representability of the one-body Green's function

Which matrix-valued functions `G(z)` are Green's functions of an `N`-particle state? This file
defines the representable sets and proves the general necessary conditions.

* **N-representable** (`IsNRepGreen`, `IsNRepGreenPure`): `G` is the Green's function of an
  `N`-particle eigenstate (or an ensemble of them) of *some* Hermitian, number-conserving `H`.
* **V-representable** (`IsVRepGreen`, `IsVRepGreenEq`): `G` comes from `N`-particle ground states of
  `h + V` for a *fixed* two-body interaction `V` and some Hermitian `h`. `IsVRepGreen` allows any
  ensemble of ground states, `IsVRepGreenEq` only the equal-weight ensemble over the whole ground
  space (the zero-temperature limit of the Gibbs state).

The sector machinery: a number-conserving Hermitian `H` is block diagonal in the particle number, so
each sector has an orthonormal basis of eigenvectors of `H` (`sectorBasis`). Since `c_j† Ψ` lies in
the `(N+1)`-particle sector and `c_i Ψ` in the `(N-1)`-particle sector, the Lehmann representation
can be written with these bases.

## Main definitions

* `IsNumConserving H`: `[H, N̂] = 0`.
* `IsNGround H N Ψ`: `Ψ` is an `N`-particle eigenstate of lowest energy among `N`-particle states.
* `IsNRepGreenPure`, `IsNRepGreen`, `IsVRepGreen`, `IsVRepGreenEq` (`IsVRepGreenEqBy`: represented
  by a given `h`).

## Main results

* `apply_eq_zero_of_card_ne`: a number-conserving operator does not connect different sectors.
* `inner_evol_eq_sector_sum`: the time evolution of a vector in one sector, in a sector eigenbasis.
* `greenMat_eq_sector` (**N2**): the Green's function of an `N`-particle eigenstate is a sum of
  `choose M (N+1)` particle poles and `choose M (N-1)` hole poles, each with a rank-one weight.
* `sum_hole_weight`, `sum_particle_weight` (**N1**): the hole weights add up to `γᵀ`, the
  particle weights to `1 - γᵀ`.
* `isNumConserving_of_apply`, `isNumConserving_ham`: block-diagonal operators and `h + V` conserve
  the particle number.
* `greenMat_smul_state`, `phase_of_unit`, `greenEns_of_phases`, `greenEns_single`: phases and
  single-state ensembles.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody
open scoped ComplexOrder

variable {M : ℕ}

/-! ### Number conservation -/

/-- `H` conserves the particle number: `[H, N̂] = 0`. -/
def IsNumConserving (H : FockOp M) : Prop := Commute H numTot

lemma numTot_apply (s t : Finset (Fin M)) :
    (numTot : FockOp M) s t = if s = t then (s.card : ℂ) else 0 := by
  have h := congrFun (numTot_mulVec_single t) s
  rw [mulVec_single_one] at h
  simp only [col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  rw [h]
  split_ifs with h1 <;> simp [h1]

/-- A number-conserving operator does not connect configurations with different particle numbers. -/
theorem apply_eq_zero_of_card_ne {H : FockOp M} (hH : IsNumConserving H) {s t : Finset (Fin M)}
    (hst : s.card ≠ t.card) : H s t = 0 := by
  have h : (H * numTot : FockOp M) s t = (numTot * H : FockOp M) s t := by rw [hH.eq]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single t, Finset.sum_eq_single s] at h
  · rw [numTot_apply, numTot_apply, ite_eq_left rfl, ite_eq_left rfl] at h
    have : ((t.card : ℂ) - s.card) * H s t = 0 := by rw [sub_mul, mul_comm, h]; ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (by exact_mod_cast (sub_eq_zero.mp h0).symm) hst
    · exact h0
  · intro b _ hb; rw [numTot_apply, ite_eq_right (Ne.symm hb), zero_mul]
  · simp
  · intro b _ hb; rw [numTot_apply, ite_eq_right hb, mul_zero]
  · simp
/-! ### Sector eigenbases -/

section Sector

variable (P : Finset (Fin M) → Prop) [DecidablePred P]

/-- Extension by zero of a vector on the configurations in `P`. -/
noncomputable def sectorVec (v : {s // P s} → ℂ) : Fock M :=
  WithLp.toLp 2 fun s => if h : P s then v ⟨s, h⟩ else 0

variable {P}

lemma sectorVec_apply (v : {s // P s} → ℂ) (s : Finset (Fin M)) :
    sectorVec P v s = if h : P s then v ⟨s, h⟩ else 0 := rfl

lemma inner_sectorVec (v : {s // P s} → ℂ) (u : Fock M) :
    inner ℂ (sectorVec P v) u = ∑ a : {s // P s}, star (v a) * u a.1 := by
  rw [PiLp.inner_apply, ← Fintype.sum_subtype_add_sum_subtype P]
  have h0 : ∑ a : {s // ¬P s}, inner ℂ (sectorVec P v a.1) (u a.1) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [sectorVec_apply, a.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [sectorVec_apply, a.2, mul_comm]

variable {H : FockOp M}

/-- The eigenvectors of the block of `H` on the configurations in `P`, extended by zero. -/
noncomputable def sectorBasis (hH : H.IsHermitian) (P : Finset (Fin M) → Prop) [DecidablePred P]
    (a : {s // P s}) : Fock M :=
  sectorVec P ⇑((hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))).eigenvectorBasis a)

/-- The corresponding eigenvalues. -/
noncomputable def sectorEnergy (hH : H.IsHermitian) (P : Finset (Fin M) → Prop) [DecidablePred P]
    (a : {s // P s}) : ℝ :=
  (hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))).eigenvalues a

/-- If `H` does not connect `P` with its complement, the sector eigenvectors are eigenvectors of
`H`. -/
theorem toFockCLM_sectorBasis (hH : H.IsHermitian)
    (hblk : ∀ s t, ¬(P s ↔ P t) → H s t = 0) (a : {s // P s}) :
    toFockCLM H (sectorBasis hH P a) = (sectorEnergy hH P a : ℂ) • sectorBasis hH P a := by
  set hS := hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))
  set v := hS.eigenvectorBasis a
  have hv := hS.mulVec_eigenvectorBasis a
  change toFockCLM H (WithLp.toLp 2 (WithLp.ofLp (sectorBasis hH P a))) = _
  rw [toEuclideanCLM_toLp]
  ext u
  simp only [PiLp.smul_apply, smul_eq_mul]
  change (H *ᵥ fun s => if h : P s then v ⟨s, h⟩ else 0) u = _ * (if h : P u then v ⟨u, h⟩ else 0)
  rw [mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype P]
  have h0 : ∑ b : {s // ¬P s}, H u b.1 * (if h : P b.1 then v ⟨b.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [b.2]
  rw [h0, add_zero]
  by_cases hu : P u
  · have := congrFun hv ⟨u, hu⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at this
    simp only [hu, dite_true]
    convert this using 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [b.2, dite_true]
      rfl
    · rfl
  · simp only [hu, dite_false, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hblk u b.1 (fun h => hu (h.mpr b.2)), zero_mul]

lemma inner_sectorBasis (hH : H.IsHermitian) (a b : {s // P s}) :
    inner ℂ (sectorBasis hH P a) (sectorBasis hH P b) = if a = b then 1 else 0 := by
  set hS := hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))
  rw [sectorBasis, inner_sectorVec]
  have := hS.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at this
  rw [← this a b, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [sectorBasis, sectorVec_apply, c.2, mul_comm]

/-- **Completeness in a sector**: a vector supported on `P` is the sum of its components along the
sector eigenvectors. -/
theorem sum_sectorBasis (hH : H.IsHermitian) {u : Fock M} (hu : ∀ s, ¬P s → u s = 0) :
    ∑ a, inner ℂ (sectorBasis hH P a) u • sectorBasis hH P a = u := by
  set hS := hH.submatrix (Subtype.val : {s // P s} → Finset (Fin M))
  set u' : EuclideanSpace ℂ {s // P s} := WithLp.toLp 2 fun a => u a.1
  have hrep := hS.eigenvectorBasis.sum_repr' u'
  have hin : ∀ a, inner ℂ (sectorBasis hH P a) u = inner ℂ (hS.eigenvectorBasis a) u' := by
    intro a
    rw [sectorBasis, inner_sectorVec, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [u', mul_comm]
  ext s
  simp only [hin]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hs : P s
  · have := congrArg (fun x : EuclideanSpace ℂ {s // P s} => x ⟨s, hs⟩) hrep
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      u'] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sectorBasis, sectorVec_apply, hs]
    left; rfl
  · rw [hu s hs]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [sectorBasis, sectorVec_apply, hs]

/-- **Time evolution in a sector**: for `b` supported on `P`,
`⟨a, e^{-iHt} b⟩ = Σ_c ⟨a, χ_c⟩ ⟨χ_c, b⟩ e^{-iE_c t}` with the sector eigenvectors `χ_c`. -/
theorem inner_evol_eq_sector_sum (hH : H.IsHermitian)
    (hblk : ∀ s t, ¬(P s ↔ P t) → H s t = 0) (t : ℝ) (a : Fock M) {b : Fock M}
    (hb : ∀ s, ¬P s → b s = 0) :
    inner ℂ a (evol H t b) = ∑ c, inner ℂ a (sectorBasis hH P c) *
      inner ℂ (sectorBasis hH P c) b * Complex.exp (-(t : ℂ) * I * sectorEnergy hH P c) := by
  conv_lhs => rw [← sum_sectorBasis hH hb]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, evol_apply_of_eigen (toFockCLM_sectorBasis hH hblk c), smul_smul,
    inner_smul_right]
  ring

end Sector

/-! ### Particle-number sectors of `c_j† Ψ` and `c_i Ψ` -/

lemma isNState_apply_eq_zero {N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) {s : Finset (Fin M)}
    (hs : s.card ≠ N) : Ψ s = 0 := by
  have h := congrArg (fun v : Fock M => v s) hΨ.2
  simp only [numTotOp, ofLp_toEuclideanCLM, numTot_mulVec, PiLp.smul_apply, smul_eq_mul] at h
  have : ((s.card : ℂ) - N) * Ψ s = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h0) hs
  · exact h0

lemma creOp_apply_eq_zero {N : ℕ} {v : Fock M} (hv : ∀ s, s.card ≠ N → v s = 0) (j : Fin M)
    {t : Finset (Fin M)} (ht : t.card ≠ N + 1) : creOp j v t = 0 := by
  change (cre j *ᵥ v.ofLp) t = 0
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [cre]
  split_ifs with h
  · rw [hv s, mul_zero]
    intro hs; apply ht; rw [h.2, Finset.card_insert_of_notMem h.1, hs]
  · rw [zero_mul]

lemma annOp_apply_eq_zero {N : ℕ} {v : Fock M} (hv : ∀ s, s.card ≠ N → v s = 0) (i : Fin M)
    {t : Finset (Fin M)} (ht : t.card + 1 ≠ N) : annOp i v t = 0 := by
  change (ann i *ᵥ v.ofLp) t = 0
  rw [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ann_apply]
  split_ifs with h
  · rw [hv s, mul_zero]
    intro hs; apply ht; rw [← hs, h.2, Finset.card_insert_of_notMem h.1]
  · rw [zero_mul]

lemma blk_card {H : FockOp M} (hH : IsNumConserving H) (K : ℕ) :
    ∀ s t : Finset (Fin M), ¬(s.card = K ↔ t.card = K) → H s t = 0 := by
  intro s t hst
  refine apply_eq_zero_of_card_ne hH fun h => hst ?_
  rw [h]

lemma blk_card_succ {H : FockOp M} (hH : IsNumConserving H) (N : ℕ) :
    ∀ s t : Finset (Fin M), ¬(s.card + 1 = N ↔ t.card + 1 = N) → H s t = 0 := by
  intro s t hst
  refine apply_eq_zero_of_card_ne hH fun h => hst ?_
  rw [h]

/-! ### The Lehmann representation in sector eigenbases -/

section SectorLehmann

variable {H : FockOp M} (hH : H.IsHermitian) (N : ℕ) (Ψ : Fock M)

/-- The particle amplitudes `x_a(i) = ⟨χ_a, c_i† Ψ⟩` along the `(N+1)`-particle eigenvectors. -/
noncomputable def partVec (a : {s : Finset (Fin M) // s.card = N + 1}) : Fin M → ℂ :=
  fun i => inner ℂ (sectorBasis hH (fun s => s.card = N + 1) a) (creOp i Ψ)

/-- The hole amplitudes `y_b(i) = ⟨χ_b, c_i Ψ⟩` along the `(N-1)`-particle eigenvectors. -/
noncomputable def holeVec (b : {s : Finset (Fin M) // s.card + 1 = N}) : Fin M → ℂ :=
  fun i => inner ℂ (sectorBasis hH (fun s => s.card + 1 = N) b) (annOp i Ψ)

variable {hH N Ψ}

/-- **N2 in time**: for an `N`-particle eigenstate of a number-conserving `H`, the retarded Green's
function is a sum over the `(N+1)`- and `(N-1)`-particle sector eigenvectors. -/
theorem greenRet_eq_sector (hcons : IsNumConserving H) (hN : IsNState N Ψ) {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) (i j : Fin M) {t : ℝ} (ht : 0 < t) :
    greenRet H Ψ i j t = -I * ((∑ a, star (partVec hH N Ψ a i) * partVec hH N Ψ a j *
        Complex.exp (-I * ((sectorEnergy hH (fun s => s.card = N + 1) a - E₀ : ℝ) : ℂ) * t)) +
      ∑ b, holeVec hH N Ψ b i * star (holeVec hH N Ψ b j) *
        Complex.exp (-I * ((E₀ - sectorEnergy hH (fun s => s.card + 1 = N) b : ℝ) : ℂ) * t)) := by
  have hsupp : ∀ s, s.card ≠ N → Ψ s = 0 := fun s hs => isNState_apply_eq_zero hN hs
  have hT1 : inner ℂ Ψ (evol H (-t) (annOp i (evol H t (creOp j Ψ)))) =
      ∑ a, star (partVec hH N Ψ a i) * partVec hH N Ψ a j *
        Complex.exp (-I * ((sectorEnergy hH (fun s => s.card = N + 1) a - E₀ : ℝ) : ℂ) * t) := by
    rw [inner_evol_of_eigen hH hΨ, inner_annOp,
      inner_evol_eq_sector_sum hH (blk_card hcons (N + 1)) t _
        (fun s hs => creOp_apply_eq_zero hsupp j hs), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [partVec]
    rw [← inner_conj_symm (creOp i Ψ), Complex.star_def,
      show ∀ X Y A B : ℂ, Complex.exp A * (X * Y * Complex.exp B) = X * Y * Complex.exp (A + B)
        from fun X Y A B => by rw [Complex.exp_add]; ring]
    congr 2
    push_cast; ring
  have hT2 : inner ℂ Ψ (creOp j (evol H (-t) (annOp i (evol H t Ψ)))) =
      ∑ b, holeVec hH N Ψ b i * star (holeVec hH N Ψ b j) *
        Complex.exp (-I * ((E₀ - sectorEnergy hH (fun s => s.card + 1 = N) b : ℝ) : ℂ) * t) := by
    rw [inner_creOp, evol_apply_of_eigen hΨ, map_smul,
      inner_evol_eq_sector_sum hH (blk_card_succ hcons N) (-t) _
        (fun s hs => by rw [PiLp.smul_apply, annOp_apply_eq_zero hsupp i hs, smul_zero]),
      Finset.sum_congr rfl]
    intro b _
    simp only [holeVec]
    rw [inner_smul_right, ← inner_conj_symm (annOp j Ψ), Complex.star_def,
      show ∀ X Y A B : ℂ, X * (Complex.exp A * Y) * Complex.exp B = Y * X * Complex.exp (B + A)
        from fun X Y A B => by rw [Complex.exp_add]; ring]
    congr 2
    push_cast; ring
  rw [greenRet, ite_eq_left ht, ← hT1, ← hT2, ← inner_add_right]
  simp only [heis, _root_.add_apply, mul_apply_eq_comp]

/-- **N2 (pole counting)**: the Green's function of an `N`-particle eigenstate of a
number-conserving `H` has one particle pole per `(N+1)`-particle sector eigenvector and one hole
pole per `(N-1)`-particle sector eigenvector, each with a rank-one positive semidefinite weight.
There are `choose M (N+1)` and `choose M (N-1)` of them (`card_sector`, `card_sector_pred`). -/
theorem greenMat_eq_sector (hcons : IsNumConserving H) (hN : IsNState N Ψ) {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) {z : ℂ} (hz : 0 < z.im) :
    greenMat H Ψ z =
      (∑ a, (z - ((sectorEnergy hH (fun s => s.card = N + 1) a - E₀ : ℝ) : ℂ))⁻¹ •
        vecMulVec (star (partVec hH N Ψ a)) (partVec hH N Ψ a)) +
      ∑ b, (z - ((E₀ - sectorEnergy hH (fun s => s.card + 1 = N) b : ℝ) : ℂ))⁻¹ •
        vecMulVec (holeVec hH N Ψ b) (star (holeVec hH N Ψ b)) := by
  ext i j
  rw [greenMat, of_apply]
  set w : {s : Finset (Fin M) // s.card = N + 1} ⊕ {s : Finset (Fin M) // s.card + 1 = N} → ℂ :=
    fun k => match k with
      | .inl a => star (partVec hH N Ψ a i) * partVec hH N Ψ a j
      | .inr b => holeVec hH N Ψ b i * star (holeVec hH N Ψ b j)
  set ω : {s : Finset (Fin M) // s.card = N + 1} ⊕ {s : Finset (Fin M) // s.card + 1 = N} → ℝ :=
    fun k => match k with
      | .inl a => sectorEnergy hH (fun s => s.card = N + 1) a - E₀
      | .inr b => E₀ - sectorEnergy hH (fun s => s.card + 1 = N) b
  rw [greenZ_eq_sum_of_greenRet w ω (fun t ht => ?_) hz]
  · rw [Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    simp only [w, ω, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, div_eq_inv_mul]
  · rw [greenRet_eq_sector hcons hN hΨ i j ht, Fintype.sum_sum_type]

/-- **N1 (holes)**: the hole weights add up to `γᵀ`, `Σ_b y_b y_b† = γᵀ`. -/
theorem sum_hole_weight (hN : IsNState N Ψ) :
    ∑ b, vecMulVec (holeVec hH N Ψ b) (star (holeVec hH N Ψ b)) = (rdm1 Ψ)ᵀ := by
  have hsupp : ∀ s, s.card ≠ N → Ψ s = 0 := fun s hs => isNState_apply_eq_zero hN hs
  ext i j
  rw [Matrix.sum_apply, transpose_apply, rdm1, inner_creOp]
  conv_rhs => rw [← sum_sectorBasis hH (P := fun s => s.card + 1 = N)
    (fun s hs => annOp_apply_eq_zero hsupp i hs)]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_smul_right, vecMulVec_apply, Pi.star_apply, holeVec, holeVec, Complex.star_def,
    inner_conj_symm]

/-- **N1 (particles)**: the particle weights add up to `1 - γᵀ`. -/
theorem sum_particle_weight (hN : IsNState N Ψ) :
    ∑ a, vecMulVec (star (partVec hH N Ψ a)) (partVec hH N Ψ a) = 1 - (rdm1 Ψ)ᵀ := by
  have hsupp : ∀ s, s.card ≠ N → Ψ s = 0 := fun s hs => isNState_apply_eq_zero hN hs
  ext i j
  have hsum : ∑ a, star (partVec hH N Ψ a i) * partVec hH N Ψ a j =
      inner ℂ (creOp i Ψ) (creOp j Ψ) := by
    conv_rhs => rw [← sum_sectorBasis hH (P := fun s => s.card = N + 1)
      (fun s hs => creOp_apply_eq_zero hsupp j hs)]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_smul_right, partVec, partVec, ← inner_conj_symm (creOp i Ψ), Complex.star_def,
      mul_comm]
  rw [Matrix.sum_apply]
  simp only [vecMulVec_apply, Pi.star_apply]
  rw [hsum, ← inner_annOp]
  have h := congrArg (fun T : Fock M →L[ℂ] Fock M => T Ψ) (annOp_mul_creOp_add i j)
  simp only [_root_.add_apply, mul_apply_eq_comp] at h
  have h2 : inner ℂ Ψ (annOp i (creOp j Ψ)) =
      inner ℂ Ψ ((if i = j then (1 : Fock M →L[ℂ] Fock M) else 0) Ψ) -
        inner ℂ Ψ (creOp j (annOp i Ψ)) := by
    rw [← h, inner_add_right]; ring
  rw [h2, Matrix.sub_apply, transpose_apply, rdm1, Matrix.one_apply]
  congr 1
  split_ifs
  · rw [_root_.one_apply_eq_self, inner_self_eq_norm_sq_to_K, hN.1]; simp
  · simp

end SectorLehmann

/-- The `K`-particle sector has `choose M K` configurations. -/
lemma card_sector (K : ℕ) : Fintype.card {s : Finset (Fin M) // s.card = K} = M.choose K := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- The `(N-1)`-particle sector has `choose M (N-1)` configurations (none for `N = 0`). -/
lemma card_sector_pred {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card {s : Finset (Fin M) // s.card + 1 = N} = M.choose (N - 1) := by
  rw [← card_sector]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun s => by omega)

/-! ### Representable Green's functions -/

/-- `Ψ` is an `N`-particle ground state of `H` with energy `E`: an `N`-particle eigenstate whose
energy is the lowest among `N`-particle states. -/
def IsNGround (H : FockOp M) (N : ℕ) (Ψ : Fock M) (E : ℝ) : Prop :=
  IsNState N Ψ ∧ toFockCLM H Ψ = (E : ℂ) • Ψ ∧
    ∀ Φ, IsNState N Φ → E ≤ (inner ℂ Φ (toFockCLM H Φ)).re

/-- **N-representable (pure)**: `G` is the Green's function of an `N`-particle eigenstate of some
Hermitian, number-conserving `H`. -/
def IsNRepGreenPure (N : ℕ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ H : FockOp M, H.IsHermitian ∧ IsNumConserving H ∧ ∃ (Ψ : Fock M) (E : ℝ),
    IsNState N Ψ ∧ toFockCLM H Ψ = (E : ℂ) • Ψ ∧ ∀ z, 0 < z.im → G z = greenMat H Ψ z

/-- **N-representable**: `G` is the Green's function of an ensemble of `N`-particle eigenstates of
some Hermitian, number-conserving `H`. -/
def IsNRepGreen (N : ℕ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ H : FockOp M, H.IsHermitian ∧ IsNumConserving H ∧
    ∃ (n : ℕ) (w : Fin n → ℝ) (Ψ : Fin n → Fock M) (E : Fin n → ℝ),
      IsNEnsemble N w Ψ ∧ (∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k) ∧
        ∀ z, 0 < z.im → G z = greenEns H w Ψ z

/-- **V-representable (any ground-state ensemble)**: `G` is the Green's function of an ensemble of
`N`-particle ground states of `h + V` for some Hermitian `h`, with the interaction `V` fixed. -/
def IsVRepGreen (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (N : ℕ)
    (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ h : Matrix (Fin M) (Fin M) ℂ, h.IsHermitian ∧
    ∃ (n : ℕ) (w : Fin n → ℝ) (Ψ : Fin n → Fock M) (E : ℝ),
      IsNEnsemble N w Ψ ∧ (∀ k, IsNGround (ham h V) N (Ψ k) E) ∧
        ∀ z, 0 < z.im → G z = greenEns (ham h V) w Ψ z

/-- `G` is the Green's function of the equal-weight mixture of an orthonormal basis of the whole
`N`-particle ground space of `h + V` (the zero-temperature limit of the Gibbs state). -/
def IsVRepGreenEqBy (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (N : ℕ)
    (h : Matrix (Fin M) (Fin M) ℂ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  h.IsHermitian ∧ ∃ (n : ℕ) (Ψ : Fin n → Fock M) (E : ℝ), 0 < n ∧
    Orthonormal ℂ Ψ ∧ (∀ k, IsNGround (ham h V) N (Ψ k) E) ∧
    (∀ Φ, IsNGround (ham h V) N Φ E → Φ ∈ Submodule.span ℂ (Set.range Ψ)) ∧
      ∀ z, 0 < z.im → G z = greenEns (ham h V) (fun _ => (n : ℝ)⁻¹) Ψ z

/-- **V-representable (equal-weight ensemble)**: as `IsVRepGreen`, but the ensemble is the
equal-weight mixture of an orthonormal basis of the whole `N`-particle ground space (the
zero-temperature limit of the Gibbs state). -/
def IsVRepGreenEq (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (N : ℕ)
    (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ h, IsVRepGreenEqBy V N h G

/-! ### Number conservation -/

/-- Conversely to `apply_eq_zero_of_card_ne`: an operator that does not connect different
particle numbers conserves the particle number. -/
lemma isNumConserving_of_apply {H : FockOp M}
    (h : ∀ s t : Finset (Fin M), s.card ≠ t.card → H s t = 0) : IsNumConserving H := by
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single t, Finset.sum_eq_single s]
  · rw [numTot_apply, numTot_apply, ite_eq_left rfl, ite_eq_left rfl]
    by_cases hst : s.card = t.card
    · rw [hst, mul_comm]
    · rw [h s t hst]; ring
  · intro b _ hb; rw [numTot_apply, ite_eq_right (Ne.symm hb), zero_mul]
  · simp
  · intro b _ hb; rw [numTot_apply, ite_eq_right hb, mul_zero]
  · simp

/-- `N̂ c_j† = c_j† N̂ + c_j†`. -/
lemma numTot_mul_cre (j : Fin M) : numTot * cre j = cre j * numTot + cre j := by
  have h := congrArg conjTranspose (numTot_mul_ann (M := M) j)
  simp only [conjTranspose_mul, conjTranspose_sub, ann, conjTranspose_conjTranspose,
    numTot_isHermitian.eq] at h
  rw [h]; abel

/-- Shifts of the particle number add up under products. -/
lemma mul_shift {R : Type*} [Ring R] {N x y : R} {a b : ℤ} (hx : N * x = x * N + (a : R) * x)
    (hy : N * y = y * N + (b : R) * y) :
    N * (x * y) = (x * y) * N + ((a + b : ℤ) : R) * (x * y) := by
  have hc : x * ((b : R) * y) = (b : R) * (x * y) := by
    rw [← mul_assoc, ← (Int.cast_commute b x).eq, mul_assoc]
  rw [← mul_assoc, hx, add_mul, mul_assoc, hy, mul_add, hc, Int.cast_add, add_mul, ← mul_assoc,
    ← mul_assoc, ← mul_assoc]
  abel

lemma commute_numTot_of_shift {X : FockOp M} {d : ℤ} (hd : d = 0)
    (h : numTot * X = X * numTot + (d : FockOp M) * X) : Commute X numTot := by
  rw [hd, Int.cast_zero, zero_mul, add_zero] at h
  exact h.symm

/-- `h + V` conserves the particle number. -/
theorem isNumConserving_ham (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : IsNumConserving (ham h V) := by
  have hc : ∀ i, numTot * cre i = cre i * numTot + ((1 : ℤ) : FockOp M) * cre i := by
    intro i; rw [numTot_mul_cre, Int.cast_one, one_mul]
  have ha : ∀ i, numTot * ann i = ann i * numTot + ((-1 : ℤ) : FockOp M) * ann i := by
    intro i; rw [numTot_mul_ann, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg]
  unfold IsNumConserving ham oneBody twoBody
  refine Commute.add_left (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    (commute_numTot_of_shift (by norm_num) (mul_shift (hc i) (ha j))).smul_left _)
    ((Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      Commute.sum_left _ _ _ fun k _ => Commute.sum_left _ _ _ fun l _ =>
        (commute_numTot_of_shift (by norm_num)
          (mul_shift (mul_shift (mul_shift (hc i) (hc j)) (ha l)) (ha k))).smul_left _).smul_left _)

lemma coe_re_of_isHermitian {H : FockOp M} (hH : H.IsHermitian) (s : Finset (Fin M)) :
    (((H s s).re : ℝ) : ℂ) = H s s := by
  have h := hH.apply s s
  rw [Complex.star_def] at h
  exact Complex.conj_eq_iff_re.mp h

/-! ### Phases and single-state ensembles -/

/-- `G` is quadratic in the state: `G[cΨ] = |c|² G[Ψ]`. -/
lemma greenMat_smul_state (H : FockOp M) (c : ℂ) (Ψ : Fock M) (z : ℂ) :
    greenMat H (c • Ψ) z = (star c * c) • greenMat H Ψ z := by
  have hR : ∀ i j t, greenRet H (c • Ψ) i j t = (star c * c) * greenRet H Ψ i j t := by
    intro i j t
    simp only [greenRet]
    split_ifs
    · rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]; ring
    · simp
  ext i j
  simp only [greenMat, of_apply, greenZ, hR, Matrix.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  congr 1; funext t; ring

/-- An ensemble of phase multiples of one state has that state's Green's function. -/
lemma greenEns_of_phases {n : ℕ} {H : FockOp M} {w : Fin n → ℝ} {Ψ : Fin n → Fock M}
    {Φ : Fock M} (hw : ∑ k, w k = 1) (hΨ : ∀ k, ∃ c : ℂ, star c * c = 1 ∧ Ψ k = c • Φ) (z : ℂ) :
    greenEns H w Ψ z = greenMat H Φ z := by
  rw [greenEns]
  have : ∀ k, (w k : ℂ) • greenMat H (Ψ k) z = (w k : ℂ) • greenMat H Φ z := by
    intro k
    obtain ⟨c, hc, hk⟩ := hΨ k
    rw [hk, greenMat_smul_state, hc, one_smul]
  simp_rw [this]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_smul]

lemma phase_of_unit {Ψ Φ : Fock M} {c : ℂ} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1)
    (h : Ψ = c • Φ) : star c * c = 1 := by
  have hn : ‖c‖ = 1 := by rw [h, norm_smul, hΦ, mul_one] at hΨ; exact hΨ
  rw [Complex.star_def, Complex.conj_mul', hn]; simp

lemma eigen_of_smul {H : FockOp M} {Φ : Fock M} {c : ℂ} {E : ℝ} (hc : c ≠ 0)
    (h : toFockCLM H (c • Φ) = (E : ℂ) • (c • Φ)) : toFockCLM H Φ = (E : ℂ) • Φ := by
  rw [map_smul, smul_comm] at h
  exact smul_right_injective _ hc h

lemma rdm1_smul (c : ℂ) (Ψ : Fock M) : rdm1 (c • Ψ) = (star c * c) • rdm1 Ψ := by
  ext i j
  simp only [rdm1, map_smul, inner_smul_left, inner_smul_right, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def]
  ring

lemma rdm1Ens_single (Ψ : Fock M) : rdm1Ens ![(1 : ℝ)] ![Ψ] = rdm1 Ψ := by
  simp [rdm1Ens]

/-- An ensemble with one state. -/
lemma isNEnsemble_single {N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) :
    IsNEnsemble N ![(1 : ℝ)] ![Ψ] :=
  ⟨fun _ => by simp, by simp, fun k => by fin_cases k; exact hΨ⟩

lemma greenEns_single (H : FockOp M) (Ψ : Fock M) (z : ℂ) :
    greenEns H ![(1 : ℝ)] ![Ψ] z = greenMat H Ψ z := by
  simp [greenEns]

lemma IsVRepGreenEqBy.congr {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {N : ℕ}
    {h : Matrix (Fin M) (Fin M) ℂ} {G G' : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hG : IsVRepGreenEqBy V N h G) (heq : ∀ z : ℂ, 0 < z.im → G z = G' z) :
    IsVRepGreenEqBy V N h G' := by
  obtain ⟨hh, n, Ψ, E, hn, hon, hgr, hsp, hGz⟩ := hG
  exact ⟨hh, n, Ψ, E, hn, hon, hgr, hsp, fun z hz => (heq z hz).symm.trans (hGz z hz)⟩

end QM.Green
