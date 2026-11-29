/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction
import QM.Green.Explicit

/-!
# Thermal Green's functions and a Mermin-type uniqueness theorem

A grand-canonical Gibbs ensemble is an ensemble over a complete orthonormal eigenbasis `φ_k` of `H`
made of states with definite particle numbers `N_k`, with weights
`w_k = e^{-β(E_k - μ N_k)} / Z`. Its retarded Green's function is the ensemble Green's function
`greenEns` with these weights.

The ground-state uniqueness theorem C.1 needs a chemical-potential gap, because the retarded `G`
does not say which of its poles are hole poles. At finite temperature this information is
supplied by detailed balance: every pole `ω` of the thermal `G` carries a hole fraction
`f(ω) = 1 / (e^{β(ω - μ)} + 1)` (the fluctuation–dissipation theorem), so
`γᵀ = Σ_ω f(ω) Res_ω G`. Together with B.1 this gives a Hohenberg–Kohn (Mermin-type) theorem
without a gap.

## Main results

* `greenMat_eq_basis`: the Lehmann representation of an eigenstate in an arbitrary orthonormal
  eigenbasis.
* `greenEns_eq_pairs` (**B4.8(b)**, thermal Lehmann form): for any weights,
  `G(z) = Σ_{k,l} (w_k + w_l) X_kl X_kl† / (z - (E_l - E_k))` with `X_kl(i) = ⟨φ_k|c_i|φ_l⟩`.
* `rdm1Ens_transpose_eq_pairs`: `γᵀ = Σ_{k,l} w_l X_kl X_kl†`.
* `exists_numBasis` (**B4.2**, existence part): a number-conserving Hermitian `H` has an
  orthonormal eigenbasis of states with definite particle numbers.
* `gibbsWeight_eq_fermi` (detailed balance): `w_l = f(E_l - E_k) (w_k + w_l)` when
  `N_l = N_k + 1`.
* `rdm1Ens_transpose_eq_fermi` (**fluctuation–dissipation**): `γᵀ = Σ_{k,l} f(ω_kl) W_kl` with the
  thermal Lehmann data `(ω, W)` of `G`.
* `rdm1Ens_eq_of_gibbs` (**B4.9**): for fixed `β` and `μ`, the thermal Green's function determines
  the one-body density matrix, for any two Hamiltonians.
* `eq_of_greenEns_eq_of_gibbs` (**B4.10**, Mermin-type HK theorem for `G`): with `V`, `β` and `μ`
  fixed, the thermal Green's function of `h + V` determines `h`. No gap is needed.
* `IsThermalVRepBy`, `exists_isThermalVRepBy`, `IsThermalVRepBy.unique`,
  `selfEnergy_eq_of_isThermalVRepBy`: the thermal V-representable set; every `h` has a thermal `G`,
  and `h ↦ G` is injective, so `Σ[G]` is single-valued on that set.

## Context

Kozik, Ferrero and Georges (PRL 114, 156402 (2015), p. 4) note that the map `G₀ ↦ G` is invertible
when `G₀⁻¹ = iω_n + μ - t` (citing Potthoff, EPJB 32, 429 (2003)), while their unphysical
`G₀` carries an extra frequency-dependent hybridization. `eq_of_greenEns_eq_of_gibbs` is a
rigorous finite-dimensional form of that invertibility, for any interaction `V`.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody

open scoped ComplexOrder

variable {M : ℕ}

/-! ### Lehmann sums are determined by their residues -/

lemma sum_smul_eq_sum_res {ν : Type*} [Fintype ν] (g : ℝ → ℂ) (ω : ν → ℝ)
    (W : ν → Matrix (Fin M) (Fin M) ℂ) {T : Finset ℝ} (hT : ∀ k, ω k ∈ T) :
    ∑ k, g (ω k) • W k = ∑ y ∈ T, g y • ∑ k, (if ω k = y then (1 : ℂ) else 0) • W k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (ω k)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (hT k) h

/-- Two Lehmann sums that agree on the upper half plane have the same `g`-weighted total weight,
for every function `g` of the pole position. -/
theorem sum_smul_eq_of_lehmann {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • W k = ∑ l, (z - ω' l)⁻¹ • W' l) (g : ℝ → ℂ) :
    ∑ k, g (ω k) • W k = ∑ l, g (ω' l) • W' l := by
  classical
  set T := Finset.univ.image ω ∪ Finset.univ.image ω'
  rw [sum_smul_eq_sum_res g ω W (T := T) (fun k => by simp [T]),
    sum_smul_eq_sum_res g ω' W' (T := T) (fun k => by simp [T])]
  exact Finset.sum_congr rfl fun y _ => by rw [residue_eq_of_lehmann hG y]

/-! ### The Lehmann representation in an arbitrary eigenbasis -/

section Basis

variable {ι : Type*} [Fintype ι]

/-- The annihilation amplitudes `X_kl(i) = ⟨φ_k|c_i|φ_l⟩`. -/
noncomputable def annAmp (φ : ι → Fock M) (k l : ι) : Fin M → ℂ :=
  fun i => inner ℂ (φ k) (annOp i (φ l))

/-- The transition weights `X_kl X_kl†` (rank one, positive semidefinite). -/
noncomputable def pairWeight (φ : ι → Fock M) (k l : ι) : Matrix (Fin M) (Fin M) ℂ :=
  vecMulVec (annAmp φ k l) (star (annAmp φ k l))

omit [Fintype ι] in
lemma pairWeight_posSemidef (φ : ι → Fock M) (k l : ι) : (pairWeight φ k l).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [Fintype ι] in
/-- Transitions `c_i : φ_l → φ_k` need `N_l = N_k + 1`. -/
lemma pairWeight_eq_zero_of_num {φ : ι → Fock M} {N : ι → ℕ} (hN : ∀ k, IsNState (N k) (φ k))
    {k l : ι} (hkl : N l ≠ N k + 1) : pairWeight φ k l = 0 := by
  have h0 : annAmp φ k l = 0 := by
    funext i
    simp only [annAmp, Pi.zero_apply]
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.card = N k
    · rw [annOp_apply_eq_zero (N := N l) (fun t ht => isNState_apply_eq_zero (hN l) ht) i
        (by omega)]
      simp
    · rw [isNState_apply_eq_zero (hN k) hs]
      simp
  simp [pairWeight, h0]

variable {H : FockOp M} (hH : H.IsHermitian) (b : OrthonormalBasis ι ℂ (Fock M)) {E : ι → ℝ}
  (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k)

include hH hb in
/-- **Lehmann representation in an eigenbasis**: for `Im z > 0`,
`G[φ_k](z) = Σ_l X_kl X_kl† / (z - (E_l - E_k)) + Σ_l X_lk X_lk† / (z - (E_k - E_l))`. -/
theorem greenMat_eq_basis (k : ι) {z : ℂ} (hz : 0 < z.im) :
    greenMat H (b k) z = ∑ l, (z - ((E l - E k : ℝ) : ℂ))⁻¹ • pairWeight b k l +
      ∑ l, (z - ((E k - E l : ℝ) : ℂ))⁻¹ • pairWeight b l k := by
  have hα : ∀ j, creOp j (b k) = ∑ l, inner ℂ (b l) (creOp j (b k)) • b l :=
    fun j => (b.sum_repr' _).symm
  have hβ : ∀ i, annOp i (b k) = ∑ l, inner ℂ (b l) (annOp i (b k)) • b l :=
    fun i => (b.sum_repr' _).symm
  have hdec := greenMat_of_decomp hH (hb k) b.orthonormal hb hα b.orthonormal hb hβ hz
  rw [hdec]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_)
    (Finset.sum_congr rfl fun l _ => ?_)
  swap
  · rfl
  refine congrArg _ ?_
  ext i j
  simp only [pairWeight, annAmp, vecMulVec_apply, Pi.star_apply]
  rw [inner_creOp, inner_creOp, ← inner_conj_symm (b k) (annOp i (b l)),
    ← inner_conj_symm (b k) (annOp j (b l))]
  simp only [RCLike.star_def, Complex.conj_conj]

include hH hb in
/-- **B4.8(b), thermal Lehmann form**: for any weights `w` on an orthonormal eigenbasis,
`G(z) = Σ_{k,l} (w_k + w_l) X_kl X_kl† / (z - (E_l - E_k))`. -/
theorem greenEns_eq_pairs (w : ι → ℝ) {z : ℂ} (hz : 0 < z.im) :
    greenEns H w b z = ∑ p : ι × ι, (z - ((E p.2 - E p.1 : ℝ) : ℂ))⁻¹ •
      (((w p.1 + w p.2 : ℝ) : ℂ) • pairWeight b p.1 p.2) := by
  simp only [greenEns, greenMat_eq_basis hH b hb _ hz]
  rw [Fintype.sum_prod_type]
  simp only [Complex.ofReal_add, add_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  · rw [Finset.sum_comm (f := fun x y => (z - ((E y - E x : ℝ) : ℂ))⁻¹ • ((w y : ℂ) •
      pairWeight b x y))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

/-- `γ[φ_l]ᵀ = Σ_k X_kl X_kl†` (completeness of the basis). -/
lemma rdm1_transpose_eq_basis (l : ι) : (rdm1 (b l))ᵀ = ∑ k, pairWeight b k l := by
  ext i j
  rw [transpose_apply, rdm1, Matrix.sum_apply, inner_creOp, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pairWeight, annAmp, vecMulVec_apply, Pi.star_apply]
  rw [← inner_conj_symm (b k) (annOp j (b l))]
  simp only [RCLike.star_def, Complex.conj_conj, mul_comm]

/-- `γᵀ = Σ_{k,l} w_l X_kl X_kl†`. -/
lemma rdm1Ens_transpose_eq_pairs (w : ι → ℝ) :
    (rdm1Ens w b)ᵀ = ∑ p : ι × ι, (w p.2 : ℂ) • pairWeight b p.1 p.2 := by
  rw [rdm1Ens, transpose_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [transpose_smul, rdm1_transpose_eq_basis, Finset.smul_sum]

end Basis

/-! ### An eigenbasis with definite particle numbers (B4.2) -/

section NumBasis

variable {H : FockOp M}

/-- The eigenvector of `H` labelled by the configuration `s`, taken from the eigenbasis of the
`|s|`-particle block. -/
noncomputable def numBasisVec (hH : H.IsHermitian) (s : Finset (Fin M)) : Fock M :=
  sectorBasis hH (fun t => t.card = s.card) ⟨s, rfl⟩

/-- Its energy. -/
noncomputable def numBasisEnergy (hH : H.IsHermitian) (s : Finset (Fin M)) : ℝ :=
  sectorEnergy hH (fun t => t.card = s.card) ⟨s, rfl⟩

lemma numBasisVec_eq (hH : H.IsHermitian) {n : ℕ} (a : {t : Finset (Fin M) // t.card = n}) :
    numBasisVec hH a.1 = sectorBasis hH (fun t => t.card = n) a := by
  obtain ⟨t, rfl⟩ := a
  rfl

lemma isNState_numBasisVec (hH : H.IsHermitian) (s : Finset (Fin M)) :
    IsNState s.card (numBasisVec hH s) :=
  isNState_of_support (norm_sectorBasis hH _) fun _ hu => sectorBasis_apply_eq_zero hH _ hu

lemma orthonormal_numBasisVec (hH : H.IsHermitian) : Orthonormal ℂ (numBasisVec hH) := by
  classical
  rw [orthonormal_iff_ite]
  intro s t
  by_cases hst : s.card = t.card
  · rw [numBasisVec_eq hH (n := s.card) ⟨t, hst.symm⟩, numBasisVec, inner_sectorBasis]
    by_cases h : s = t
    · simp [h]
    · simp [h, Subtype.ext_iff]
  · have h : s ≠ t := fun h => hst (h ▸ rfl)
    rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), PiLp.inner_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u.card = s.card
    · rw [(isNState_apply_eq_zero (isNState_numBasisVec hH t) (by omega) : numBasisVec hH t u = 0)]
      simp
    · rw [isNState_apply_eq_zero (isNState_numBasisVec hH s) hu]
      simp

/-- The eigenbasis of `H` with definite particle numbers. -/
noncomputable def numBasis (hH : H.IsHermitian) : OrthonormalBasis (Finset (Fin M)) ℂ (Fock M) :=
  OrthonormalBasis.mk (orthonormal_numBasisVec hH)
    ((orthonormal_numBasisVec hH).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace])).ge

@[simp] lemma numBasis_apply (hH : H.IsHermitian) (s : Finset (Fin M)) :
    numBasis hH s = numBasisVec hH s := by
  simp [numBasis]

/-- **B4.2 (existence)**: a number-conserving Hermitian `H` has an orthonormal eigenbasis of states
with definite particle numbers. -/
theorem numBasis_eigen (hH : H.IsHermitian) (hc : IsNumConserving H) (s : Finset (Fin M)) :
    toFockCLM H (numBasis hH s) = (numBasisEnergy hH s : ℂ) • numBasis hH s ∧
      IsNState s.card (numBasis hH s) := by
  rw [numBasis_apply]
  exact ⟨toFockCLM_sectorBasis hH (blk_card hc s.card) _, isNState_numBasisVec hH s⟩

end NumBasis

/-! ### Gibbs weights and detailed balance -/

section Gibbs

variable {ι : Type*} [Fintype ι]

/-- The Fermi function `f(x) = 1 / (e^{β(x - μ)} + 1)`. -/
noncomputable def fermi (β μ x : ℝ) : ℝ := (Real.exp (β * (x - μ)) + 1)⁻¹

/-- The grand-canonical weights `w_k = e^{-β(E_k - μ N_k)} / Z`. -/
noncomputable def gibbsWeight (β μ : ℝ) (E : ι → ℝ) (N : ι → ℕ) (k : ι) : ℝ :=
  Real.exp (-β * (E k - μ * N k)) / ∑ l, Real.exp (-β * (E l - μ * N l))

lemma gibbsWeight_pos [Nonempty ι] (β μ : ℝ) (E : ι → ℝ) (N : ι → ℕ) (k : ι) :
    0 < gibbsWeight β μ E N k :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

lemma sum_gibbsWeight [Nonempty ι] (β μ : ℝ) (E : ι → ℝ) (N : ι → ℕ) :
    ∑ k, gibbsWeight β μ E N k = 1 := by
  simp only [gibbsWeight]
  rw [← Finset.sum_div, div_self
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']

/-- **Detailed balance**: if `N_l = N_k + 1`, then `w_l = f(E_l - E_k) (w_k + w_l)`. -/
lemma gibbsWeight_eq_fermi (β μ : ℝ) (E : ι → ℝ) {N : ι → ℕ} {k l : ι} (hkl : N l = N k + 1) :
    gibbsWeight β μ E N l =
      fermi β μ (E l - E k) * (gibbsWeight β μ E N k + gibbsWeight β μ E N l) := by
  set e := Real.exp (β * (E l - E k - μ))
  have hk : gibbsWeight β μ E N k = gibbsWeight β μ E N l * e := by
    simp only [gibbsWeight, e]
    rw [div_mul_eq_mul_div, ← Real.exp_add, hkl]
    congr 2
    push_cast
    ring
  rw [hk, fermi]
  change _ = (e + 1)⁻¹ * _
  have he : 0 < e + 1 := by positivity
  field_simp

end Gibbs

/-! ### The fluctuation–dissipation theorem and the Mermin-type HK theorem -/

section Thermal

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock M)) {E : ι → ℝ} {N : ι → ℕ}

/-- **Fluctuation–dissipation**: for a Gibbs ensemble over an eigenbasis with definite particle
numbers, `γᵀ = Σ_{k,l} f(E_l - E_k) W_kl`, where `W_kl = (w_k + w_l) X_kl X_kl†` are the weights of
the thermal Lehmann form (`greenEns_eq_pairs`). -/
theorem rdm1Ens_transpose_eq_fermi (hN : ∀ k, IsNState (N k) (b k)) (β μ : ℝ) :
    (rdm1Ens (gibbsWeight β μ E N) b)ᵀ = ∑ p : ι × ι, ((fermi β μ (E p.2 - E p.1) : ℝ) : ℂ) •
      (((gibbsWeight β μ E N p.1 + gibbsWeight β μ E N p.2 : ℝ) : ℂ) • pairWeight b p.1 p.2) := by
  rw [rdm1Ens_transpose_eq_pairs]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hkl : N p.2 = N p.1 + 1
  · have h := congrArg (fun x : ℝ => (x : ℂ)) (gibbsWeight_eq_fermi β μ E hkl)
    push_cast at h
    rw [smul_smul, Complex.ofReal_add, ← h]
  · rw [pairWeight_eq_zero_of_num hN hkl, smul_zero, smul_zero, smul_zero]

/-- **B4.9 (the thermal `G` determines `γ`)**: for fixed `β` and `μ`, two Gibbs ensembles (of any
two Hermitian Hamiltonians, over eigenbases with definite particle numbers) with the same retarded
Green's function have the same one-body density matrix. No gap is needed. -/
theorem rdm1Ens_eq_of_gibbs {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k) (hN : ∀ k, IsNState (N k) (b k))
    {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℂ (Fock M)) {E' : κ → ℝ} {N' : κ → ℕ}
    (hb' : ∀ k, toFockCLM H' (b' k) = (E' k : ℂ) • b' k) (hN' : ∀ k, IsNState (N' k) (b' k))
    (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im →
      greenEns H (gibbsWeight β μ E N) b z = greenEns H' (gibbsWeight β μ E' N') b' z) :
    rdm1Ens (gibbsWeight β μ E N) b = rdm1Ens (gibbsWeight β μ E' N') b' := by
  refine transpose_injective ?_
  rw [rdm1Ens_transpose_eq_fermi b hN, rdm1Ens_transpose_eq_fermi b' hN']
  exact sum_smul_eq_of_lehmann (ω := fun p : ι × ι => E p.2 - E p.1)
    (ω' := fun p : κ × κ => E' p.2 - E' p.1)
    (fun z hz => by
      rw [← greenEns_eq_pairs hH b hb _ hz, ← greenEns_eq_pairs hH' b' hb' _ hz]
      exact hG z hz)
    (fun x => ((fermi β μ x : ℝ) : ℂ))

/-- **B4.10 (Mermin-type Hohenberg–Kohn theorem for the thermal Green's function)**: with the
interaction `V`, the inverse temperature `β` and the chemical potential `μ` fixed, the retarded
Green's function of the grand-canonical Gibbs ensemble of `h + V` determines `h`. Unlike the
ground-state version C.1, no chemical-potential gap is needed. -/
theorem eq_of_greenEns_eq_of_gibbs {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    (hb : ∀ k, toFockCLM (ham h V) (b k) = (E k : ℂ) • b k) (hN : ∀ k, IsNState (N k) (b k))
    {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℂ (Fock M)) {E' : κ → ℝ} {N' : κ → ℕ}
    (hb' : ∀ k, toFockCLM (ham h' V) (b' k) = (E' k : ℂ) • b' k)
    (hN' : ∀ k, IsNState (N' k) (b' k)) (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im →
      greenEns (ham h V) (gibbsWeight β μ E N) b z =
        greenEns (ham h' V) (gibbsWeight β μ E' N') b' z) :
    h = h' := by
  have : Nonempty ι := b.toBasis.index_nonempty
  have : Nonempty κ := b'.toBasis.index_nonempty
  exact eq_of_greenEns_eq hH hH' (sum_gibbsWeight β μ E N) hb (fun k => b.orthonormal.1 k)
    (sum_gibbsWeight β μ E' N') hb' (fun k => b'.orthonormal.1 k) hG
    (rdm1Ens_eq_of_gibbs b hH hH' hb hN b' hb' hN' β μ hG)

/-- **B4.10 in the canonical basis**: the thermal Green's functions built on `numBasis` (which
exists for every `h`, by B4.2) determine `h`, for fixed `V`, `β` and `μ`. -/
theorem eq_of_greenEns_numBasis_eq {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (hH' : (ham h' V).IsHermitian)
    (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im →
      greenEns (ham h V) (gibbsWeight β μ (numBasisEnergy hH) Finset.card) (numBasis hH) z =
        greenEns (ham h' V) (gibbsWeight β μ (numBasisEnergy hH') Finset.card) (numBasis hH') z) :
    h = h' :=
  eq_of_greenEns_eq_of_gibbs (numBasis hH) hH hH'
    (fun s => (numBasis_eigen hH (isNumConserving_ham h V) s).1)
    (fun s => (numBasis_eigen hH (isNumConserving_ham h V) s).2) (numBasis hH')
    (fun s => (numBasis_eigen hH' (isNumConserving_ham h' V) s).1)
    (fun s => (numBasis_eigen hH' (isNumConserving_ham h' V) s).2) β μ hG

end Thermal

/-! ### The thermal V-representable set and the self-energy on it -/

/-- `G` is the thermal (grand-canonical, inverse temperature `β`, chemical potential `μ`) Green's
function of `h + V`, for some eigenbasis of `h + V` with definite particle numbers. -/
def IsThermalVRepBy (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (β μ : ℝ)
    (h : Matrix (Fin M) (Fin M) ℂ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (ham h V).IsHermitian ∧ ∃ (b : OrthonormalBasis (Finset (Fin M)) ℂ (Fock M))
    (E : Finset (Fin M) → ℝ) (N : Finset (Fin M) → ℕ),
    (∀ k, toFockCLM (ham h V) (b k) = (E k : ℂ) • b k) ∧ (∀ k, IsNState (N k) (b k)) ∧
      ∀ z : ℂ, 0 < z.im → G z = greenEns (ham h V) (gibbsWeight β μ E N) b z

/-- Every `h` with `h + V` Hermitian has a thermal Green's function (B4.2). -/
theorem exists_isThermalVRepBy {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    {h : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian) (β μ : ℝ) :
    ∃ G, IsThermalVRepBy V β μ h G :=
  ⟨greenEns (ham h V) (gibbsWeight β μ (numBasisEnergy hH) Finset.card) (numBasis hH),
    hH, numBasis hH, numBasisEnergy hH, Finset.card,
    fun s => (numBasis_eigen hH (isNumConserving_ham h V) s).1,
    fun s => (numBasis_eigen hH (isNumConserving_ham h V) s).2, fun _ _ => rfl⟩

/-- **B4.10, set form**: a thermal V-representable `G` has exactly one representing `h`. -/
theorem IsThermalVRepBy.unique {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {β μ : ℝ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hG : IsThermalVRepBy V β μ h G) (hG' : IsThermalVRepBy V β μ h' G) : h = h' := by
  obtain ⟨hH, b, E, N, hb, hN, hGb⟩ := hG
  obtain ⟨hH', b', E', N', hb', hN', hGb'⟩ := hG'
  exact eq_of_greenEns_eq_of_gibbs b hH hH' hb hN b' hb' hN' β μ
    (fun z hz => (hGb z hz).symm.trans (hGb' z hz))

/-- **The self-energy is single-valued on the thermal V-representable set**: if `G` is the thermal
Green's function of `h + V` and of `h' + V` (same `V`, `β`, `μ`), then `Σ = (z - h) - G⁻¹` is the
same for both. Multiple branches of `Σ[G]` (Kozik–Ferrero–Georges) therefore need a `G₀` outside
`{(z - h)⁻¹ : h Hermitian}`. -/
theorem selfEnergy_eq_of_isThermalVRepBy {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {β μ : ℝ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    (hG : IsThermalVRepBy V β μ h G) (hG' : IsThermalVRepBy V β μ h' G) :
    selfEnergy h G = selfEnergy h' G := by
  rw [hG.unique hG']

end QM.Green
