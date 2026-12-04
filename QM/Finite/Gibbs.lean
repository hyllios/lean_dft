/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QuantumInfo.States.Mixed.MState
import ForMathlib.Analysis.Matrix.HermitianCFC
import ForMathlib.Analysis.SpecialFunctions.Boltzmann

/-!
# Gibbs states in finite dimensions

For a Hermitian matrix `K` (a Hamiltonian, or `H - μN` in the grand-canonical case) and an
inverse temperature `β`, the **Gibbs state** is `ρ_β = e^{-βK} / Z` with partition function
`Z = Tr e^{-βK}`. The exponential is the continuous functional calculus of `K`.

## Main definitions

* `QM.Finite.boltzmann K β = e^{-βK}`, `QM.Finite.partitionFn K β = Tr e^{-βK}`, `QM.Finite.gibbs K β = e^{-βK} / Z`
  (**G-D1**).
* `QM.Finite.freeEnergy K β = -β⁻¹ log Z`, `QM.Finite.expect ρ A = Tr(ρ A)` (**G-D4**).
* `QM.Finite.groundEnergy K`, `QM.Finite.groundProj K`: the lowest eigenvalue and its spectral projector.
* `QM.Finite.gibbsState`: the Gibbs state as a Physlib `MState`.

## Main results

* `gibbs_eq_sum` (**B4.2**): `ρ_β = Σ_k p_k |φ_k⟩⟨φ_k|`, `p_k = e^{-βE_k} / Σ_l e^{-βE_l}`, in every
  orthonormal eigenbasis `φ_k` of `K`: the Gibbs state is an ensemble of eigenstates.
* `partitionFn_eq_sum`, `partitionFn_pos`, `trace_gibbs`, `gibbs_posDef`, `commute_gibbs`
  (**B4.1(a), (b)**); `gibbsState` (**B4.1(c)**).
* `tendsto_gibbs_atTop` (**B4.3**): as `β → ∞`, `ρ_β → Q / Tr Q`, with `Q` the spectral projector
  of the lowest eigenvalue of `K` (the equal-weight ensemble over the ground space).
-/

namespace QM.Finite

open Matrix Filter Topology
open scoped ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### Definitions -/

/-- The Boltzmann operator `e^{-βK}`. -/
noncomputable def boltzmann (K : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => Real.exp (-β * x)) K

/-- **G-D1**: the partition function `Z = Tr e^{-βK}`. -/
noncomputable def partitionFn (K : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (trace (boltzmann K β)).re

/-- **G-D1**: the Gibbs state `ρ_β = e^{-βK} / Z`. -/
noncomputable def gibbs (K : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  ((partitionFn K β : ℂ))⁻¹ • boltzmann K β

/-- **G-D4**: the free energy `F = -β⁻¹ log Z`. -/
noncomputable def freeEnergy (K : Matrix d d ℂ) (β : ℝ) : ℝ :=
  -β⁻¹ * Real.log (partitionFn K β)

/-- **G-D4**: the expectation value `⟨A⟩_ρ = Tr(ρ A)`. -/
def expect (ρ A : Matrix d d ℂ) : ℂ := trace (ρ * A)

/-- The lowest eigenvalue of `K` (the infimum of its real spectrum). -/
noncomputable def groundEnergy (K : Matrix d d ℂ) : ℝ := sInf (spectrum ℝ K)

/-- The spectral projector of `K` onto the eigenspace of its lowest eigenvalue. -/
noncomputable def groundProj (K : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => if x = groundEnergy K then (1 : ℝ) else 0) K

/-! ### Expansion in an eigenbasis -/

variable {K : Matrix d d ℂ} {ι : Type*} [Fintype ι]

/-- The rank-one projector `|φ⟩⟨φ|`. -/
noncomputable abbrev proj (φ : EuclideanSpace ℂ d) : Matrix d d ℂ :=
  vecMulVec (WithLp.ofLp φ) (star (WithLp.ofLp φ))

/-- The eigenbasis chosen by `Matrix.IsHermitian.eigenvectorBasis` is an eigenbasis. -/
lemma mulVec_eigenvectorBasis' (hK : K.IsHermitian) (i : d) :
    K *ᵥ WithLp.ofLp (hK.eigenvectorBasis i) =
      ((hK.eigenvalues i : ℝ) : ℂ) • WithLp.ofLp (hK.eigenvectorBasis i) := by
  rw [hK.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

section Basis

variable (hK : K.IsHermitian) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
  (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))
include hK hb

/-- `e^{-βK} = Σ_k e^{-βE_k} |φ_k⟩⟨φ_k|` in any orthonormal eigenbasis. -/
theorem boltzmann_eq_sum (β : ℝ) :
    boltzmann K β = ∑ k, ((Real.exp (-β * E k) : ℝ) : ℂ) • proj (b k) :=
  hK.cfc_eq_sum b hb _

/-- `Z = Σ_k e^{-βE_k}` in any orthonormal eigenbasis. -/
theorem partitionFn_eq_sum (β : ℝ) : partitionFn K β = ∑ k, Real.exp (-β * E k) := by
  rw [partitionFn, boltzmann, hK.trace_cfc b hb]
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => RCLike.ofReal_re (K := ℂ) _

/-- **B4.2 (Gibbs states are ensembles of eigenstates)**: in every orthonormal eigenbasis `φ_k`
of `K` with energies `E_k`, `ρ_β = Σ_k p_k |φ_k⟩⟨φ_k|` with `p_k = e^{-βE_k} / Σ_l e^{-βE_l}`. -/
theorem gibbs_eq_sum (β : ℝ) :
    gibbs K β = ∑ k, ((Real.exp (-β * E k) / ∑ l, Real.exp (-β * E l) : ℝ) : ℂ) • proj (b k) := by
  rw [gibbs, boltzmann_eq_sum hK b hb, partitionFn_eq_sum hK b hb, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

end Basis

variable (hK : K.IsHermitian)
include hK

/-- `Z = Σ_i e^{-βλ_i}` over the eigenvalues of `K`. -/
lemma partitionFn_eq_sum_eigenvalues (β : ℝ) :
    partitionFn K β = ∑ i, Real.exp (-β * hK.eigenvalues i) :=
  partitionFn_eq_sum hK hK.eigenvectorBasis (mulVec_eigenvectorBasis' hK) β

/-- **B4.1(a)**: `Z > 0`. -/
theorem partitionFn_pos [Nonempty d] (β : ℝ) : 0 < partitionFn K β := by
  rw [partitionFn_eq_sum_eigenvalues hK]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `Tr e^{-βK} = Z`. -/
lemma trace_boltzmann (β : ℝ) : trace (boltzmann K β) = (partitionFn K β : ℂ) := by
  rw [partitionFn, boltzmann,
    hK.trace_cfc hK.eigenvectorBasis (E := hK.eigenvalues) (mulVec_eigenvectorBasis' hK)]
  refine Complex.ext rfl ?_
  rw [Complex.im_sum, Complex.ofReal_im]
  exact Finset.sum_eq_zero fun k _ => Complex.ofReal_im _

/-- **B4.1(b)**: `Tr ρ_β = 1`. -/
theorem trace_gibbs [Nonempty d] (β : ℝ) : trace (gibbs K β) = 1 := by
  rw [gibbs, trace_smul, trace_boltzmann hK, smul_eq_mul,
    inv_mul_cancel₀ (by exact_mod_cast (partitionFn_pos hK β).ne')]

omit hK in
/-- `e^{-βK}` is Hermitian. -/
lemma boltzmann_isHermitian (β : ℝ) : (boltzmann K β).IsHermitian :=
  cfc_predicate _ K

omit hK in
/-- `ρ_β` is Hermitian. -/
lemma gibbs_isHermitian (β : ℝ) : (gibbs K β).IsHermitian := by
  have hc : IsSelfAdjoint ((partitionFn K β : ℂ))⁻¹ := by
    rw [IsSelfAdjoint, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  exact IsSelfAdjoint.smul hc (boltzmann_isHermitian β)

/-- `e^{-βK}` is positive definite. -/
lemma boltzmann_posDef (β : ℝ) : (boltzmann K β).PosDef := by
  have := (HermitianMat.cfc_posDef (A := (⟨K, hK⟩ : HermitianMat d ℂ))
    (f := fun x => Real.exp (-β * x))).mpr fun _ => Real.exp_pos _
  exact this

/-- **B4.1(b)**: `ρ_β` is positive definite. -/
theorem gibbs_posDef [Nonempty d] (β : ℝ) : (gibbs K β).PosDef := by
  refine (boltzmann_posDef hK β).smul ?_
  rw [← Complex.ofReal_inv]
  exact_mod_cast inv_pos.mpr (partitionFn_pos hK β)

/-- **B4.1(b)**: `ρ_β` commutes with `K`. -/
theorem commute_gibbs (β : ℝ) : Commute (gibbs K β) K := by
  have h := cfc_commute_cfc (fun x : ℝ => Real.exp (-β * x)) id K
  rw [cfc_id ℝ K hK.isSelfAdjoint] at h
  exact h.smul_left _

set_option backward.isDefEq.respectTransparency false in
/-- **B4.1(c)**: the Gibbs state as a Physlib `MState`. -/
noncomputable def gibbsState [Nonempty d] (β : ℝ) : MState d where
  M := ⟨gibbs K β, (gibbs_isHermitian β).isSelfAdjoint⟩
  nonneg := HermitianMat.zero_le_iff.mpr (gibbs_posDef hK β).posSemidef
  tr := by simp [HermitianMat.trace_eq_re_trace, trace_gibbs hK β]

omit hK in
@[simp] lemma gibbsState_mat [Nonempty d] (hK : K.IsHermitian) (β : ℝ) :
    (gibbsState hK β).M.mat = gibbs K β := rfl

/-- The free energy is `F = -β⁻¹ log Σ_i e^{-βλ_i}`. -/
lemma freeEnergy_eq (β : ℝ) :
    freeEnergy K β = -β⁻¹ * Real.log (∑ i, Real.exp (-β * hK.eigenvalues i)) := by
  rw [freeEnergy, partitionFn_eq_sum_eigenvalues hK]

/-! ### The zero-temperature limit -/

/-- The lowest eigenvalue is the minimum of the eigenvalues. -/
lemma groundEnergy_eq [Nonempty d] :
    groundEnergy K = Finset.univ.inf' Finset.univ_nonempty hK.eigenvalues := by
  rw [groundEnergy, hK.spectrum_real_eq_range_eigenvalues]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hK.eigenvalues
    exact ⟨i, hi.symm⟩
  · rintro _ ⟨i, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_univ i)

/-- `Q = Σ_{i : λ_i = E₀} |φ_i⟩⟨φ_i|`. -/
lemma groundProj_eq_sum :
    groundProj K = ∑ i, (((if hK.eigenvalues i = groundEnergy K then 1 else 0 : ℝ)) : ℂ) •
      proj (hK.eigenvectorBasis i) :=
  hK.cfc_eq_sum hK.eigenvectorBasis (E := hK.eigenvalues) (mulVec_eigenvectorBasis' hK) _

/-- `Tr Q` is the degeneracy of the lowest eigenvalue. -/
lemma trace_groundProj :
    trace (groundProj K) =
      ((Finset.univ.filter fun i => hK.eigenvalues i = groundEnergy K).card : ℂ) := by
  rw [groundProj,
    hK.trace_cfc hK.eigenvectorBasis (E := hK.eigenvalues) (mulVec_eigenvectorBasis' hK)]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **B4.3 (zero-temperature limit)**: as `β → ∞`, the Gibbs state tends to `Q / Tr Q`, the
equal-weight ensemble over the ground space of `K`. -/
theorem tendsto_gibbs_atTop [Nonempty d] :
    Tendsto (gibbs K) atTop (𝓝 ((trace (groundProj K))⁻¹ • groundProj K)) := by
  have hb := mulVec_eigenvectorBasis' hK
  have hE := groundEnergy_eq hK
  set g := (Finset.univ.filter fun i => hK.eigenvalues i = groundEnergy K).card
  have hlim : (trace (groundProj K))⁻¹ • groundProj K = ∑ i,
      (((if hK.eigenvalues i = groundEnergy K then (g : ℝ)⁻¹ else 0 : ℝ)) : ℂ) •
        proj (hK.eigenvectorBasis i) := by
    rw [trace_groundProj hK, groundProj_eq_sum hK, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    split_ifs <;> simp [g]
  rw [hlim, show gibbs K = fun β => gibbs K β from rfl]
  simp_rw [gibbs_eq_sum hK hK.eigenvectorBasis hb]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Tendsto.smul_const ?_ _
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  have := Real.tendsto_exp_div_sum_exp_atTop hK.eigenvalues i
  rw [← hE] at this
  exact this

end QM.Finite
