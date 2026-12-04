/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.GibbsVariational
import QM.Green.Thermal

/-!
# Gibbs states on the Fock space and their Green's functions

The grand-canonical Gibbs state of a number-conserving `H` is `QM.Finite.gibbs (H - μ N̂) β`. In an
eigenbasis of `H` with definite particle numbers it is the ensemble with the weights
`gibbsWeight β μ E N` of `QM.Green.Thermal`, so the thermal Green's functions used there are the
Green's functions of the Gibbs density matrix.

## Main definitions

* `gibbsNState`: the canonical Gibbs matrix as a Physlib mixed state for `N ≤ M`.
* `greenRetState H ρ`, `greenState H ρ z`: the retarded Green's function
  `-i θ(t) Tr(ρ {c_i(t), c_j†})` of a density matrix `ρ`, and its transform.

## Main results

* `commute_gibbsN`, `gibbsN_posSemidef`: stationarity and positivity of the canonical state.
* `gibbs_eq_sum_gibbsWeight` (**B4.2** on the Fock space): `gibbs (H - μ N̂) β` is the ensemble
  `Σ_k w_k |φ_k⟩⟨φ_k|` with `w = gibbsWeight β μ E N`.
* `greenState_eq_greenEns` (**B4.8(a)**): if `ρ = Σ_k w_k |φ_k⟩⟨φ_k|` with eigenvectors `φ_k` of
  `H` (any family, not necessarily a basis), then
  `greenState H ρ z = Σ_k w_k G_{φ_k}(z) = greenEns H w φ z`.
* `greenState_gibbs` (the thermal Green's function): the Green's function of the Gibbs density
  matrix is `greenEns H (gibbsWeight β μ E N) φ`.
* `tendsto_greenEns_gibbsWeight` (**B4.3** for `G`): as `β → ∞`, the thermal Green's function tends
  to the Green's function of the equal-weight ensemble over the minimizers of `E_k - μ N_k`.
-/

open QM.Finite

namespace QM.Green

open Matrix Complex QM.ManyBody MeasureTheory Filter Topology

variable {M : ℕ}

/-! ### The grand-canonical Gibbs state in a number-resolved eigenbasis -/

section Basis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock M))
  {E : ι → ℝ} {N : ι → ℕ} {H : FockOp M}

/-- An eigenvector of `H` with `N` particles is an eigenvector of `H - μ N̂` with eigenvalue
`E - μ N`. -/
lemma mulVec_sub_numTot {φ : Fock M} {E₀ : ℝ} {N₀ : ℕ} (hφ : toFockCLM H φ = (E₀ : ℂ) • φ)
    (hN : IsNState N₀ φ) (μ : ℝ) :
    (H - (μ : ℂ) • numTot) *ᵥ WithLp.ofLp φ = ((E₀ - μ * N₀ : ℝ) : ℂ) • WithLp.ofLp φ := by
  have h1 : H *ᵥ WithLp.ofLp φ = (E₀ : ℂ) • WithLp.ofLp φ := by
    simpa using congrArg WithLp.ofLp hφ
  have h2 : numTot *ᵥ WithLp.ofLp φ = (N₀ : ℂ) • WithLp.ofLp φ := by
    simpa [numTotOp] using congrArg WithLp.ofLp hN.2
  rw [sub_mulVec, smul_mulVec, h1, h2, smul_smul, ← sub_smul]
  push_cast
  ring_nf

/-- **B4.2 on the Fock space**: the grand-canonical Gibbs state `e^{-β(H - μN̂)} / Z` is the
ensemble `Σ_k w_k |φ_k⟩⟨φ_k|` with the weights `w = gibbsWeight β μ E N` of `QM.Green.Thermal`. -/
theorem gibbs_eq_sum_gibbsWeight (hH : H.IsHermitian)
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k)
    (hN : ∀ k, IsNState (N k) (b k)) (β μ : ℝ) :
    gibbs (H - (μ : ℂ) • numTot) β = ∑ k, ((gibbsWeight β μ E N k : ℝ) : ℂ) • proj (b k) := by
  have hK : (H - (μ : ℂ) • numTot).IsHermitian := by
    refine hH.sub ?_
    have hc : IsSelfAdjoint (μ : ℂ) := by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact IsSelfAdjoint.smul hc numTot_isHermitian
  rw [gibbs_eq_sum hK b (E := fun k => E k - μ * N k) fun k => mulVec_sub_numTot (hb k) (hN k) μ]
  rfl

end Basis

/-! ### The Green's function of a density matrix (B4.8) -/

/-- The retarded Green's function `G^R_ij(t) = -i θ(t) Tr(ρ {c_i(t), c_j†})` of a density matrix `ρ`
on the Fock space. -/
noncomputable def greenRetState (H ρ : FockOp M) (i j : Fin M) (t : ℝ) : ℂ :=
  if 0 < t then
    -I * trace (ρ * toFockCLM.symm (heis H t (annOp i) * creOp j + creOp j * heis H t (annOp i)))
  else 0

/-- The Fourier–Laplace transform `G_ij(z) = ∫_0^∞ e^{izt} G^R_ij(t) dt` of `greenRetState`. -/
noncomputable def greenState (H ρ : FockOp M) (z : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (I * z * t) * greenRetState H ρ i j t

lemma ofLp_toFockCLM (A : FockOp M) (v : Fock M) :
    WithLp.ofLp (toFockCLM A v) = A *ᵥ WithLp.ofLp v := by
  simp

section State

variable {ι : Type*} [Fintype ι] (b : ι → Fock M) (w : ι → ℝ) {H : FockOp M}

/-- `Tr(ρ A) = Σ_k w_k ⟨φ_k, A φ_k⟩` for `ρ = Σ_k w_k |φ_k⟩⟨φ_k|`. -/
lemma trace_sum_proj_mul (X : Fock M →L[ℂ] Fock M) :
    trace ((∑ k, ((w k : ℝ) : ℂ) • proj (b k)) * toFockCLM.symm X) =
      ∑ k, (w k : ℂ) * inner ℂ (b k) (X (b k)) := by
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, trace_proj_mul, smul_eq_mul]
  congr 1
  have h : WithLp.ofLp (X (b k)) = toFockCLM.symm X *ᵥ WithLp.ofLp (b k) := by
    have e : X (b k) = toFockCLM (toFockCLM.symm X) (b k) := by
      rw [StarAlgEquiv.apply_symm_apply]
    rw [e]
    exact ofLp_toFockCLM _ _
  rw [EuclideanSpace.inner_eq_star_dotProduct, h, dotProduct_comm]

/-- `G^R` of an ensemble density matrix is the weighted sum of the eigenstate `G^R`'s. -/
lemma greenRetState_sum (i j : Fin M) (t : ℝ) :
    greenRetState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) i j t =
      ∑ k, (w k : ℂ) * greenRet H (b k) i j t := by
  unfold greenRetState greenRet
  split_ifs with ht
  · rw [trace_sum_proj_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp

/-- For an eigenstate, `t ↦ e^{izt} G^R(t)` is integrable on `(0, ∞)` when `Im z > 0`. -/
lemma integrableOn_greenRet (hH : H.IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM H Ψ = (E₀ : ℂ) • Ψ) (i j : Fin M) {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun t : ℝ => Complex.exp (I * z * t) * greenRet H Ψ i j t) (Set.Ioi 0) := by
  have hre : ∀ k, (I * (z - lehmannPole hH E₀ k)).re < 0 := by
    intro k; simp [Complex.mul_re]; linarith
  refine IntegrableOn.congr_fun (f := fun t : ℝ => ∑ k, (-I * lehmannWeight hH Ψ k i j) *
    Complex.exp (I * (z - lehmannPole hH E₀ k) * t)) ?_ ?_ measurableSet_Ioi
  · exact integrable_finsetSum _ fun k _ =>
      (integrableOn_exp_mul_complex_Ioi (hre k) 0).const_mul _
  · intro t ht
    simp only
    rw [greenRet_eq_sum hH hΨ i j ht, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Complex.exp (I * z * t) * Complex.exp (-I * (lehmannPole hH E₀ k : ℂ) * t) =
        Complex.exp (I * (z - lehmannPole hH E₀ k) * t) := by
      rw [← Complex.exp_add]; ring_nf
    rw [← this]; ring

/-- **B4.8(a)**: if `ρ = Σ_k w_k |φ_k⟩⟨φ_k|` with eigenvectors `φ_k` of `H`, its Green's function
is the ensemble Green's function `Σ_k w_k G_{φ_k}(z)`. -/
theorem greenState_eq_greenEns (hH : H.IsHermitian) {E : ι → ℝ}
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k) {z : ℂ} (hz : 0 < z.im) :
    greenState H (∑ k, ((w k : ℝ) : ℂ) • proj (b k)) z = greenEns H w b z := by
  ext i j
  simp only [greenState, greenEns, of_apply, greenRetState_sum, Finset.mul_sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, greenMat]
  rw [integral_finsetSum (μ := volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [greenZ, ← integral_const_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))]
    congr 1
    funext t
    ring
  · intro k _
    have : IntegrableOn
        (fun t : ℝ => (w k : ℂ) * (Complex.exp (I * z * t) * greenRet H (b k) i j t))
        (Set.Ioi 0) := (integrableOn_greenRet hH (hb k) i j hz).const_mul (w k : ℂ)
    refine this.congr_fun (fun t _ => by simp only; ring) measurableSet_Ioi

omit b w in
/-- **The thermal Green's function**: the Green's function of the grand-canonical Gibbs density
matrix `gibbs (H - μ N̂) β` is the ensemble Green's function with the weights `gibbsWeight`. -/
theorem greenState_gibbs (b : OrthonormalBasis ι ℂ (Fock M)) (hH : H.IsHermitian)
    {E : ι → ℝ} {N : ι → ℕ}
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k) (hN : ∀ k, IsNState (N k) (b k)) (β μ : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    greenState H (gibbs (H - (μ : ℂ) • numTot) β) z = greenEns H (gibbsWeight β μ E N) b z := by
  rw [gibbs_eq_sum_gibbsWeight b hH hb hN]
  exact greenState_eq_greenEns (fun k => b k) _ hH hb hz

end State

/-- A fixed one-body Hamiltonian represents `G` exactly when its many-body Hamiltonian is
Hermitian and the Green's function of its grand-canonical Gibbs state agrees with `G`
throughout the upper half-plane. -/
theorem isThermalVRepBy_iff_greenState_gibbs
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {β μ : ℝ} {h : Matrix (Fin M) (Fin M) ℂ}
    {G : ℂ → Matrix (Fin M) (Fin M) ℂ} :
    IsThermalVRepBy V β μ h G ↔ (ham h V).IsHermitian ∧
      ∀ z : ℂ, 0 < z.im → G z = greenState (ham h V) (gibbs (ham h V - (μ : ℂ) • numTot) β) z := by
  constructor
  · rintro ⟨hH, b, E, N, hb, hN, hG⟩
    exact ⟨hH, fun z hz => (hG z hz).trans (greenState_gibbs b hH hb hN β μ hz).symm⟩
  · rintro ⟨hH, hG⟩
    obtain ⟨_, _, b, E, N, hb, hN, _⟩ := exists_isThermalVRepBy hH β μ
    exact ⟨hH, b, E, N, hb, hN, fun z hz => (hG z hz).trans (greenState_gibbs b hH hb hN β μ hz)⟩


/-! ### The zero-temperature limit of the thermal Green's function (B4.3) -/

section Limit

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The zero-temperature weights: uniform on the minimizers of `E_k - μ N_k`, zero elsewhere. -/
noncomputable def groundWeight (μ : ℝ) (E : ι → ℝ) (N : ι → ℕ) (k : ι) : ℝ :=
  let m := Finset.univ.inf' Finset.univ_nonempty fun l => E l - μ * N l
  if E k - μ * N k = m then
    ((Finset.univ.filter fun l => E l - μ * N l = m).card : ℝ)⁻¹
  else 0

/-- **B4.3 for the weights**: `gibbsWeight β μ E N → groundWeight μ E N` as `β → ∞`. -/
theorem tendsto_gibbsWeight_atTop (μ : ℝ) (E : ι → ℝ) (N : ι → ℕ) (k : ι) :
    Tendsto (fun β => gibbsWeight β μ E N k) atTop (𝓝 (groundWeight μ E N k)) :=
  Real.tendsto_exp_div_sum_exp_atTop (fun l => E l - μ * N l) k

/-- **B4.3 for the thermal Green's function**: as `β → ∞`, the grand-canonical thermal Green's
function tends to the Green's function of the equal-weight ensemble over the minimizers of
`E_k - μ N_k` (the grand-canonical ground states). -/
theorem tendsto_greenEns_gibbsWeight (H : FockOp M) (b : ι → Fock M) (μ : ℝ) (E : ι → ℝ)
    (N : ι → ℕ) (z : ℂ) :
    Tendsto (fun β => greenEns H (gibbsWeight β μ E N) b z) atTop
      (𝓝 (greenEns H (groundWeight μ E N) b z)) := by
  unfold greenEns
  refine tendsto_finsetSum _ fun k _ => Tendsto.smul_const ?_ _
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_gibbsWeight_atTop μ E N k)

end Limit

/-! ### The canonical Gibbs state (G-D2) -/

/-- The projector `P_N` onto the `N`-particle sector. -/
def numProj (N : ℕ) : FockOp M := diagonal fun s => if s.card = N then 1 else 0

/-- **G-D2**: the canonical Gibbs state `P_N e^{-βH} / Tr(P_N e^{-βH})`. -/
noncomputable def gibbsN (H : FockOp M) (N : ℕ) (β : ℝ) : FockOp M :=
  ((trace (numProj N * boltzmann H β)).re : ℂ)⁻¹ • (numProj N * boltzmann H β)

/-- `P_N φ = φ` for an `N`-particle state and `P_N φ = 0` for an `N'`-particle state, `N' ≠ N`. -/
lemma numProj_mulVec {N₀ N : ℕ} {φ : Fock M} (hφ : IsNState N₀ φ) :
    numProj N *ᵥ WithLp.ofLp φ = (if N₀ = N then (1 : ℂ) else 0) • WithLp.ofLp φ := by
  funext s
  simp only [numProj, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hs : s.card = N₀
  · subst hs; split_ifs <;> simp_all
  · have : φ s = 0 := isNState_apply_eq_zero hφ hs
    change (if s.card = N then (1 : ℂ) else 0) * φ s = _ * φ s
    rw [this]; simp

section Canonical

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock M))
  {E : ι → ℝ} {N : ι → ℕ} {H : FockOp M} (N₀ : ℕ)

/-- The canonical Boltzmann weights on the `N₀`-particle members of the eigenbasis. -/
noncomputable def canonWeight (β : ℝ) (E : ι → ℝ) (N : ι → ℕ) (N₀ : ℕ) (k : {k // N k = N₀}) :
    ℝ :=
  Real.exp (-β * E k) / ∑ l : {k // N k = N₀}, Real.exp (-β * E l)

lemma sum_ite_eq_sum_subtype {α : Type*} [AddCommMonoid α] (f : ι → α) :
    ∑ k, (if N k = N₀ then f k else 0) = ∑ k : {k // N k = N₀}, f k := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

variable (hH : H.IsHermitian) (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k)
  (hN : ∀ k, IsNState (N k) (b k))
include hH hb hN

/-- `P_N e^{-βH} = Σ_{N_k = N} e^{-βE_k} |φ_k⟩⟨φ_k|`. -/
lemma numProj_mul_boltzmann (β : ℝ) :
    numProj N₀ * boltzmann H β =
      ∑ k : {k // N k = N₀}, ((Real.exp (-β * E k) : ℝ) : ℂ) • proj (b k) := by
  have hbm : ∀ k, H *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k) := fun k => by
    simpa using congrArg WithLp.ofLp (hb k)
  rw [boltzmann_eq_sum hH b hbm, Matrix.mul_sum, ← sum_ite_eq_sum_subtype (N := N) N₀
    (fun k => ((Real.exp (-β * E k) : ℝ) : ℂ) • proj (b k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, proj, mul_vecMulVec, numProj_mulVec (hN k), smul_vecMulVec]
  split_ifs <;> simp

/-- `Tr(P_N e^{-βH}) = Σ_{N_k = N} e^{-βE_k}`. -/
lemma trace_numProj_mul_boltzmann (β : ℝ) :
    trace (numProj N₀ * boltzmann H β) =
      ((∑ k : {k // N k = N₀}, Real.exp (-β * E k) : ℝ) : ℂ) := by
  rw [numProj_mul_boltzmann b N₀ hH hb hN, trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_smul, proj, Matrix.IsHermitian.trace_vecMulVec_star (b.orthonormal.1 _), smul_eq_mul,
    mul_one]

/-- **B4.2 (canonical)**: `gibbsN H N₀ β = Σ_{N_k = N₀} p_k |φ_k⟩⟨φ_k|` with the canonical Boltzmann
weights: the canonical Gibbs state is an ensemble of `N₀`-particle eigenstates. -/
theorem gibbsN_eq_sum (β : ℝ) :
    gibbsN H N₀ β = ∑ k : {k // N k = N₀}, ((canonWeight β E N N₀ k : ℝ) : ℂ) • proj (b k) := by
  rw [gibbsN, trace_numProj_mul_boltzmann b N₀ hH hb hN, Complex.ofReal_re,
    numProj_mul_boltzmann b N₀ hH hb hN, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, canonWeight]
  push_cast
  ring_nf

omit hH hb in
/-- **B4.2 (canonical)**: the canonical weights define an `N₀`-particle ensemble. -/
theorem isNEnsemble_canonWeight [Nonempty {k // N k = N₀}] (β : ℝ) :
    IsNEnsemble N₀ (canonWeight β E N N₀) fun k => b k := by
  refine ⟨fun k => by unfold canonWeight; positivity, ?_,
    fun k => by have := hN k.1; rwa [k.2] at this⟩
  unfold canonWeight
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty).ne']

/-- **B4.1(d)**: the canonical Gibbs state has trace one and lives in the `N₀`-particle sector. -/
theorem trace_gibbsN [Nonempty {k // N k = N₀}] (β : ℝ) : trace (gibbsN H N₀ β) = 1 := by
  rw [gibbsN_eq_sum b N₀ hH hb hN, trace_sum]
  have h := (isNEnsemble_canonWeight b N₀ hN β (E := E)).2.1
  simp_rw [trace_smul, proj, Matrix.IsHermitian.trace_vecMulVec_star (b.orthonormal.1 _),
    smul_eq_mul, mul_one]
  exact_mod_cast h

/-- **B4.1(d)**: `P_N ρ_N = ρ_N`. -/
theorem numProj_mul_gibbsN (β : ℝ) : numProj N₀ * gibbsN H N₀ β = gibbsN H N₀ β := by
  rw [gibbsN_eq_sum b N₀ hH hb hN, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, proj, mul_vecMulVec, numProj_mulVec (hN k)]
  simp [k.2]

/-- **B4.8 (canonical)**: the Green's function of the canonical Gibbs state is the ensemble Green's
function with the canonical weights. -/
theorem greenState_gibbsN (β : ℝ) {z : ℂ} (hz : 0 < z.im) :
    greenState H (gibbsN H N₀ β) z = greenEns H (canonWeight β E N N₀) (fun k => b k) z := by
  rw [gibbsN_eq_sum b N₀ hH hb hN]
  exact greenState_eq_greenEns (fun k : {k // N k = N₀} => b k) _ hH (fun k => hb k) hz

omit hH hb hN in
/-- **B4.3 (canonical)**: as `β → ∞`, the canonical weights tend to the uniform weights on the
`N₀`-particle ground states (the minimizers of `E` in the sector). -/
theorem tendsto_canonWeight_atTop [Nonempty {k // N k = N₀}] (E : ι → ℝ) (k : {k // N k = N₀}) :
    Tendsto (fun β => canonWeight β E N N₀ k) atTop
      (𝓝 (groundWeight 0 (fun l : {k // N k = N₀} => E l) (fun _ => 0) k)) := by
  have := Real.tendsto_exp_div_sum_exp_atTop (fun l : {k // N k = N₀} => E l) k
  simpa [groundWeight, canonWeight] using this

omit hH hb hN in
/-- **B4.3 for the canonical Green's function**: as `β → ∞`, the canonical thermal Green's function
tends to the Green's function of the equal-weight ensemble over the `N₀`-particle ground states of
the eigenbasis. -/
theorem tendsto_greenEns_canonWeight [Nonempty {k // N k = N₀}] (H : FockOp M) (E : ι → ℝ)
    (z : ℂ) :
    Tendsto (fun β => greenEns H (canonWeight β E N N₀) (fun k => b k) z) atTop
      (𝓝 (greenEns H (groundWeight 0 (fun l : {k // N k = N₀} => E l) (fun _ => 0))
        (fun k => b k) z)) := by
  unfold greenEns
  refine tendsto_finsetSum _ fun k _ => Tendsto.smul_const ?_ _
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_canonWeight_atTop N₀ E k)

end Canonical

/-! ### The canonical Gibbs matrix as a mixed state -/

variable {H : FockOp M}

private lemma commute_numProj (hc : IsNumConserving H) (N : ℕ) :
    Commute (numProj N) H := by
  ext s t
  rw [numProj, diagonal_mul, mul_diagonal]
  by_cases h : s.card = t.card
  · rw [h]
    split_ifs <;> simp
  · simp [apply_eq_zero_of_card_ne hc h]

/-- The canonical Gibbs matrix of a number-conserving Hamiltonian commutes with it. -/
theorem commute_gibbsN (hc : IsNumConserving H) (N : ℕ) (β : ℝ) :
    Commute (gibbsN H N β) H :=
  ((commute_numProj hc N).mul_left ((Commute.refl H).cfc_real _)).smul_left _

open scoped ComplexOrder

/-- The canonical Gibbs matrix is positive semidefinite on the full Fock space. -/
theorem gibbsN_posSemidef (hH : H.IsHermitian) (hc : IsNumConserving H) (N : ℕ) (β : ℝ) :
    (gibbsN H N β).PosSemidef := by
  rw [gibbsN_eq_sum (numBasis hH) N hH (fun s => (numBasis_eigen hH hc s).1)
    (fun s => (numBasis_eigen hH hc s).2)]
  refine posSemidef_sum _ fun k _ => (posSemidef_vecMulVec_self_star _).smul ?_
  exact_mod_cast (show 0 ≤ canonWeight β (numBasisEnergy hH) Finset.card N k by
    unfold canonWeight
    positivity)

/-- **B4.1(d)**: the canonical Gibbs state as a Physlib mixed state in a nonempty sector. -/
noncomputable def gibbsNState (hH : H.IsHermitian) (hc : IsNumConserving H)
    {N : ℕ} (hN : N ≤ M) (β : ℝ) : MState (Finset (Fin M)) where
  M := ⟨gibbsN H N β, (gibbsN_posSemidef hH hc N β).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (gibbsN_posSemidef hH hc N β)
  tr := by
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (show N ≤ (Finset.univ : Finset (Fin M)).card by simpa using hN)
    have : Nonempty {s : Finset (Fin M) // s.card = N} := ⟨s, hs⟩
    have ht := trace_gibbsN (numBasis hH) N hH (fun t => (numBasis_eigen hH hc t).1)
      (fun t => (numBasis_eigen hH hc t).2) β
    change (trace (gibbsN H N β)).re = 1
    simp [ht]

@[simp] lemma gibbsNState_mat (hH : H.IsHermitian) (hc : IsNumConserving H)
    {N : ℕ} (hN : N ≤ M) (β : ℝ) :
    (gibbsNState hH hc hN β).m = gibbsN H N β := rfl

end QM.Green
