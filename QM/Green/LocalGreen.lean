/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Thermal
import QM.Green.HubbardSigma2

/-!
# The local Green's function determines the on-site potentials

The lattice (DMFT) form of the Hohenberg–Kohn question: with the hopping and the interaction
fixed, does the *local* Green's function `G_aa(z)` (the diagonal of `G`) determine the on-site
potentials?

For a density–density interaction `W = ½ Σ_{a,b} U_ab c_a† c_b† c_b c_a` (Hubbard, extended
Hubbard, lattice Coulomb with spin-orbital modes) the diagonal of the Hartree–Fock self-energy
depends only on the occupations `n_b = γ_bb`:
`Σ_HF[γ]_aa = ½ Σ_b (U_ab + U_ba) n_b - U_aa n_a`.
The first moment of `G_aa` is `h_aa + Σ_HF[γ]_aa` (B.1), and the occupations are read off the
diagonal of `G`: at finite temperature by the fluctuation–dissipation theorem, and at zero
temperature in a chemical-potential gap by the trace argument of C.1 applied to the diagonal.
So the diagonal of `G` determines the diagonal of `h`.

## Main results

* `densityV`: the density–density interaction; `onsiteV_eq_densityV` (on-site Hubbard is one).
* `fockMat_densityV_diag`: `Σ_HF[γ]_aa` depends only on the diagonal of `γ`.
* `diag_eq_of_hasFirstMoment`: equal diagonals of `G` give equal diagonal first moments.
* `rdm1Ens_diag_eq_of_gibbs` (**L.1**): at finite temperature the diagonal of the thermal `G`
  determines the occupations (any two Hamiltonians, fixed `β`, `μ`).
* `diag_eq_of_greenEns_diag_eq_of_gibbs` (**L.2**, thermal local HK): fixed density–density `V`,
  `β`, `μ`: the local `G` determines every `h_aa`; with the hopping fixed it determines `h`.
* `rdm1Ens_diag_eq_of_gap`, `diag_eq_of_greenEns_diag_eq_of_gap` (**L.3**): the same at zero
  temperature for eigenstate ensembles with a chemical-potential gap (as in C.1).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology

open scoped ComplexOrder

variable {M : ℕ}

/-! ### Density–density interactions -/

/-- The density–density interaction `W = ½ Σ_{a,b} U_ab c_a† c_b† c_b c_a`. -/
def densityV (U : Fin M → Fin M → ℝ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun x y => if x = y then (U x.1 x.2 : ℂ) else 0

/-- The on-site interaction `onsiteV U p` is the density–density interaction with
`U_ab = U [b = p a]`. -/
lemma onsiteV_eq_densityV (U : ℝ) (p : Fin M → Fin M) :
    onsiteV U p = densityV fun a b => if b = p a then U else 0 := by
  ext x y
  simp only [onsiteV, densityV]
  by_cases hxy : x = y
  · subst hxy; split_ifs <;> simp_all
  · simp [hxy]

/-- **The diagonal of the Hartree–Fock matrix** for a density–density interaction:
`F[γ]_aa = h_aa + ½ Σ_b (U_ab + U_ba) γ_bb - U_aa γ_aa`. -/
lemma fockMat_densityV_diag (h : Matrix (Fin M) (Fin M) ℂ) (U : Fin M → Fin M → ℝ)
    (γ : Matrix (Fin M) (Fin M) ℂ) (a : Fin M) :
    fockMat h (densityV U) γ a a =
      h a a + 2⁻¹ * ∑ b, ((U b a : ℂ) + U a b) * γ b b - (U a a : ℂ) * γ a a := by
  rw [fockMat, of_apply]
  simp only [densityV, Prod.mk.injEq, and_true, true_and]
  have h1 : ∀ i k : Fin M, ((if i = k then (U i a : ℂ) else 0) +
      (if i = k then (U a i : ℂ) else 0) - (if i = a ∧ a = k then (U i a : ℂ) else 0) -
      (if a = k ∧ i = a then (U a i : ℂ) else 0)) * γ i k =
      (if i = k then ((U i a : ℂ) + U a i) * γ i i else 0) -
        (if i = a ∧ k = a then 2 * (U a a : ℂ) * γ a a else 0) := by
    intro i k
    by_cases hik : i = k
    · subst hik
      by_cases hia : i = a
      · subst hia; simp; ring
      · simp [hia]
    · by_cases hia : i = a
      · subst hia
        have hka : ¬ k = i := Ne.symm hik
        simp [hik, hka]
      · simp [hik, hia]
  have h2 : ∑ i : Fin M, ∑ k : Fin M, (if i = a ∧ k = a then 2 * (U a a : ℂ) * γ a a else 0) =
      2 * (U a a : ℂ) * γ a a := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · simp
    · intro i _ hi; exact Finset.sum_eq_zero fun k _ => by simp [hi]
    · simp
  have h3 : ∑ i : Fin M, ∑ k : Fin M, (if i = k then ((U i a : ℂ) + U a i) * γ i i else 0) =
      ∑ i, ((U i a : ℂ) + U a i) * γ i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => h1 i k]
  simp only [Finset.sum_sub_distrib]
  rw [h2, h3]
  ring

/-! ### Diagonals of Lehmann sums -/

section Diag

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ} {ω' : κ → ℝ} {W' : κ → Matrix (Fin M) (Fin M) ℂ}

/-- Equal diagonals of two Lehmann sums are equal Lehmann sums of the diagonal parts. -/
lemma lehmann_diagonal
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a, (∑ k, (z - ω k)⁻¹ • W k) a a = (∑ l, (z - ω' l)⁻¹ • W' l) a a) :
    ∀ z : ℂ, 0 < z.im → ∑ k, (z - ω k)⁻¹ • diagonal (diag (W k)) =
      ∑ l, (z - ω' l)⁻¹ • diagonal (diag (W' l)) := by
  intro z hz
  ext a b
  have := hG z hz a
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, diag_apply] at this ⊢
  by_cases hab : a = b
  · subst hab; simpa using this
  · simp [hab]

/-- The diagonal of a `g`-weighted total weight is determined by the diagonal of the sum. -/
lemma diag_sum_smul_eq_of_lehmann
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a, (∑ k, (z - ω k)⁻¹ • W k) a a = (∑ l, (z - ω' l)⁻¹ • W' l) a a)
    (g : ℝ → ℂ) (a : Fin M) :
    (∑ k, g (ω k) • W k) a a = (∑ l, g (ω' l) • W' l) a a := by
  have := congrFun (congrFun (sum_smul_eq_of_lehmann (lehmann_diagonal hG) g) a) a
  simpa only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq, diag_apply] using this

end Diag

/-- Equal diagonals of `G` on the upper half plane give equal diagonal first moments. -/
lemma diag_eq_of_hasFirstMoment {G G' : ℂ → Matrix (Fin M) (Fin M) ℂ}
    {A B : Matrix (Fin M) (Fin M) ℂ} (hA : HasFirstMoment G A) (hB : HasFirstMoment G' B)
    (a : Fin M) (hG : ∀ z : ℂ, 0 < z.im → G z a a = G' z a a) : A a a = B a a := by
  have h1 := (hA.apply_nhds a).apply_nhds a
  have h2 := (hB.apply_nhds a).apply_nhds a
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_gt_atTop 0] with η hη
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  rw [hG _ (by simpa using hη)]

/-! ### Finite temperature -/

section Thermal

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Fock M)) {E : ι → ℝ} {N : ι → ℕ}

/-- **L.1**: at fixed `β` and `μ`, two Gibbs ensembles (of any two Hermitian Hamiltonians) whose
Green's functions have the same diagonal have the same occupations `γ_aa`. -/
theorem rdm1Ens_diag_eq_of_gibbs {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hb : ∀ k, toFockCLM H (b k) = (E k : ℂ) • b k) (hN : ∀ k, IsNState (N k) (b k))
    {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℂ (Fock M)) {E' : κ → ℝ} {N' : κ → ℕ}
    (hb' : ∀ k, toFockCLM H' (b' k) = (E' k : ℂ) • b' k) (hN' : ∀ k, IsNState (N' k) (b' k))
    (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a,
      greenEns H (gibbsWeight β μ E N) b z a a = greenEns H' (gibbsWeight β μ E' N') b' z a a)
    (a : Fin M) :
    rdm1Ens (gibbsWeight β μ E N) b a a = rdm1Ens (gibbsWeight β μ E' N') b' a a := by
  have h1 := congrFun (congrFun (rdm1Ens_transpose_eq_fermi (E := E) b hN β μ) a) a
  have h2 := congrFun (congrFun (rdm1Ens_transpose_eq_fermi (E := E') b' hN' β μ) a) a
  rw [transpose_apply] at h1 h2
  rw [h1, h2]
  exact diag_sum_smul_eq_of_lehmann (ω := fun p : ι × ι => E p.2 - E p.1)
    (ω' := fun p : κ × κ => E' p.2 - E' p.1)
    (fun z hz a => by
      rw [← greenEns_eq_pairs hH b hb _ hz, ← greenEns_eq_pairs hH' b' hb' _ hz]
      exact hG z hz a)
    (fun x => ((fermi β μ x : ℝ) : ℂ)) a

/-- **L.2 (thermal local Hohenberg–Kohn theorem)**: fix a density–density interaction `V`, `β` and
`μ`. If the Gibbs ensembles of `h + V` and `h' + V` have the same local Green's functions `G_aa`,
then `h` and `h'` have the same diagonal (on-site potentials). -/
theorem diag_eq_of_greenEns_diag_eq_of_gibbs {U : Fin M → Fin M → ℝ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h (densityV U)).IsHermitian)
    (hH' : (ham h' (densityV U)).IsHermitian)
    (hb : ∀ k, toFockCLM (ham h (densityV U)) (b k) = (E k : ℂ) • b k)
    (hN : ∀ k, IsNState (N k) (b k))
    {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℂ (Fock M)) {E' : κ → ℝ} {N' : κ → ℕ}
    (hb' : ∀ k, toFockCLM (ham h' (densityV U)) (b' k) = (E' k : ℂ) • b' k)
    (hN' : ∀ k, IsNState (N' k) (b' k)) (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a,
      greenEns (ham h (densityV U)) (gibbsWeight β μ E N) b z a a =
        greenEns (ham h' (densityV U)) (gibbsWeight β μ E' N') b' z a a)
    (a : Fin M) : h a a = h' a a := by
  have : Nonempty ι := b.toBasis.index_nonempty
  have : Nonempty κ := b'.toBasis.index_nonempty
  have hM := diag_eq_of_hasFirstMoment
    (hasFirstMoment_greenEns hH (sum_gibbsWeight β μ E N) hb fun k => b.orthonormal.1 k)
    (hasFirstMoment_greenEns hH' (sum_gibbsWeight β μ E' N') hb' fun k => b'.orthonormal.1 k) a
    (fun z hz => hG z hz a)
  have hγ := rdm1Ens_diag_eq_of_gibbs b hH hH' hb hN b' hb' hN' β μ hG
  rw [fockMat_densityV_diag, fockMat_densityV_diag] at hM
  simp only [hγ] at hM
  linear_combination hM

/-- **L.2 with fixed hopping**: if moreover `h` and `h'` agree off the diagonal, then `h = h'`. -/
theorem eq_of_greenEns_diag_eq_of_gibbs {U : Fin M → Fin M → ℝ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h (densityV U)).IsHermitian)
    (hH' : (ham h' (densityV U)).IsHermitian)
    (hb : ∀ k, toFockCLM (ham h (densityV U)) (b k) = (E k : ℂ) • b k)
    (hN : ∀ k, IsNState (N k) (b k))
    {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℂ (Fock M)) {E' : κ → ℝ} {N' : κ → ℕ}
    (hb' : ∀ k, toFockCLM (ham h' (densityV U)) (b' k) = (E' k : ℂ) • b' k)
    (hN' : ∀ k, IsNState (N' k) (b' k)) (β μ : ℝ)
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a,
      greenEns (ham h (densityV U)) (gibbsWeight β μ E N) b z a a =
        greenEns (ham h' (densityV U)) (gibbsWeight β μ E' N') b' z a a)
    (hhop : ∀ a c, a ≠ c → h a c = h' a c) : h = h' := by
  ext a c
  by_cases hac : a = c
  · subst hac
    exact diag_eq_of_greenEns_diag_eq_of_gibbs b hH hH' hb hN b' hb' hN' β μ hG a
  · exact hhop a c hac

end Thermal

/-! ### Zero temperature, in a chemical-potential gap -/

/-- A cutoff separating the active transitions recovers occupations from local Green functions. -/
theorem rdm1Ens_diag_eq_of_activeGap {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hc : IsNumConserving H) (hc' : IsNumConserving H') {N : ℕ}
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : IsActiveGap hH N w Ψ E μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM H' (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : IsActiveGap hH' N w' Ψ' E' μ')
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a, greenEns H w Ψ z a a = greenEns H' w' Ψ' z a a) (a : Fin M) :
    rdm1Ens w Ψ a a = rdm1Ens w' Ψ' a a := by
  set W := ensWeight hH N w Ψ
  set W' := ensWeight hH' N w' Ψ'
  have hpsd : ∀ {ν : Type} (V : ν → Matrix (Fin M) (Fin M) ℂ), (∀ k, (V k).PosSemidef) →
      ∀ k, (diagonal (diag (V k))).PosSemidef := by
    intro ν V hV k
    rw [posSemidef_diagonal_iff]
    exact fun i => (hV k).diag_nonneg
  have hdiag : ∀ {ν : Type} [Fintype ν] (c : ν → ℂ) (V : ν → Matrix (Fin M) (Fin M) ℂ),
      ∑ k, c k • diagonal (diag (V k)) = diagonal (diag (∑ k, c k • V k)) := by
    intro ν _ c V
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply, hij]
  have hT := eq_of_sum_lt_of_trace (hpsd W (ensWeight_posSemidef hens.1 Ψ))
    (hpsd W' (ensWeight_posSemidef hens'.1 Ψ'))
    (lehmann_diagonal fun z hz a => by
      rw [← greenEns_eq_ensSector (hH := hH) hc hens.2.2 hΨ hz,
        ← greenEns_eq_ensSector (hH := hH') hc' hens'.2.2 hΨ' hz]
      exact hG z hz a)
    (by rw [hdiag, sum_lt_ensWeight_of_activeGap (hH := hH) hens.2.2 hgap])
    (by rw [hdiag, sum_lt_ensWeight_of_activeGap (hH := hH') hens'.2.2 hgap'])
    (by
      rw [trace_diagonal, trace_diagonal]
      change (rdm1Ens w Ψ)ᵀ.trace = (rdm1Ens w' Ψ')ᵀ.trace
      rw [trace_transpose, trace_transpose, trace_rdm1Ens hens, trace_rdm1Ens hens'])
  have := congrFun (congrFun hT a) a
  simpa only [diagonal_apply_eq, diag_apply, transpose_apply] using this

/-- Theorem 7 at zero temperature with gaps on active transitions. -/
theorem diag_eq_of_greenEns_diag_eq_of_activeGap {U : Fin M → Fin M → ℝ} {N : ℕ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h (densityV U)).IsHermitian)
    (hH' : (ham h' (densityV U)).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h (densityV U)) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : IsActiveGap hH N w Ψ E μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ')
    (hΨ' : ∀ k, toFockCLM (ham h' (densityV U)) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : IsActiveGap hH' N w' Ψ' E' μ')
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a,
      greenEns (ham h (densityV U)) w Ψ z a a = greenEns (ham h' (densityV U)) w' Ψ' z a a)
    (a : Fin M) : h a a = h' a a := by
  have hM := diag_eq_of_hasFirstMoment
    (hasFirstMoment_greenEns hH hens.2.1 hΨ fun k => (hens.2.2 k).1)
    (hasFirstMoment_greenEns hH' hens'.2.1 hΨ' fun k => (hens'.2.2 k).1) a (fun z hz => hG z hz a)
  have hγ := rdm1Ens_diag_eq_of_activeGap hH hH' (isNumConserving_ham h _) (isNumConserving_ham h' _)
    hens hΨ hgap hens' hΨ' hgap' hG
  rw [fockMat_densityV_diag, fockMat_densityV_diag] at hM
  simp only [hγ] at hM
  linear_combination hM

/-- **L.3**: fix `N`. For ensembles of `N`-particle eigenstates of two Hermitian number-conserving
Hamiltonians whose levels all have `μ` (resp. `μ'`) in their chemical-potential gap, equal
diagonals of the retarded Green's functions give equal occupations `γ_aa`. -/
theorem rdm1Ens_diag_eq_of_gap {H H' : FockOp M} (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hc : IsNumConserving H) (hc' : IsNumConserving H') {N : ℕ}
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM H (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap H N (E k) μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ') (hΨ' : ∀ k, toFockCLM H' (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : ∀ k, IsChemGap H' N (E' k) μ')
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a, greenEns H w Ψ z a a = greenEns H' w' Ψ' z a a) (a : Fin M) :
    rdm1Ens w Ψ a a = rdm1Ens w' Ψ' a a :=
  rdm1Ens_diag_eq_of_activeGap hH hH' hc hc' hens hΨ (activeGap_of_chemGap hc hgap w Ψ)
    hens' hΨ' (activeGap_of_chemGap hc' hgap' w' Ψ') hG a

/-- **L.3 (zero-temperature local Hohenberg–Kohn theorem)**: fix a density–density interaction
`V` and `N`. For ensembles of `N`-particle eigenstates of `h + V` and `h' + V` with a
chemical-potential gap, equal local Green's functions `G_aa` give `h_aa = h'_aa`. -/
theorem diag_eq_of_greenEns_diag_eq_of_gap {U : Fin M → Fin M → ℝ} {N : ℕ}
    {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h (densityV U)).IsHermitian)
    (hH' : (ham h' (densityV U)).IsHermitian)
    {n n' : ℕ} {w : Fin n → ℝ} {Ψ : Fin n → Fock M} {E : Fin n → ℝ} {μ : ℝ}
    (hens : IsNEnsemble N w Ψ) (hΨ : ∀ k, toFockCLM (ham h (densityV U)) (Ψ k) = (E k : ℂ) • Ψ k)
    (hgap : ∀ k, IsChemGap (ham h (densityV U)) N (E k) μ)
    {w' : Fin n' → ℝ} {Ψ' : Fin n' → Fock M} {E' : Fin n' → ℝ} {μ' : ℝ}
    (hens' : IsNEnsemble N w' Ψ')
    (hΨ' : ∀ k, toFockCLM (ham h' (densityV U)) (Ψ' k) = (E' k : ℂ) • Ψ' k)
    (hgap' : ∀ k, IsChemGap (ham h' (densityV U)) N (E' k) μ')
    (hG : ∀ z : ℂ, 0 < z.im → ∀ a,
      greenEns (ham h (densityV U)) w Ψ z a a = greenEns (ham h' (densityV U)) w' Ψ' z a a)
    (a : Fin M) : h a a = h' a a :=
  diag_eq_of_greenEns_diag_eq_of_activeGap hH hH' hens hΨ
    (activeGap_of_chemGap (isNumConserving_ham h _) hgap w Ψ)
    hens' hΨ' (activeGap_of_chemGap (isNumConserving_ham h' _) hgap' w' Ψ') hG a

end QM.Green
