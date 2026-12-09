/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.Matrix.ReflectionTraceNorm

/-!
# The flux phase of the half-filled band (free electrons)

Non-interacting electrons hop on a finite graph with a Hermitian hopping matrix
`T_xy = |t_xy| e^{iθ_xy}`. The moduli `|t_xy|` are fixed; the phases (a magnetic field) are free.
Only the gauge-invariant fluxes through closed loops matter. The **flux-phase problem** asks which
fluxes minimise the energy of the half-filled band, the free Fermi sea that fills every negative
level, `E(T) = Σ_k min (ε_k, 0) = (Tr T - Tr |T|)/2`.

E. H. Lieb (*Flux phase of the half-filled band*, PRL 73, 2158 (1994)) proved by reflection
positivity that, for graphs with a mirror symmetry, the optimal flux through a square face cut by
the mirror is `π`. This file formalises the free-electron case.

* **Reflection bound** (`fermiSeaEnergy_reflection`). Split the sites into two halves `L ≅ R`,
  `T = [[A, B], [B, C]]`, with positive semidefinite hopping `B` across the mirror. Then
  `2 E(T) ≥ E([[A, B], [B, -A]]) + E([[-C, B], [B, C]]) + Re Tr (A + C)`. The two configurations
  on the right are obtained by reflecting one half onto the other. The proof is
  `Matrix.trace_cfc_abs_reflection_le`.
* **Ladders** (`ladder_flux_phase`). On the two-leg ladder with `n` rungs, equal hopping moduli on
  the two legs, and arbitrary complex amplitudes, the energy is at least that of the **π-flux
  ladder**, which has real hoppings `|t_j|` on one leg, `-|t_j|` on the other and `|r_j|` on the
  rungs, so a flux `π` through every square plaquette. This is Lieb's theorem for the ladder: every
  plaquette is cut by the mirror between the legs.

## Main definitions

* `QM.ManyBody.fermiSeaEnergy T`: `Re Tr min (T, 0)`, the half-filled free-electron energy.
* `QM.ManyBody.legHop n t`: the hopping matrix of a path `0 - 1 - ... - (n-1)` with amplitudes `t j`
  on the bond `j → j+1`.
* `QM.ManyBody.ladderHop tL tR r`: the two-leg ladder, with legs `tL`, `tR` and rungs `r`.

## Main results

* `QM.ManyBody.fermiSeaEnergy_eq_sum`, `QM.ManyBody.fermiSeaEnergy_eq`.
* `QM.ManyBody.fermiSeaEnergy_reflection`: Lieb's reflection bound.
* `QM.ManyBody.ladder_flux_phase`: π flux per plaquette minimises the half-filled ladder energy.
-/

namespace QM.ManyBody

open Matrix Complex
open scoped ComplexOrder

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The half-filled free-electron energy** `E(T) = Σ_k min (ε_k, 0)`: every negative level of the
one-particle hopping matrix `T` is filled. Defined as `Re Tr min (T, 0)` by the continuous
functional calculus. -/
noncomputable def fermiSeaEnergy (T : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x : ℝ => min x 0) T).trace.re

/-- `E(T) = Σ_k min (ε_k, 0)`. -/
theorem fermiSeaEnergy_eq_sum {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    fermiSeaEnergy T = ∑ i, min (hT.eigenvalues i) 0 := by
  rw [fermiSeaEnergy, hT.trace_cfc hT.eigenvectorBasis (E := hT.eigenvalues) (fun k => by
    rw [hT.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]), Complex.re_sum]
  simp

/-- `E(T) = (Re Tr T - Tr |T|)/2`. -/
theorem fermiSeaEnergy_eq {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    fermiSeaEnergy T = (T.trace.re - (cfc (fun x : ℝ => |x|) T).trace.re) / 2 := by
  rw [fermiSeaEnergy_eq_sum hT, hT.trace_cfc_abs, hT.trace_eq_sum_eigenvalues, Complex.re_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change min _ 0 = (((hT.eigenvalues i : ℂ)).re - _) / 2
  rw [Complex.ofReal_re]
  rcases le_total (hT.eigenvalues i) 0 with h | h
  · rw [min_eq_left h, abs_of_nonpos h]; ring
  · rw [min_eq_right h, abs_of_nonneg h]; ring

/-- Hermitian matrices with the same characteristic polynomial have the same energy. -/
theorem fermiSeaEnergy_congr_charpoly {T T' : Matrix ι ι ℂ} (hT : T.IsHermitian)
    (hT' : T'.IsHermitian) (h : T.charpoly = T'.charpoly) :
    fermiSeaEnergy T = fermiSeaEnergy T' := by
  rw [fermiSeaEnergy_eq_sum hT, fermiSeaEnergy_eq_sum hT',
    (IsHermitian.eigenvalues_eq_eigenvalues_iff hT hT').mpr h]

/-- **Gauge invariance**: a site-dependent phase `x ↦ φ_x`, `|φ_x| = 1`, does not change the
energy. -/
theorem fermiSeaEnergy_gauge {T : Matrix ι ι ℂ} (hT : T.IsHermitian) {φ : ι → ℂ}
    (hφ : ∀ i, ‖φ i‖ = 1) :
    fermiSeaEnergy (diagonal φ * T * (diagonal φ)ᴴ) = fermiSeaEnergy T := by
  refine fermiSeaEnergy_congr_charpoly (isHermitian_mul_mul_conjTranspose _ hT) hT ?_
  have hu : (diagonal φ)ᴴ * diagonal φ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hφ i]
    simp
  rw [mul_assoc, charpoly_mul_comm, mul_assoc, hu, mul_one]

/-- Exchanging the two halves does not change the energy. -/
theorem fermiSeaEnergy_fromBlocks_swap {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B C D : Matrix κ κ ℂ) (h : (fromBlocks A B C D).IsHermitian) :
    fermiSeaEnergy (fromBlocks A B C D) = fermiSeaEnergy (fromBlocks D C B A) := by
  have hs : fromBlocks D C B A = reindex (Equiv.sumComm κ κ) (Equiv.sumComm κ κ)
      (fromBlocks A B C D) := by
    rw [reindex_apply]
    exact (fromBlocks_submatrix_sum_swap_sum_swap A B C D).symm
  have h' : (fromBlocks D C B A).IsHermitian := by
    rw [hs, reindex_apply]; exact h.submatrix _
  refine fermiSeaEnergy_congr_charpoly h h' ?_
  rw [hs, charpoly_reindex]

end Energy

section Reflection

variable {n : ℕ}

private lemma trace_fromBlocks' {κ : Type*} [Fintype κ] (A B C D : Matrix κ κ ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- **Lieb's reflection bound for the half-filled band.** Split the sites into two mirror halves,
`T = [[A, B], [B, C]]`, with positive semidefinite hopping `B` across the mirror. Then
`2 E(T) ≥ E([[A, B], [B, -A]]) + E([[-C, B], [B, C]]) + Re Tr (A + C)`. -/
theorem fermiSeaEnergy_reflection {A B C : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (hB : B.PosSemidef) :
    fermiSeaEnergy (fromBlocks A B B (-A)) + fermiSeaEnergy (fromBlocks (-C) B B C) +
        (A.trace + C.trace).re ≤ 2 * fermiSeaEnergy (fromBlocks A B B C) := by
  rw [fermiSeaEnergy_eq (hA.fromBlocks hB.isHermitian hA.neg),
    fermiSeaEnergy_eq (hC.neg.fromBlocks hB.isHermitian hC),
    fermiSeaEnergy_eq (hA.fromBlocks hB.isHermitian hC)]
  have h := trace_cfc_abs_reflection_le hA hC hB
  simp only [trace_fromBlocks', trace_neg, Complex.add_re, Complex.neg_re] at h ⊢
  linarith

end Reflection

section Ladder

/-- The hopping matrix of the path `0 - 1 - ... - (n-1)`, with amplitude `t j` for the hop
`j+1 → j` (matrix entry `(j, j+1)`) and `conj (t j)` for the reverse hop. -/
def legHop (n : ℕ) (t : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (j : ℕ) = i + 1 then t i else if (i : ℕ) = j + 1 then star (t j) else 0

/-- **The two-leg ladder** with `n` rungs: legs `tL` (sites `Sum.inl j`) and `tR`
(sites `Sum.inr j`), rung amplitudes `r j` between `Sum.inl j` and `Sum.inr j`. -/
def ladderHop {n : ℕ} (tL tR : ℕ → ℂ) (r : Fin n → ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (legHop n tL) (diagonal r) (diagonal (star r)) (legHop n tR)

/-- **The π-flux ladder**: hoppings `|t_j|` on the first leg, `-|t_j|` on the second leg and
`|r_j|` on the rungs. Every square plaquette carries the flux `π`. -/
noncomputable def piFluxLadder {n : ℕ} (t : ℕ → ℂ) (r : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  ladderHop (fun j => (‖t j‖ : ℂ)) (fun j => -(‖t j‖ : ℂ)) (fun j => (‖r j‖ : ℂ))

variable {n : ℕ}

theorem legHop_isHermitian (t : ℕ → ℂ) : (legHop n t).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, legHop]
  split_ifs <;> first | (exfalso; omega) | simp_all

/-- `legHop n t` depends only on the amplitudes of the bonds `j → j + 1` with `j + 1 < n`. -/
theorem legHop_congr {t t' : ℕ → ℂ} (h : ∀ j, j + 1 < n → t j = t' j) :
    legHop n t = legHop n t' := by
  ext i j
  simp only [legHop]
  split_ifs with h2 h1
  · exact h i (by omega)
  · rw [h j (by omega)]
  · rfl

theorem trace_legHop (t : ℕ → ℂ) : (legHop n t).trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [legHop]

theorem legHop_neg (t : ℕ → ℂ) : legHop n (fun j => -t j) = -legHop n t := by
  ext i j
  change legHop n (fun j => -t j) i j = -(legHop n t i j)
  simp only [legHop]
  split_ifs <;> simp

/-- A diagonal gauge transformation of a path: `t j ↦ φ_j t_j conj φ_{j+1}`. -/
theorem legHop_gauge (t φ : ℕ → ℂ) :
    diagonal (fun i : Fin n => φ i) * legHop n t * (diagonal fun i : Fin n => φ i)ᴴ =
      legHop n (fun j => φ j * t j * star (φ (j + 1))) := by
  ext i j
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [legHop, Pi.star_apply]
  split_ifs with h2 h1
  · rw [h2]
  · rw [h1, star_mul, star_mul, star_star]; ring
  · simp

/-- The phases that make every hopping of a path real and nonnegative:
`φ_j = Π_{k<j} e^{i arg t_k}`. -/
noncomputable def legPhase (t : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∏ k ∈ Finset.range j, exp (arg (t k) * I)

theorem norm_legPhase (t : ℕ → ℂ) (j : ℕ) : ‖legPhase t j‖ = 1 := by
  rw [legPhase, norm_prod]
  exact Finset.prod_eq_one fun k _ => norm_exp_ofReal_mul_I _

private lemma mul_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

theorem legPhase_mul (t : ℕ → ℂ) (j : ℕ) :
    legPhase t j * t j * star (legPhase t (j + 1)) = (‖t j‖ : ℂ) := by
  set e := exp (arg (t j) * I) with he_def
  have hs : legPhase t (j + 1) = legPhase t j * e := Finset.prod_range_succ _ _
  have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I _
  have ht : t j = ‖t j‖ * e := (norm_mul_exp_arg_mul_I (t j)).symm
  rw [hs, star_mul]
  conv_lhs => rw [ht]
  rw [show legPhase t j * (↑‖t j‖ * e) * (star e * star (legPhase t j)) =
      ↑‖t j‖ * (legPhase t j * star (legPhase t j)) * (e * star e) by ring,
    mul_star_of_norm_one (norm_legPhase t j), mul_star_of_norm_one he]
  ring

/-- Every path can be gauged to real nonnegative hoppings `|t_j|`. -/
theorem legHop_gauge_norm (t : ℕ → ℂ) :
    diagonal (fun i : Fin n => legPhase t i) * legHop n t *
        (diagonal fun i : Fin n => legPhase t i)ᴴ = legHop n (fun j => (‖t j‖ : ℂ)) := by
  rw [legHop_gauge]
  congr 1
  funext j
  exact legPhase_mul t j

/-- A diagonal gauge transformation acting on both halves of a block matrix. -/
private lemma fromBlocks_gauge (φ ψ : Fin n → ℂ) (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    diagonal (Sum.elim φ ψ) * fromBlocks A B C D * (diagonal (Sum.elim φ ψ))ᴴ =
      fromBlocks (diagonal φ * A * (diagonal φ)ᴴ) (diagonal φ * B * (diagonal ψ)ᴴ)
        (diagonal ψ * C * (diagonal φ)ᴴ) (diagonal ψ * D * (diagonal ψ)ᴴ) := by
  rw [← fromBlocks_diagonal, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp

private lemma diagonal_star_norm (r : Fin n → ℂ) :
    diagonal (star fun j => (‖r j‖ : ℂ)) = diagonal fun j => (‖r j‖ : ℂ) := by
  congr 1

/-- The π-flux ladder is the reflection-symmetric configuration `[[A₀, B₀], [B₀, -A₀]]`. -/
private lemma piFluxLadder_eq (t : ℕ → ℂ) (r : Fin n → ℂ) :
    piFluxLadder t r = fromBlocks (legHop n fun j => (‖t j‖ : ℂ)) (diagonal fun j => (‖r j‖ : ℂ))
      (diagonal fun j => (‖r j‖ : ℂ)) (-legHop n fun j => (‖t j‖ : ℂ)) := by
  rw [piFluxLadder, ladderHop, diagonal_star_norm, legHop_neg]

private lemma posSemidef_diagonal_norm (r : Fin n → ℂ) :
    (diagonal fun j => (‖r j‖ : ℂ)).PosSemidef :=
  PosSemidef.diagonal fun j => by simp [Complex.zero_le_real]

private lemma piFluxLadder_isHermitian (t : ℕ → ℂ) (r : Fin n → ℂ) :
    (piFluxLadder t r).IsHermitian := by
  rw [piFluxLadder_eq]
  exact (legHop_isHermitian _).fromBlocks (posSemidef_diagonal_norm r).isHermitian
    (legHop_isHermitian _).neg

/-- The reflected configuration `[[-C, B₀], [B₀, C]]` of any leg `C` with moduli `|t_j|` has the
energy of the π-flux ladder. -/
private lemma fermiSeaEnergy_reflected (t t' : ℕ → ℂ) (ht : ∀ j, j + 1 < n → ‖t' j‖ = ‖t j‖)
    (r : Fin n → ℂ) :
    fermiSeaEnergy (fromBlocks (-legHop n t') (diagonal fun j => (‖r j‖ : ℂ))
      (diagonal fun j => (‖r j‖ : ℂ)) (legHop n t')) = fermiSeaEnergy (piFluxLadder t r) := by
  have hC := legHop_isHermitian (n := n) t'
  have hB := posSemidef_diagonal_norm r
  rw [fermiSeaEnergy_fromBlocks_swap _ _ _ _ (hC.neg.fromBlocks hB.isHermitian hC)]
  set χ : Fin n → ℂ := fun i => legPhase t' i
  have hχ : ∀ i, ‖χ i‖ = 1 := fun i => norm_legPhase t' i
  rw [← fermiSeaEnergy_gauge (hC.fromBlocks hB.isHermitian hC.neg) (φ := Sum.elim χ χ)
    (fun i => by cases i <;> exact hχ _), fromBlocks_gauge]
  have hdiag : diagonal χ * (diagonal fun j => (‖r j‖ : ℂ)) * (diagonal χ)ᴴ =
      diagonal fun j => (‖r j‖ : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext j
    simp only [Pi.star_apply]
    rw [mul_comm (χ j), mul_assoc, mul_star_of_norm_one (hχ j), mul_one]
  have hleg : diagonal χ * legHop n t' * (diagonal χ)ᴴ = legHop n fun j => (‖t j‖ : ℂ) := by
    rw [legHop_gauge_norm]
    exact legHop_congr fun j hj => by rw [ht j hj]
  rw [hdiag, mul_neg, neg_mul, hleg, piFluxLadder_eq]

/-- **The flux-phase theorem for the half-filled ladder** (free electrons; E. H. Lieb, PRL 73,
2158 (1994)). On the two-leg ladder with `n` rungs, let the hopping amplitudes `tL j`, `tR j` on
the two legs have equal moduli on every bond (`j + 1 < n`) and let the rung amplitudes `r j` be
arbitrary. Then the
half-filled energy is at least that of the π-flux ladder, which carries the flux `π` through every
square plaquette. -/
theorem ladder_flux_phase (tL tR : ℕ → ℂ) (r : Fin n → ℂ)
    (ht : ∀ j, j + 1 < n → ‖tR j‖ = ‖tL j‖) :
    fermiSeaEnergy (piFluxLadder tL r) ≤ fermiSeaEnergy (ladderHop tL tR r) := by
  -- gauge: the first leg real and nonnegative, the rungs real and nonnegative
  set φ : Fin n → ℂ := fun i => legPhase tL i
  set ψ : Fin n → ℂ := fun i => φ i * exp (arg (r i) * I)
  have hφ : ∀ i, ‖φ i‖ = 1 := fun i => norm_legPhase tL i
  have hψ : ∀ i, ‖ψ i‖ = 1 := fun i => by
    simp only [ψ, norm_mul, hφ i, norm_exp_ofReal_mul_I, one_mul]
  have hT : (ladderHop tL tR r).IsHermitian := by
    refine (legHop_isHermitian _).fromBlocks ?_ (legHop_isHermitian _)
    rw [diagonal_conjTranspose]
  have hU : ∀ i, ‖Sum.elim φ ψ i‖ = 1 := fun i => by cases i <;> simp [hφ, hψ]
  rw [← fermiSeaEnergy_gauge hT hU, ladderHop, fromBlocks_gauge]
  -- the gauged blocks
  set Ψ : ℕ → ℂ := fun j => if h : j < n then ψ ⟨j, h⟩ else 0
  set t' : ℕ → ℂ := fun j => Ψ j * tR j * star (Ψ (j + 1))
  have hA : diagonal φ * legHop n tL * (diagonal φ)ᴴ = legHop n fun j => (‖tL j‖ : ℂ) :=
    legHop_gauge_norm tL
  have hkey : ∀ j, φ j * r j * star (ψ j) = (‖r j‖ : ℂ) := by
    intro j
    set e := exp (arg (r j) * I) with he_def
    have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I _
    have hr : r j = ‖r j‖ * e := (norm_mul_exp_arg_mul_I (r j)).symm
    simp only [ψ, star_mul]
    rw [← he_def]
    conv_lhs => rw [hr]
    rw [show φ j * (↑‖r j‖ * e) * (star e * star (φ j)) =
        ↑‖r j‖ * (φ j * star (φ j)) * (e * star e) by ring,
      mul_star_of_norm_one (hφ j), mul_star_of_norm_one he]
    ring
  have hB : diagonal φ * diagonal r * (diagonal ψ)ᴴ = diagonal fun j => (‖r j‖ : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext j
    exact hkey j
  have hB' : diagonal ψ * diagonal (star r) * (diagonal φ)ᴴ = diagonal fun j => (‖r j‖ : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext j
    have := congrArg star (hkey j)
    simp only [star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at this
    simp only [Pi.star_apply, Complex.star_def]
    rw [← this]; ring
  have hΨ : (fun i : Fin n => Ψ i) = ψ := by
    funext i; simp [Ψ, i.2]
  have hD : diagonal ψ * legHop n tR * (diagonal ψ)ᴴ = legHop n t' := by
    have h := legHop_gauge (n := n) tR Ψ
    rw [hΨ] at h
    exact h
  have ht' : ∀ j, j + 1 < n → ‖t' j‖ = ‖tL j‖ := by
    intro j hj
    simp [t', Ψ, show j < n by omega, hj, hψ, ht j hj]
  rw [hA, hB, hB', hD]
  -- the reflection bound
  have hA0 := legHop_isHermitian (n := n) fun j => (‖tL j‖ : ℂ)
  have hC0 := legHop_isHermitian (n := n) t'
  have hR := fermiSeaEnergy_reflection hA0 hC0 (posSemidef_diagonal_norm r)
  rw [trace_legHop, trace_legHop, add_zero, Complex.zero_re, add_zero,
    fermiSeaEnergy_reflected tL t' ht' r, ← piFluxLadder_eq] at hR
  linarith

end Ladder

end QM.ManyBody
