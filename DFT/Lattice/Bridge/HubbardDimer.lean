/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.Duality
import DFT.Lattice.TDDFT.Frozen

/-!
# The Hubbard dimer functional at zero site imbalance (K4, first milestone)

The half-filled Hubbard dimer `hubD t U` (one up and one down electron, hopping `t`, on-site `U`,
configuration `(a, b)` at index `2a + b`) with site occupations `occD`. With
`c = √(U² + 16t²)` the singlet ground state at zero potential is
`ψ₀ ∝ ((c - U)/2, 2t, 2t, (c - U)/2)` with energy `E₀ = (U - c)/2`, and its density is one
electron per site. Lieb duality then evaluates the constrained-search functional at the
symmetric density.

## Main results

* `qf_hubD_ge`: `E₀ ‖φ‖² ≤ ⟨φ, hubD φ⟩` for every `φ` (sum of squares).
* `gsEnergy_hubD`: the ground-state energy of `hubD t U` is `(U - √(U² + 16t²))/2`.
* `isGroundState_hubDGround`, `dens_hubDGround`: the explicit normalized ground state has density
  `(1, 1)`.
* `lieb_hubD_symmetric`: Lieb's functional of the dimer at the symmetric density `(1, 1)` is
  `(U - √(U² + 16t²))/2`.
-/

open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT

open QM.Finite

namespace DFT.Lattice.Bridge

open Matrix

namespace HubbardDimer

variable (t U : ℝ)

/-- `c = √(U² + 16t²)`. -/
noncomputable def cH : ℝ := Real.sqrt (U ^ 2 + 16 * t ^ 2)

/-- The ground-state energy `E₀ = (U - c)/2` of the half-filled dimer. -/
noncomputable def E0 : ℝ := (U - cH t U) / 2

/-- The normalization `𝒩 = √(c (c - U))` of `((c - U)/2, 2t, 2t, (c - U)/2)`. -/
noncomputable def nH : ℝ := Real.sqrt (cH t U * (cH t U - U))

/-- The normalized singlet ground state of `hubD t U`. -/
noncomputable def hubDGround : Fin 4 → ℝ :=
  ![(cH t U - U) / 2 / nH t U, 2 * t / nH t U, 2 * t / nH t U, (cH t U - U) / 2 / nH t U]

variable {t U}

lemma cH_sq : cH t U ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)

lemma cH_nonneg : 0 ≤ cH t U := Real.sqrt_nonneg _

lemma abs_le_cH : |U| ≤ cH t U := by
  rw [cH, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma abs_lt_cH (ht : t ≠ 0) : |U| < cH t U := by
  rw [cH, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := pow_pos (sq_pos_of_ne_zero ht) 1; nlinarith)

lemma cH_sub_pos (ht : t ≠ 0) : 0 < cH t U - U := by
  linarith [le_abs_self U, abs_lt_cH (U := U) ht]

lemma nH_sq (ht : t ≠ 0) : nH t U ^ 2 = cH t U * (cH t U - U) :=
  Real.sq_sqrt (mul_nonneg cH_nonneg (cH_sub_pos ht).le)

lemma nH_pos (ht : t ≠ 0) : 0 < nH t U :=
  Real.sqrt_pos.mpr (mul_pos (lt_of_le_of_lt (abs_nonneg U) (abs_lt_cH ht)) (cH_sub_pos ht))

/-- `E₀` is the lower root of `E² - U E - 4t² = 0`. -/
lemma E0_quadratic : E0 t U ^ 2 - U * E0 t U = 4 * t ^ 2 := by
  have := cH_sq (t := t) (U := U)
  unfold E0; nlinarith

lemma E0_nonpos : E0 t U ≤ 0 := by
  unfold E0; linarith [le_abs_self U, abs_le_cH (t := t) (U := U)]

lemma E0_le_U : E0 t U ≤ U := by
  unfold E0; linarith [neg_abs_le U, abs_le_cH (t := t) (U := U)]

/-- **Variational lower bound.** `E₀ ‖φ‖² ≤ ⟨φ, hubD φ⟩`: in the variables `p = φ₀ + φ₃`,
`m = φ₀ - φ₃`, `q = φ₁ + φ₂`, `r = φ₁ - φ₂` the difference is
`(U - E₀) m²/2 - E₀ r²/2 + [(U - E₀) p² - 4t p q - E₀ q²]/2`, and the last bracket is a
perfect square because its discriminant `4t² - (U - E₀)(-E₀)` vanishes. -/
theorem qf_hubD_ge (φ : Fin 4 → ℝ) : E0 t U * (φ ⬝ᵥ φ) ≤ qf (hubD t U) φ := by
  have hq := E0_quadratic (t := t) (U := U)
  have h0 := E0_nonpos (t := t) (U := U)
  have hU := E0_le_U (t := t) (U := U)
  set E := E0 t U
  simp only [qf, hubD, dotProduct, mulVec, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_two, cons_val_three, empty_val', cons_val_fin_one, head_cons,
    tail_cons, head_fin_const]
  set p := φ 0 + φ 3
  set q := φ 1 + φ 2
  -- `(U - E)·[(U - E) p² - 4t p q - E q²] = ((U - E) p - 2t q)²`
  have hsq : 0 ≤ (U - E) * ((U - E) * p ^ 2 - 4 * t * p * q - E * q ^ 2) := by
    have : (U - E) * ((U - E) * p ^ 2 - 4 * t * p * q - E * q ^ 2)
        = ((U - E) * p - 2 * t * q) ^ 2 := by nlinarith
    rw [this]; positivity
  have hblock : 0 ≤ (U - E) * p ^ 2 - 4 * t * p * q - E * q ^ 2 := by
    rcases hU.lt_or_eq with hlt | heq
    · exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hlt)).mp hsq
    · -- `E = U` forces `t = 0` and `E ≤ 0`
      have ht : t = 0 := by rw [heq] at hq; nlinarith
      subst ht; rw [← heq]; nlinarith [sq_nonneg q]
  nlinarith [sq_nonneg (φ 0 - φ 3), sq_nonneg (φ 1 - φ 2)]

lemma hubDGround_norm (ht : t ≠ 0) : hubDGround t U ⬝ᵥ hubDGround t U = 1 := by
  have hn := nH_sq (U := U) ht
  have hp := (nH_pos (U := U) ht).ne'
  have hc := cH_sq (t := t) (U := U)
  simp only [hubDGround, dotProduct, Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val_two,
    cons_val_three, head_cons, tail_cons]
  field_simp
  linarith [hn, hc]

/-- `hubD ψ₀ = E₀ ψ₀`. -/
lemma hubD_mulVec_ground (ht : t ≠ 0) : hubD t U *ᵥ hubDGround t U = E0 t U • hubDGround t U := by
  have hp := (nH_pos (U := U) ht).ne'
  have hc := cH_sq (t := t) (U := U)
  funext i
  fin_cases i <;>
  · simp [hubD, hubDGround, E0, mulVec, dotProduct, Fin.sum_univ_four]
    field_simp
    linarith [hc]

lemma qf_hubDGround (ht : t ≠ 0) : qf (hubD t U) (hubDGround t U) = E0 t U := by
  unfold qf
  rw [hubD_mulVec_ground ht, dotProduct_smul, hubDGround_norm ht, smul_eq_mul, mul_one]

/-- **Ground-state energy of the half-filled dimer.** -/
theorem gsEnergy_hubD (ht : t ≠ 0) :
    gsEnergy (hubD t U) = (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 := by
  change gsEnergy (hubD t U) = E0 t U
  refine le_antisymm ((gsEnergy_le (hubD_isSymm t U) (hubDGround_norm ht)).trans
    (qf_hubDGround ht).le) ?_
  obtain ⟨g, hg, hn⟩ := exists_groundState (hubD_isSymm t U)
  rw [← qf_groundState_eq (hubD_isSymm t U) hg hn]
  simpa [hn] using qf_hubD_ge (t := t) (U := U) g

theorem isGroundState_hubDGround (ht : t ≠ 0) : IsGroundState (hubD t U) (hubDGround t U) :=
  isGroundState_of_qf_eq (hubD_isSymm t U) (hubDGround_norm ht)
    ((qf_hubDGround ht).trans (gsEnergy_hubD ht).symm)

/-- The ground state has one electron on each site. -/
theorem dens_hubDGround (ht : t ≠ 0) : dens occD (hubDGround t U) = fun _ => 1 := by
  have hn := nH_sq (U := U) ht
  have hp := (nH_pos (U := U) ht).ne'
  have hc := cH_sq (t := t) (U := U)
  funext i
  fin_cases i <;>
  · simp [dens, occD, hubDGround, Fin.sum_univ_four]
    field_simp
    linarith [hn, hc]

lemma hamN_hubD_zero : hamN (hubD t U) occD 0 = hubD t U := by
  simp [hamN]

/-- **K4 at zero site imbalance.** Lieb's universal functional of the half-filled Hubbard dimer at
the symmetric density `(1, 1)` equals the interacting ground-state energy
`(U - √(U² + 16t²))/2`. -/
theorem lieb_hubD_symmetric (ht : t ≠ 0) :
    lieb (hubD t U) occD (fun _ => 1) = (U - Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2 := by
  have hgs : IsGroundState (hamN (hubD t U) occD 0) (hubDGround t U) := by
    rw [hamN_hubD_zero]; exact isGroundState_hubDGround ht
  have h := (lieb_duality (hubD_isSymm t U) occD 0).2 _ hgs (hubDGround_norm ht)
  rw [dens_hubDGround ht, zero_dotProduct, add_zero, Egs, hamN_hubD_zero, gsEnergy_hubD ht] at h
  exact h.symm

end HubbardDimer

end DFT.Lattice.Bridge
