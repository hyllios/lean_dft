/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.TwoMode.Basic

/-!
# The two branches of the self-energy functional of the Hubbard atom

Kozik, Ferrero and Georges found that the self-energy, as a functional `Σ[G]` of the interacting
Green's function, is multivalued, and that the skeleton series converges to the wrong branch at
strong coupling. For the Hubbard atom with a degenerate level `h = ε` and any ensemble with
`n = γᵀ = ½` (for instance the zero-temperature limit of the Gibbs state), write `w = z - ε - U/2`
and `a = U/2`. Then `G(z) = w / (w² - a²)` and `Σ(z) = a + a²/w` (times the identity), and:

* the correlation part `Σ_c = Σ - a` satisfies the quadratic (skeleton) relation
  `Σ_c² + Σ_c G⁻¹ = a²`, whose two roots are the physical `a²/w` and the spurious `-w`;
* the spurious self-energy `Σ' = a - w` is Herglotz, so the Herglotz property does not exclude it;
* it violates the high-frequency limit (it is unbounded), and the "non-interacting" Green's function
  `G₀' = (G⁻¹ + Σ')⁻¹ = 1/a + 1/(z - ε - U)` is not the free Green's function of any Hermitian `h'`;
* at half filling, on the imaginary axis `z = iη`, the principal-branch closed form
  `(-1 + √(1 + U² G²)) / (2G)` is the physical self-energy for `η ≥ |U|/2` and the spurious one for
  `η < |U|/2`.

## Main results

* `greenEns_half`, `selfEnergy_half`: `G` and `Σ` for an ensemble with `n = ½`.
* `skeleton_relation` (**R1.1**), `skeleton_roots`, `skeleton_roots_eq_iff` (**R1.2**: two roots,
  equal only at the branch point `w² = -a²`).
* `neg_imPart_spurious`, `posDef_neg_imPart_spurious` (**R1.3**).
* `not_tendsto_spurious`, `spurious_G0_eq`, `spurious_G0_not_free` (**R1.4**).
* `closedForm_of_le`, `closedForm_of_lt` (**R1.5**).
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology
open scoped ComplexOrder

variable (ε U : ℝ)

lemma im_w (z : ℂ) : (z - ε - (U : ℂ) / 2).im = z.im := by simp

lemma w_ne_zero {z : ℂ} (hz : 0 < z.im) : z - ε - (U : ℂ) / 2 ≠ 0 := by
  intro h0; have := congrArg Complex.im h0; rw [im_w] at this; simp at this; linarith

lemma sq_w_ne {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - ε - (U : ℂ) / 2 - x ≠ 0 := by
  intro h0; have := congrArg Complex.im h0; simp at this; linarith

lemma inv_smul_one {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

lemma smul_one_mul_smul_one (c d : ℂ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (d • 1) = (c * d) • 1 := by
  rw [smul_mul_smul_comm, mul_one]

lemma smul_one_inj {c d : ℂ} (h : c • (1 : Matrix (Fin 2) (Fin 2) ℂ) = d • 1) : c = d := by
  have := congrFun (congrFun h 0) 0
  simpa using this

section Half

variable {ι : Type*} [Fintype ι] {wt : ι → ℝ} {Ψ : ι → Fock 2}

/-- The Green's function of an ensemble with `n = ½`: `G(z) = w / (w² - a²)`. -/
theorem greenEns_half (hens : IsNEnsemble 1 wt Ψ) (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1)
    {z : ℂ} (hz : 0 < z.im) :
    greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ z =
      ((z - ε - (U : ℂ) / 2) / ((z - ε - (U : ℂ) / 2) ^ 2 - ((U : ℂ) / 2) ^ 2)) • 1 := by
  rw [greenEns_hubH_eps ε U hens hz, hn]
  set W := z - ε - (U : ℂ) / 2
  set A := (U : ℂ) / 2
  have e1 : z - (ε : ℂ) = W + A := by simp only [W, A]; ring
  have e2 : z - ((ε + U : ℝ) : ℂ) = W - A := by simp only [W, A]; push_cast; ring
  have h1 : W + A ≠ 0 := by
    rw [← e1]; intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h2 : W - A ≠ 0 := by
    rw [← e2]; intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h3 : W ^ 2 - A ^ 2 = (W + A) * (W - A) := by ring
  rw [e1, e2, smul_smul, smul_sub, smul_smul, ← sub_smul, ← add_smul, h3]
  congr 1
  field_simp
  ring

lemma g_half_ne_zero {z : ℂ} (hz : 0 < z.im) :
    (z - ε - (U : ℂ) / 2) / ((z - ε - (U : ℂ) / 2) ^ 2 - ((U : ℂ) / 2) ^ 2) ≠ 0 := by
  have h3 : (z - ε - (U : ℂ) / 2) ^ 2 - ((U : ℂ) / 2) ^ 2 =
      (z - ε - (U : ℂ) / 2 - ((U / 2 : ℝ) : ℂ)) * (z - ε - (U : ℂ) / 2 - ((-(U / 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h3]
  exact div_ne_zero (w_ne_zero ε U hz) (mul_ne_zero (sq_w_ne ε U hz _) (sq_w_ne ε U hz _))

/-- `G(z)⁻¹ = (w² - a²)/w` for an ensemble with `n = ½`. -/
lemma inv_greenEns_half (hens : IsNEnsemble 1 wt Ψ) (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1)
    {z : ℂ} (hz : 0 < z.im) :
    (greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ z)⁻¹ =
      (((z - ε - (U : ℂ) / 2) ^ 2 - ((U : ℂ) / 2) ^ 2) / (z - ε - (U : ℂ) / 2)) • 1 := by
  rw [greenEns_half ε U hens hn hz, inv_smul_one (g_half_ne_zero ε U hz), inv_div]

/-- The self-energy of an ensemble with `n = ½`: `Σ(z) = a + a²/w`. -/
theorem selfEnergy_half (hens : IsNEnsemble 1 wt Ψ) (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1)
    {z : ℂ} (hz : 0 < z.im) :
    selfEnergy ((ε : ℂ) • 1) (greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ) z =
      ((U : ℂ) / 2 + ((U : ℂ) / 2) ^ 2 / (z - ε - (U : ℂ) / 2)) • 1 := by
  rw [selfEnergy, inv_greenEns_half ε U hens hn hz, ← sub_smul, ← sub_smul]
  congr 1
  have hW := w_ne_zero ε U hz
  set W := z - ε - (U : ℂ) / 2
  set A := (U : ℂ) / 2
  rw [show z - (ε : ℂ) = W + A by simp only [W, A]; ring]
  field_simp
  ring

/-- **R1.1 (the skeleton relation)**: the correlation self-energy `Σ_c = Σ - a` satisfies
`Σ_c² + Σ_c G⁻¹ = a²`. -/
theorem skeleton_relation (hens : IsNEnsemble 1 wt Ψ) (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1)
    {z : ℂ} (hz : 0 < z.im) :
    let Sc := selfEnergy ((ε : ℂ) • 1) (greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ) z -
      ((U : ℂ) / 2) • 1
    Sc * Sc + Sc * (greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ z)⁻¹ = ((U : ℂ) / 2) ^ 2 • 1 := by
  intro Sc
  simp only [Sc]
  rw [selfEnergy_half ε U hens hn hz, inv_greenEns_half ε U hens hn hz, ← sub_smul,
    smul_one_mul_smul_one, smul_one_mul_smul_one, ← add_smul]
  congr 1
  have hW := w_ne_zero ε U hz
  set W := z - ε - (U : ℂ) / 2
  set A := (U : ℂ) / 2
  field_simp
  ring

/-- **R1.2 (two branches)**: among multiples of the identity, the solutions of the skeleton
relation `S² + S G⁻¹ = a²` are exactly the physical `a²/w` and the spurious `-w`. -/
theorem skeleton_roots (hens : IsNEnsemble 1 wt Ψ) (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1)
    {z : ℂ} (hz : 0 < z.im) (s : ℂ) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (s • 1) +
        (s • 1) * (greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ z)⁻¹ = ((U : ℂ) / 2) ^ 2 • 1 ↔
      s = ((U : ℂ) / 2) ^ 2 / (z - ε - (U : ℂ) / 2) ∨ s = -(z - ε - (U : ℂ) / 2) := by
  rw [inv_greenEns_half ε U hens hn hz, smul_one_mul_smul_one, smul_one_mul_smul_one, ← add_smul]
  have hW := w_ne_zero ε U hz
  set W := z - ε - (U : ℂ) / 2
  set A := (U : ℂ) / 2
  have key : s * s + s * ((W ^ 2 - A ^ 2) / W) - A ^ 2 = (s - A ^ 2 / W) * (s + W) := by
    field_simp; ring
  constructor
  · intro h
    have h' := smul_one_inj h
    have : (s - A ^ 2 / W) * (s + W) = 0 := by rw [← key, h', sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact Or.inl (sub_eq_zero.mp h0)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h0)
  · intro h
    congr 1
    rw [← sub_eq_zero, key]
    rcases h with h0 | h0 <;> simp [h0]

/-- The two branches coincide exactly at the branch point `w² = -a²`. -/
lemma skeleton_roots_eq_iff {z : ℂ} (hz : 0 < z.im) :
    ((U : ℂ) / 2) ^ 2 / (z - ε - (U : ℂ) / 2) = -(z - ε - (U : ℂ) / 2) ↔
      (z - ε - (U : ℂ) / 2) ^ 2 = -((U : ℂ) / 2) ^ 2 := by
  have hW := w_ne_zero ε U hz
  rw [div_eq_iff hW]
  constructor <;> intro h <;> linear_combination h

/-- **R1.3 (the spurious branch is Herglotz)**: `Σ' = a - w` has `-Im Σ'(z) = Im z`. -/
theorem neg_imPart_spurious (z : ℂ) :
    -imPart (((U : ℂ) / 2 - (z - ε - (U : ℂ) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (z.im : ℂ) • 1 := by
  rw [imPart_smul_of_isHermitian isHermitian_one, ← neg_smul]
  congr 1
  simp

theorem posDef_neg_imPart_spurious {z : ℂ} (hz : 0 < z.im) :
    (-imPart (((U : ℂ) / 2 - (z - ε - (U : ℂ) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosDef := by
  rw [neg_imPart_spurious]
  exact PosDef.one.smul (by exact_mod_cast hz)

/-- **R1.4(a) (the spurious branch has no high-frequency limit)**. -/
theorem not_tendsto_spurious :
    ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ, Tendsto (fun η : ℝ => ((U : ℂ) / 2 -
      ((I * η : ℂ) - ε - (U : ℂ) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hc : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).im :=
    Complex.continuous_im.comp (continuous_id.matrix_elem 0 0)
  have h1 := (hc.tendsto L).comp hL
  have h2 : Tendsto (fun η : ℝ => -η) atTop atBot := tendsto_neg_atTop_atBot
  refine not_tendsto_nhds_of_tendsto_atBot (h2.congr fun η => ?_) _ h1
  simp

/-- The "non-interacting" Green's function of the spurious branch,
`G₀' = (G⁻¹ + Σ')⁻¹ = 1/a + 1/(z - ε - U)`. -/
theorem spurious_G0_eq (hU : U ≠ 0) (hens : IsNEnsemble 1 wt Ψ)
    (hn : (rdm1Ens wt Ψ)ᵀ = (2 : ℂ)⁻¹ • 1) {z : ℂ} (hz : 0 < z.im) :
    ((greenEns (hubH ((ε : ℂ) • 1) U) wt Ψ z)⁻¹ +
        ((U : ℂ) / 2 - (z - ε - (U : ℂ) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      (((U : ℂ) / 2)⁻¹ + (z - ε - U)⁻¹) • 1 := by
  have hW := w_ne_zero ε U hz
  have hA : (U : ℂ) / 2 ≠ 0 := by exact_mod_cast div_ne_zero hU two_ne_zero
  have hWA : z - ε - (U : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  rw [inv_greenEns_half ε U hens hn hz, ← add_smul]
  set W := z - ε - (U : ℂ) / 2
  set A := (U : ℂ) / 2
  have e : z - ε - (U : ℂ) = W - A := by simp only [W, A]; ring
  have hWA' : W - A ≠ 0 := by rw [← e]; exact hWA
  have hsum : A⁻¹ + (W - A)⁻¹ = W / (A * (W - A)) := by field_simp; ring
  have hin : (W ^ 2 - A ^ 2) / W + (A - W) = (A * (W - A)) / W := by field_simp; ring
  rw [e, hsum, hin, inv_smul_one (div_ne_zero (mul_ne_zero hA hWA') hW), inv_div]

/-- **R1.4(b) (the spurious `G₀` is not a free Green's function)**: there is no Hermitian `h'` with
`(z - h')⁻¹ = 1/a + 1/(z - ε - U)` on the upper half plane. -/
theorem spurious_G0_not_free (hU : U ≠ 0) :
    ¬ ∃ h' : Matrix (Fin 2) (Fin 2) ℂ, h'.IsHermitian ∧ ∀ z : ℂ, 0 < z.im →
      greenFree h' z = (((U : ℂ) / 2)⁻¹ + (z - ε - U)⁻¹) • 1 := by
  rintro ⟨h', hh', hG⟩
  set c : ℂ := ε + U
  set A : ℂ := (U : ℂ) / 2
  have hA : A ≠ 0 := by simp only [A]; exact_mod_cast div_ne_zero hU two_ne_zero
  -- at `z = c + i t`, `(z - h')⁻¹ = (1/A + 1/(i t)) • 1`, so `z - h' = (A i t / (i t + A)) • 1`
  have key : ∀ t : ℝ, 0 < t → (c + I * t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - h' =
      (A * (I * t) / (I * t + A)) • 1 := by
    intro t ht
    have hz : 0 < (c + I * t).im := by simp [c, ht]
    have hit : (I * t : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast ht.ne')
    have hitA : I * t + A ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [A] at this; linarith
    rw [← inv_greenFree hh' hz, hG _ hz]
    have : c + I * t - ε - U = I * t := by simp only [c]; ring
    rw [this, inv_smul_one]
    · congr 1; field_simp
    · rw [show A⁻¹ + (I * t)⁻¹ = (I * t + A) / (A * (I * t)) by field_simp]
      exact div_ne_zero hitA (mul_ne_zero hA hit)
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  have hdiff := smul_one_inj (show ((c + I * (1 : ℝ)) - (c + I * (2 : ℝ))) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (A * (I * (1 : ℝ)) / (I * (1 : ℝ) + A) - A * (I * (2 : ℝ)) / (I * (2 : ℝ) + A)) • 1 by
    rw [sub_smul, sub_smul, ← h1, ← h2]; abel)
  have hA1 : I * (1 : ℝ) + A ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [A] at this
  have hA2 : I * (2 : ℝ) + A ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [A] at this
  field_simp at hdiff
  have him := congrArg Complex.im hdiff
  simp [A] at him
  have : (2 : ℝ) = 0 := by linear_combination him
  norm_num at this

end Half

/-! ### R1.5: the principal-branch closed form on the imaginary axis -/

/-- The closed form of the skeleton self-energy on the principal branch,
`Σ_c^+[g] = (-1 + √(1 + U² g²)) / (2g)` (principal square root). -/
noncomputable def skeletonClosedForm (U g : ℂ) : ℂ :=
  (-1 + (1 + U ^ 2 * g ^ 2) ^ (1 / 2 : ℂ)) / (2 * g)

lemma closedForm_axis (η : ℝ) (hη : 0 < η) :
    skeletonClosedForm U ((I * η) / ((I * η) ^ 2 - ((U : ℂ) / 2) ^ 2)) =
      (-1 + ((|(η ^ 2 - (U / 2) ^ 2) / (η ^ 2 + (U / 2) ^ 2)| : ℝ) : ℂ)) /
        (2 * (-(I * η) / ((η ^ 2 + (U / 2) ^ 2 : ℝ) : ℂ))) := by
  set a : ℝ := U / 2
  have hs : 0 < η ^ 2 + a ^ 2 := by positivity
  have hs' : ((η ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hU : (U : ℂ) / 2 = (a : ℂ) := by simp [a]
  have hg : (I * η) / ((I * η) ^ 2 - ((U : ℂ) / 2) ^ 2) =
      -(I * η) / ((η ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    rw [hU, mul_pow, Complex.I_sq]
    have : -1 * (η : ℂ) ^ 2 - (a : ℂ) ^ 2 = -((η ^ 2 + a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_neg, neg_div]
  set q : ℝ := (η ^ 2 - a ^ 2) / (η ^ 2 + a ^ 2)
  have hq : (1 : ℂ) + (U : ℂ) ^ 2 * (-(I * η) / ((η ^ 2 + a ^ 2 : ℝ) : ℂ)) ^ 2 =
      ((q ^ 2 : ℝ) : ℂ) := by
    have hU2 : (U : ℂ) = 2 * a := by simp [a]; ring
    simp only [q]
    rw [hU2]
    have hs2 : (η : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    rw [div_pow, neg_sq, mul_pow (I : ℂ), Complex.I_sq]
    field_simp
    ring
  rw [skeletonClosedForm, hg, hq,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (sq_nonneg q),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- **R1.5 (physical branch)**: at half filling, for `η ≥ |U|/2` the principal-branch closed form
evaluated at `G(iη)` is the physical correlation self-energy `a²/(iη)`. -/
theorem closedForm_of_le (η : ℝ) (hη : 0 < η) (hle : |U| / 2 ≤ η) :
    skeletonClosedForm U ((I * η) / ((I * η) ^ 2 - ((U : ℂ) / 2) ^ 2)) =
      ((U : ℂ) / 2) ^ 2 / (I * η) := by
  rw [closedForm_axis U η hη]
  set a : ℝ := U / 2
  have ha : a ^ 2 ≤ η ^ 2 := by
    have : |a| ≤ η := by simp only [a, abs_div, abs_two]; exact hle
    nlinarith [abs_nonneg a, sq_abs a]
  have hs : 0 < η ^ 2 + a ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hs' : ((η ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hU : (U : ℂ) / 2 = (a : ℂ) := by simp [a]
  rw [hU]
  push_cast at hs' ⊢
  field_simp
  ring_nf

/-- **R1.5 (spurious branch)**: at half filling, for `0 < η < |U|/2` the principal-branch closed
form evaluated at `G(iη)` is the spurious root `-iη`: the closed form, and the skeleton series it
resums, follow the wrong branch (Kozik–Ferrero–Georges). -/
theorem closedForm_of_lt (η : ℝ) (hη : 0 < η) (hlt : η < |U| / 2) :
    skeletonClosedForm U ((I * η) / ((I * η) ^ 2 - ((U : ℂ) / 2) ^ 2)) = -(I * η) := by
  rw [closedForm_axis U η hη]
  set a : ℝ := U / 2
  have ha : η ^ 2 < a ^ 2 := by
    have : η < |a| := by simp only [a, abs_div, abs_two]; exact hlt
    nlinarith [abs_nonneg a, sq_abs a]
  have hs : 0 < η ^ 2 + a ^ 2 := by positivity
  rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hs)]
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hs' : ((η ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast at hs' ⊢
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end QM.Green
