/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.ThermalInverse

/-!
# The thermal range of generalized fermionic density matrices

## Main results

* `strict_bounds` gives the strict Pauli bounds for any faithful state.
* `represents_iff` characterizes all quadratic Gibbs data.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

lemma compatible {ρ : Op} (ht : ρ.trace = 1) : Compatible (generalizedRDM ρ) := by
  intro i j
  have he := doubledField_car i j
  rw [adj] at he
  simp only [generalizedRDM, adj, Sum.swap_swap, ← trace_add, ← Matrix.mul_add, he]
  split <;> simp [ht]

lemma infinite_temperature :
    generalizedRDM (1 : Op) =
      ((Fintype.card (Finset (Fin M)) : ℝ) / 2) • (1 : Mat) := by
  ext i j
  have he := congrArg Matrix.trace (doubledField_car i j)
  rw [trace_add, trace_mul_comm (doubledField j)] at he
  simp only [generalizedRDM, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul]
  split <;> rename_i h <;> simp only [h, ite_true, ite_false, trace_one, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, mul_one, mul_zero, trace_zero] at he ⊢
  · linear_combination he / 2
  · linear_combination he / 2

lemma strict_lower {ρ : Op} (hρ : ρ.PosDef) : (generalizedRDM ρ).PosDef := by
  obtain ⟨r, hr, hle⟩ := (CFC.exists_pos_algebraMap_le_iff ρ hρ.isHermitian.isSelfAdjoint).2
    fun _ hx => hρ.isStrictlyPositive.spectrum_pos hx
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at hle
  have he : generalizedRDM ρ =
      r • generalizedRDM (1 : Op) + generalizedRDM (ρ - r • (1 : Op)) := by
    ext i j
    simp [generalizedRDM, Matrix.sub_mul, trace_sub, trace_smul]
  rw [he, infinite_temperature]
  exact ((PosDef.one.smul (by positivity)).smul hr).add_posSemidef
    (generalizedRDM_posSemidef hle)

variable {G : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}

lemma complement (hc : Compatible G) : 1 - G = Gᵀ.submatrix Sum.swap Sum.swap := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_iff_eq_add', ← hc]
  rfl

theorem strict_bounds {ρ : Op} (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    (generalizedRDM ρ).PosDef ∧ (1 - generalizedRDM ρ).PosDef := by
  rw [complement (compatible ht)]
  exact ⟨strict_lower hρ, (strict_lower hρ).transpose.submatrix
    (fun _ _ h => by simpa using congrArg Sum.swap h)⟩

lemma occupations (hG : G.PosDef) (hc : Compatible G) (j : I) :
    0 < hG.isHermitian.eigenvalues j ∧ hG.isHermitian.eigenvalues j < 1 := by
  refine ⟨hG.eigenvalues_pos j, ?_⟩
  let V : Mat := hG.isHermitian.eigenvectorUnitary
  have hu : V ∈ unitaryGroup (I) ℂ := hG.isHermitian.eigenvectorUnitary.property
  by_contra! h
  have hz : ∀ i, overlap V i j = 0 := by
    intro i
    by_contra hn
    have he := partners hc (eigenbasis hG.isHermitian) i j hn
    linarith [hG.eigenvalues_pos i]
  have he := expand hu j
  simp only [hz, zero_smul, Finset.sum_const_zero] at he
  have hm := mixed hu j j
  simp [← he] at hm

/-- At fixed positive temperature, arbitrary normal and anomalous fields realize
exactly the strict particle–hole compatible densities. -/
theorem represents_iff {β : ℝ} (hb : 0 < β) :
    (∃ H : Op, H.IsHermitian ∧ QuadraticFermion H ∧ generalizedRDM (gibbs H β) = G) ↔
      Compatible G ∧ G.PosDef ∧ (1 - G).PosDef := by
  constructor
  · rintro ⟨H, hH, _, rfl⟩
    exact ⟨compatible (trace_gibbs hH β), strict_bounds (gibbs_posDef hH β) (trace_gibbs hH β)⟩
  · rintro ⟨hc, hG, _⟩
    let V : Mat := hG.isHermitian.eigenvectorUnitary
    have hu : V ∈ unitaryGroup (I) ℂ := hG.isHermitian.eigenvectorUnitary.property
    exact ⟨_, hermitian _ _ _, quadratic _ _ _,
      inverse hu hc (eigenbasis hG.isHermitian) (occupations hG hc) hb⟩

theorem thermal_from_faithful {ρ : Op} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    {β : ℝ} (hb : 0 < β) :
    ∃ H : Op, H.IsHermitian ∧ QuadraticFermion H ∧
      generalizedRDM (gibbs H β) = generalizedRDM ρ :=
  (represents_iff hb).2 ⟨compatible ht, strict_bounds hρ ht⟩

end
end QM.ManyBody.Nambu
