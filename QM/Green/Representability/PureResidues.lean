/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Representability.GramCriterion

/-!
# The pure-state pole and residue criterion

## Main results

* `isNRepGreenPure_iff_poleRows` gives the converse to the sector Lehmann expansion
  and its two residue sum rules. One row per adjacent-sector configuration enforces
  the dimension bounds, including for repeated poles.
-/

namespace QM.Green

open Complex Matrix QM.ManyBody

variable {M N : ℕ}

private theorem inner_restrict_of_support {q : ℕ} {a b : ℤ} {u v : Fock M}
    (hu : ∀ s, (s.card : ℤ) ≠ a → u s = 0) (hv : ∀ s, (s.card : ℤ) ≠ b → v s = 0) :
    inner ℂ (sectorRestrict q u) (sectorRestrict q v) =
      if (q : ℤ) = a ∧ (q : ℤ) = b then inner ℂ u v else 0 := by
  by_cases ha : (q : ℤ) = a
  · by_cases hb : (q : ℤ) = b
    · rw [ite_eq_left ⟨ha, hb⟩]
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Fintype.sum_subtype_add_sum_subtype
        (fun s : Finset (Fin M) => s.card = q)]
      have hc : ∑ s : {s : Finset (Fin M) // s.card ≠ q}, inner ℂ (u s.val) (v s.val) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hu _ (fun h => s.property (by omega)), inner_zero_left]
      rw [hc, add_zero]
      rfl
    · have hzero : sectorRestrict q v = 0 := by
        ext s; exact hv s.val (fun he => hb (by rw [← s.property]; exact he))
      simp [hb, hzero]
  · have hzero : sectorRestrict q u = 0 := by
      ext s; exact hu s.val (fun he => ha (by rw [← s.property]; exact he))
    simp [ha, hzero]

private def columnNumber (N : ℕ) : GreenColumn M → ℤ
  | .initial => N
  | .particle _ => N + 1
  | .hole _ => N - 1

private theorem physical_support {Ψ : Fock M} (hN : IsNState N Ψ)
    (c : GreenColumn M) (s : Finset (Fin M)) (hs : (s.card : ℤ) ≠ columnNumber N c) :
    c.vector Ψ s = 0 := by
  have supp := fun t (ht : Finset.card t ≠ N) => isNState_apply_eq_zero hN ht
  cases c with
  | initial => exact supp s (fun h => hs (by simp [columnNumber, h]))
  | particle i => exact creOp_apply_eq_zero supp i (fun h => hs (by simp [columnNumber, h]))
  | hole i =>
    change (s.card : ℤ) ≠ (N : ℤ) - 1 at hs
    exact annOp_apply_eq_zero supp i (by omega)

private theorem inner_lift_rows {P : Finset (Fin M) → Prop} [DecidablePred P]
    (x y : Subtype P → ℂ) :
    inner ℂ (sectorVec P x) (sectorVec P y) = ∑ a, star (x a) * y a := by
  rw [inner_sectorVec]
  exact Finset.sum_congr rfl fun a _ => by simp [sectorVec_apply, a.property]

private theorem excitation_inner {Ψ : Fock M} (hN : IsNState N Ψ) (i j : Fin M) :
    inner ℂ (creOp i Ψ) (creOp j Ψ) = (1 - (rdm1 Ψ)ᵀ) i j := by
  have car := congrArg (fun T : Fock M →L[ℂ] Fock M => inner ℂ Ψ (T Ψ))
    (annOp_mul_creOp_add i j)
  simp only [_root_.add_apply, mul_apply_eq_comp, inner_add_right] at car
  rw [← inner_annOp, Matrix.sub_apply, transpose_apply, Matrix.one_apply, rdm1,
    eq_sub_iff_add_eq, car]
  split_ifs
  · simp [inner_self_eq_norm_sq_to_K, hN.1]
  · simp

private theorem sum_supported {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℂ) (h : ∀ i, ¬ P i → f i = 0) : ∑ i, f i = ∑ i : Subtype P, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P]
  simp [Finset.sum_eq_zero fun (i : {i // ¬P i}) _ => h i.val i.property]

/-- At every filling the Lehmann pole count and the two residue sum rules
for a pure-state one-body density matrix are jointly sufficient. Zero rows may pad
either sector, and several rows may carry the same pole. -/
theorem isNRepGreenPure_iff_poleRows (N : ℕ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) :
    IsNRepGreenPure N G ↔ ∃ (Ψ : Fock M)
      (p : {s : Finset (Fin M) // s.card = N + 1} → Fin M → ℂ)
      (d : {s : Finset (Fin M) // s.card + 1 = N} → Fin M → ℂ)
      (ω : {s : Finset (Fin M) // s.card = N + 1} → ℝ)
      (ν : {s : Finset (Fin M) // s.card + 1 = N} → ℝ),
      IsNState N Ψ ∧ (∑ a, vecMulVec (star (p a)) (p a)) = 1 - (rdm1 Ψ)ᵀ ∧
        (∑ a, vecMulVec (d a) (star (d a))) = (rdm1 Ψ)ᵀ ∧ ∀ z, 0 < z.im →
        G z = (∑ a, (z - ω a)⁻¹ • vecMulVec (star (p a)) (p a)) +
          ∑ a, (z - ν a)⁻¹ • vecMulVec (d a) (star (d a)) := by
  constructor
  · rintro ⟨H, hH, hc, Ψ, E, hN, he, hG⟩
    exact ⟨Ψ, partVec hH N Ψ, holeVec hH N Ψ, _, _, hN, sum_particle_weight hN,
      sum_hole_weight hN, fun z hz => (hG z hz).trans (greenMat_eq_sector hc hN he hz)⟩
  · rintro ⟨Ψ, p, d, ω, ν, hN, hp, hd, hG⟩
    let P := fun s : Finset (Fin M) => s.card = N + 1
    let D := fun s : Finset (Fin M) => s.card + 1 = N
    let x : GreenColumn M → Fock M
      | .initial => Ψ
      | .particle i => sectorVec P (fun a => p a i)
      | .hole i => sectorVec D (fun a => d a i)
    let ε (s : Finset (Fin M)) : ℝ :=
      if h : P s then ω ⟨s, h⟩ else if h : D s then -ν ⟨s, h⟩ else 0
    have supp (c : GreenColumn M) (s : Finset (Fin M)) (hs : (s.card : ℤ) ≠ columnNumber N c) :
        x c s = 0 := by
      cases c with
      | initial => exact physical_support hN .initial s hs
      | particle i =>
        have hn : ¬ P s := fun h => hs (by simp [columnNumber, show s.card = N + 1 from h])
        simp [x, sectorVec_apply, hn]
      | hole i =>
        change (s.card : ℤ) ≠ (N : ℤ) - 1 at hs
        have hn : ¬ D s := by dsimp [D]; omega
        simp [x, sectorVec_apply, hn]
    have same (a b : GreenColumn M) (hab : columnNumber N a = columnNumber N b) :
        inner ℂ (a.vector Ψ) (b.vector Ψ) = inner ℂ (x a) (x b) := by
      cases a <;> cases b <;> simp only [columnNumber] at hab <;> try omega
      · rfl
      · rename_i i j
        rw [show (GreenColumn.particle i).vector Ψ = creOp i Ψ from rfl,
          show (GreenColumn.particle j).vector Ψ = creOp j Ψ from rfl, excitation_inner hN,
          ← hp, Matrix.sum_apply]
        exact (inner_lift_rows _ _).symm
      · rename_i i j
        change inner ℂ (annOp i Ψ) (annOp j Ψ) = _
        rw [← inner_creOp]
        change (rdm1 Ψ) i j = _
        have eq := congrArg (fun m : Matrix (Fin M) (Fin M) ℂ => m j i) hd
        rw [Matrix.sum_apply] at eq
        rw [← show (rdm1 Ψ)ᵀ j i = (rdm1 Ψ) i j from rfl, ← eq]
        change _ = inner ℂ (sectorVec D _) (sectorVec D _)
        rw [inner_lift_rows]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    apply (isNRepGreenPure_iff_sectorGram N G).mpr
    refine ⟨Ψ, 0, ε, fun c => x c.2, hN, ⟨fun q => ?_, fun _ s => ?_⟩, fun z hz => ?_⟩
    · ext a b
      simp only [gram_apply, inner_restrict_of_support (physical_support hN a.2)
        (physical_support hN b.2), inner_restrict_of_support (supp a.2) (supp b.2)]
      split_ifs with h
      · exact same _ _ (h.1.symm.trans h.2)
      · rfl
    · by_cases hs : s.card = N
      · have hp' : ¬ P s := by dsimp [P]; omega
        have hd' : ¬ D s := by dsimp [D]; omega
        simp [ε, hp', hd']
      · simp [x, isNState_apply_eq_zero hN hs]
    · rw [hG z hz]
      ext i j
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
      change _ = (∑ s, star (x (.particle i) s) * x (.particle j) s / _) +
        ∑ s, x (.hole i) s * star (x (.hole j) s) / _
      congr 1
      · rw [sum_supported P _ (fun s hs => by simp [x, sectorVec_apply, hs])]
        apply Finset.sum_congr rfl
        intro a _
        simp [ε, x, sectorVec_apply, a.property, P, div_eq_inv_mul, vecMulVec_apply]
      · rw [sum_supported D _ (fun s hs => by simp [x, sectorVec_apply, hs])]
        apply Finset.sum_congr rfl
        intro a _
        have hn : ¬ P a.val := by have := a.property; dsimp [P, D] at *; omega
        have hd' : D a.val := a.property
        simp [ε, x, sectorVec_apply, hd', hn, div_eq_inv_mul, vecMulVec_apply]

end QM.Green
