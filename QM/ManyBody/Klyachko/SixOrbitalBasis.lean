/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.ConfigurationWitnesses

/-!
# Coordinates on the three-fermion sector in six orbitals

## Main results

* `rotated_coordinate` gives each transformed amplitude as a trilinear form on
  three rows of the orbital matrix.
-/

namespace QM.ManyBody.Klyachko.SixOrbital

/-- Increasing triples in the strict chamber used in the six-orbital tests. -/
def modes : Fin 20 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![0,1,3], ![0,1,4], ![0,1,5], ![0,2,3], ![0,2,4], ![0,2,5], ![1,2,3],
    ![1,2,4], ![1,2,5], ![0,3,4], ![0,3,5], ![0,4,5], ![1,3,4], ![1,3,5], ![1,4,5],
    ![2,3,4], ![2,3,5], ![2,4,5], ![3,4,5]]

/-- The determinant indexed by an increasing triple. -/
def triples (k : Fin 20) : Finset (Fin 6) := {modes k 0, modes k 1, modes k 2}

/-- The twenty three-particle configurations. -/
def config (k : Fin 20) : Conf 6 3 :=
  ⟨triples k, (by decide : ∀ i, (triples i).card = 3) k⟩

/-- The determinant ordering for the six-orbital calculation. -/
noncomputable def tripleOrder : Fin 20 ≃ Conf 6 3 :=
  Equiv.ofBijective config (by
    simp only [Function.Bijective, Function.Injective, Function.Surjective]
    decide)

private lemma sorted (k : Fin 20) : modes k = (config k).val.orderEmbOfFin (config k).property :=
  Finset.orderEmbOfFin_unique _ ((by decide : ∀ k j, modes k j ∈ triples k) k)
    ((by decide : ∀ k, StrictMono (modes k)) k)

/-- Exterior evaluation of a three-form on a list of three orbitals. -/
def evaluate {R : Type*} [CommRing R] (x : Fin 20 → R) (u v w : Fin 6 → R) : R :=
  ∑ j : Fin 20,
    let a := modes j 0
    let b := modes j 1
    let c := modes j 2
    (u a * v b * w c - u a * v c * w b - u b * v a * w c +
      u b * v c * w a + u c * v a * w b - u c * v b * w a) * x j

/-- Orbital rotation in the full twenty-coordinate basis, for arbitrary complex matrices. -/
lemma rotated_coordinate (b : Matrix (Fin 6) (Fin 6) ℂ) (z : Fock 6) (i : Fin 20) :
    (modeRotOp b z) (config i).val = evaluate (fun j => z (config j).val)
      (b (modes i 0)) (b (modes i 1)) (b (modes i 2)) := by
  classical
  change (∑ s, modeRot b (config i).val s * z s) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Finset (Fin 6) => s.card = 3)]
  have zero (s : {s : Finset (Fin 6) // s.card ≠ 3}) : modeRot b (config i).val s.val = 0 :=
    strV_apply_eq_zero _ (by rw [(config i).property]; exact Ne.symm s.property)
  simp only [zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← tripleOrder.sum_comp (fun s : Conf 6 3 => modeRot b (config i).val s.val * z s.val)]
  apply Finset.sum_congr rfl
  intro j _
  change modeRot b (config i).val (config j).val * z (config j).val = _
  rw [modeRot_minor _ _ _ (config i).property (config j).property, ← sorted, ← sorted,
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]

/-- A row of the identity with row `r` replaced by a lower triangular row. -/
def lowerRow {R : Type*} [Zero R] [One R] (r : Fin 6) (v : Fin 6 → R) (i j : Fin 6) : R :=
  if i = r then (if j ≤ r then v j else 0) else (if i = j then 1 else 0)

/-- Exterior action of a lower triangular single-row replacement in triple coordinates. -/
def rowAction {R : Type*} [CommRing R] (r : Fin 6) (v : Fin 6 → R) (x : Fin 20 → R)
    (k : Fin 20) : R := evaluate x (lowerRow r v (modes k 0)) (lowerRow r v (modes k 1))
      (lowerRow r v (modes k 2))

lemma rotated_row_coordinate (r : Fin 6) (v : Fin 6 → ℂ) (hv : ∀ j, r < j → v j = 0)
    (z : Fock 6) (k : Fin 20) : (modeRotOp ((1 : Matrix _ _ ℂ).updateRow r v) z) (config k).val =
      rowAction r v (fun j => z (config j).val) k := by
  rw [rotated_coordinate]
  have h (i : Fin 6) : ((1 : Matrix _ _ ℂ).updateRow r v) i = lowerRow r v i := by
    funext j
    by_cases hi : i = r
    · subst i
      by_cases hj : j ≤ r
      · simp [lowerRow, hj]
      · simp [lowerRow, hj, hv j (lt_of_not_ge hj)]
    · simp [lowerRow, Matrix.one_apply, hi]
  simp only [rowAction, h]

end QM.ManyBody.Klyachko.SixOrbital
