/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.ConfigurationWitnesses

/-!
# Coordinates on the three-fermion sector in seven orbitals

The thirty-five determinants are listed in decreasing order of the strict test weight
`(1064, 1032, 1016, 1008, 4, 2, 1)`. The first four are the determinants built from the
first four orbitals.

## Main results

* `rotated_coordinate` gives each transformed amplitude as a trilinear form on
  three rows of the orbital matrix.
* `evaluate_add_left` and its companions make this form trilinear and alternating.
-/

namespace QM.ManyBody.Klyachko.SevenOrbital

/-- Increasing triples in the strict chamber used in the seven-orbital tests. -/
def modes : Fin 35 → Fin 3 → Fin 7 :=
  ![![0,1,2], ![0,1,3], ![0,2,3], ![1,2,3], ![0,1,4], ![0,1,5], ![0,1,6], ![0,2,4],
    ![0,2,5], ![0,2,6], ![0,3,4], ![0,3,5], ![0,3,6], ![1,2,4], ![1,2,5], ![1,2,6],
    ![1,3,4], ![1,3,5], ![1,3,6], ![2,3,4], ![2,3,5], ![2,3,6], ![0,4,5], ![0,4,6],
    ![0,5,6], ![1,4,5], ![1,4,6], ![1,5,6], ![2,4,5], ![2,4,6], ![2,5,6], ![3,4,5],
    ![3,4,6], ![3,5,6], ![4,5,6]]

/-- The determinant indexed by an increasing triple. -/
def triples (k : Fin 35) : Finset (Fin 7) := {modes k 0, modes k 1, modes k 2}

/-- The thirty-five three-particle configurations. -/
def config (k : Fin 35) : Conf 7 3 :=
  ⟨triples k, (by decide : ∀ i, (triples i).card = 3) k⟩

/-- The determinant ordering for the seven-orbital calculation. -/
noncomputable def tripleOrder : Fin 35 ≃ Conf 7 3 :=
  Equiv.ofBijective config (by
    simp only [Function.Bijective, Function.Injective, Function.Surjective]
    decide)

private lemma sorted (k : Fin 35) : modes k = (config k).val.orderEmbOfFin (config k).property :=
  Finset.orderEmbOfFin_unique _ ((by decide : ∀ k j, modes k j ∈ triples k) k)
    ((by decide : ∀ k, StrictMono (modes k)) k)

/-- Exterior evaluation of a three-form on a list of three orbitals. -/
def evaluate {R : Type*} [CommRing R] (x : Fin 35 → R) (u v w : Fin 7 → R) : R :=
  ∑ j : Fin 35,
    let a := modes j 0
    let b := modes j 1
    let c := modes j 2
    (u a * v b * w c - u a * v c * w b - u b * v a * w c +
      u b * v c * w a + u c * v a * w b - u c * v b * w a) * x j

/-- Orbital rotation in the full thirty-five-coordinate basis, for arbitrary complex matrices. -/
lemma rotated_coordinate (b : Matrix (Fin 7) (Fin 7) ℂ) (z : Fock 7) (i : Fin 35) :
    (modeRotOp b z) (config i).val = evaluate (fun j => z (config j).val)
      (b (modes i 0)) (b (modes i 1)) (b (modes i 2)) := by
  classical
  change (∑ s, modeRot b (config i).val s * z s) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Finset (Fin 7) => s.card = 3)]
  have zero (s : {s : Finset (Fin 7) // s.card ≠ 3}) : modeRot b (config i).val s.val = 0 :=
    strV_apply_eq_zero _ (by rw [(config i).property]; exact Ne.symm s.property)
  simp only [zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← tripleOrder.sum_comp (fun s : Conf 7 3 => modeRot b (config i).val s.val * z s.val)]
  apply Finset.sum_congr rfl
  intro j _
  change modeRot b (config i).val (config j).val * z (config j).val = _
  rw [modeRot_minor _ _ _ (config i).property (config j).property, ← sorted, ← sorted,
    Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply]

section Form

variable {R : Type*} [CommRing R] (x : Fin 35 → R) (u u' v v' w w' : Fin 7 → R) (c : R)

lemma evaluate_add_left : evaluate x (u + u') v w = evaluate x u v w + evaluate x u' v w := by
  simp only [evaluate, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_add_mid : evaluate x u (v + v') w = evaluate x u v w + evaluate x u v' w := by
  simp only [evaluate, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_add_right : evaluate x u v (w + w') = evaluate x u v w + evaluate x u v w' := by
  simp only [evaluate, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_sub_left : evaluate x (u - u') v w = evaluate x u v w - evaluate x u' v w := by
  simp only [evaluate, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_sub_mid : evaluate x u (v - v') w = evaluate x u v w - evaluate x u v' w := by
  simp only [evaluate, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_sub_right : evaluate x u v (w - w') = evaluate x u v w - evaluate x u v w' := by
  simp only [evaluate, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_smul_left : evaluate x (c • u) v w = c * evaluate x u v w := by
  simp only [evaluate, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_smul_mid : evaluate x u (c • v) w = c * evaluate x u v w := by
  simp only [evaluate, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_smul_right : evaluate x u v (c • w) = c * evaluate x u v w := by
  simp only [evaluate, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_swap_left : evaluate x v u w = -evaluate x u v w := by
  simp only [evaluate, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_swap_right : evaluate x u w v = -evaluate x u v w := by
  simp only [evaluate, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma evaluate_self_left : evaluate x u u w = 0 := by
  simp only [evaluate]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma evaluate_self_right : evaluate x u v v = 0 := by
  simp only [evaluate]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma evaluate_self_outer : evaluate x u v u = 0 := by
  simp only [evaluate]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma evaluate_zero_right : evaluate x u v 0 = 0 := by
  simp [evaluate]

lemma evaluate_sum_right {ι : Type*} (s : Finset ι) (w : ι → Fin 7 → R) :
    evaluate x u v (∑ m ∈ s, w m) = ∑ m ∈ s, evaluate x u v (w m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evaluate_zero_right x u v
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evaluate_add_right, ih]

/-- Ring homomorphisms commute with exterior evaluation. -/
lemma map_evaluate {S : Type*} [CommRing S] (f : R →+* S) :
    f (evaluate x u v w) = evaluate (f ∘ x) (f ∘ u) (f ∘ v) (f ∘ w) := by
  simp only [evaluate, map_sum, map_mul, map_sub, map_add, Function.comp_apply]

lemma comp_single {S : Type*} [CommRing S] (f : R →+* S) (i : Fin 7) :
    f ∘ (Pi.single i 1 : Fin 7 → R) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma comp_add {S : Type*} [CommRing S] (f : R →+* S) : f ∘ (u + v) = f ∘ u + f ∘ v := by
  funext j; simp

lemma comp_sub {S : Type*} [CommRing S] (f : R →+* S) : f ∘ (u - v) = f ∘ u - f ∘ v := by
  funext j; simp

lemma comp_smul {S : Type*} [CommRing S] (f : R →+* S) : f ∘ (c • u) = f c • (f ∘ u) := by
  funext j; simp

lemma comp_sum {S : Type*} [CommRing S] (f : R →+* S) {ι : Type*} (s : Finset ι)
    (w : ι → Fin 7 → R) : f ∘ (∑ m ∈ s, w m) = ∑ m ∈ s, f ∘ w m := by
  funext j; simp [map_sum]

end Form

end QM.ManyBody.Klyachko.SevenOrbital
