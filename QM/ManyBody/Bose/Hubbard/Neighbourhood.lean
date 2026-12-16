/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Embedding

/-!
# The six neighbouring fields of a cubic Bose--Hubbard site

## Main results

* `Homogeneous.data` bounds fluctuations of the incident hopping field.
  Correlations between neighbours are unrestricted.
* `hamiltonian` isolates all terms involving one site.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Kronecker

variable {k : ℕ}

def incident (b : Fin 6 → Op ι) (h : ℝ) := h • (1 : Op ι) + ∑ j, b j

/-- W contains all terms supported off the chosen site. The chemical potential
is measured in the convention with zero diagonal hopping. -/
def hamiltonian (k : ℕ) (W : Op ι) (b : Fin 6 → Op ι) (U μ h : ℝ) :=
  coupled (embed ι (potential k U μ) + bath k W) (embed ι (ladder k))
    (bath k (incident b h))

structure Homogeneous (s : State (Level k × ι)) (b : Fin 6 → Op ι) (ρ z : ℝ) : Prop where
  density : s.pair (embed ι (ladder k)) (embed ι (ladder k)) = ρ
  amplitude : s.mean (embed ι (ladder k)) = z
  adjacent : ∀ j, s.pair (bath k (b j)) (bath k (b j)) = ρ
  common : ∀ j, s.mean (bath k (b j)) = z

omit [DecidableEq ι] in
private lemma size_sum (s : State ι) (X : Fin 6 → Op ι) (r : ℝ)
    (hx : ∀ j, s.size (X j) = r) (S : Finset (Fin 6)) :
    s.size (∑ j ∈ S, X j) ≤ S.card * r := by
  induction S using Finset.induction_on with
  | empty => simp [State.size, State.pair, State.mean_trace]
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    exact (s.size_add _ _).trans (by rw [hx]; linarith)

omit [Fintype ι] in
private lemma centered (b : Fin 6 → Op ι) (h z : ℝ) :
    bath k (incident b h) - (h + 6 * z) • 1 =
      ∑ j, (bath k (b j) - z • 1) := by
  have he : bath k (incident b h) = h • (1 : Op (Level k × ι)) + ∑ j, bath k (b j) := by
    unfold incident bath
    rw [kronecker_add, kronecker_smul, one_kronecker_one]
    congr 1
    ext x y
    simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [he, add_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

variable {s : State (Level k × ι)} {b : Fin 6 → Op ι} {ρ z h : ℝ}

lemma Homogeneous.data (hs : Homogeneous s b ρ z) (hl : ρ < 1) (hh : |h| ≤ 1) :
    Data s (embed ι (ladder k)) (bath k (incident b h)) ρ z (h + 6 * z) := by
  refine ⟨hs.density, hs.amplitude, hl, ?_, ?_⟩
  · have hh' := s.cs 1 (embed ι (ladder k))
    rw [State.size_one, one_mul, State.pair, conjTranspose_one, Matrix.one_mul,
      hs.amplitude, State.size, hs.density] at hh'
    have hz := hh'.trans (sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩)
    simp only [abs_le] at hh hz ⊢
    constructor <;> linarith
  · rw [centered]
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      size_sum s (fun j ↦ bath k (b j) - z • 1) (√(ρ - z ^ 2))
        (fun j ↦ by rw [s.fluctuation (hs.common j), hs.adjacent]) Finset.univ


theorem stationary_bound {W : Op ι} {U μ : ℝ} (hu : 0 < U) (hr : 0 < ρ) (hl : ρ < 1)
    (hh : |h| ≤ 1) (hs : Homogeneous s b ρ z)
    (he : Commute s.R (hamiltonian k W b U μ h)) :
    floorBound U ρ ≤ ρ - z ^ 2 := by
  have ht (X : Op (Level k × ι)) :
      s.mean (X * hamiltonian k W b U μ h - hamiltonian k W b U μ h * X) = 0 := by
    rw [State.mean_sub, State.mean_trace, State.mean_trace,
      ← Matrix.mul_assoc s.R _ X, he.eq,
      Matrix.mul_assoc, trace_mul_comm (hamiltonian k W b U μ h), Matrix.mul_assoc, sub_self]
  have hp := vacancy s
  rw [hs.density] at hp
  have hb : Transition (first k) := row_bound _ (by norm_num)
  refine local_bound (μ := μ) (B := embed ι (first k)) (C := embed ι (second k))
    (V := embed ι (potential k U μ) + bath k W) (hs.data hl hh) hr hu hp
    (lift_test W _ _ hb (row_bound _ (by norm_num)) (row_lower _ _) (first_raise k)
      ?_ (first_step k))
    (lift_test W _ _ (row_bound _ (by norm_num)) hb (row_lower _ _) (second_raise k)
      ?_ (second_step k)) (ht _) (ht _)
  · unfold first
    rw [row_diag]
    norm_num
  · unfold second
    rw [row_diag]
    norm_num
    ring_nf

end QM.ManyBody.Bose.Hubbard
