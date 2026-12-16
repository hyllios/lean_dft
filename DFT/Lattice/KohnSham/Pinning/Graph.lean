/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Basic.SingleParticle

/-!
# Inverting a positive orbital on a finite graph

The inverse in the zero-energy gauge is a local ratio of amplitudes.
A sum of squares proves that the constructed eigenstate minimizes.

## Main results

* `edge_form` writes the energy as a weighted Dirichlet form.
* `graph_inverse` constructs the field and proves uniqueness modulo constants.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (G : SimpleGraph C) [DecidableRel G.Adj]
variable {t : ℝ} {x : C → ℝ}

def field (t : ℝ) (x : C → ℝ) (i : C) :=
  t * (∑ j, G.adjMatrix ℝ i j * x j) / x i

theorem edge_form (t : ℝ) (hx : ∀ i, 0 < x i) (y : C → ℝ) :
    qf (ham G t (field G t x)) y =
    ∑ i, ∑ j, t/2 * G.adjMatrix ℝ i j * x i * x j * (y i / x i - y j / x j)^2 := by
  let d (i j : C) := t * G.adjMatrix ℝ i j * x j / x i * y i ^ 2
  have he (i j : C) :
      t/2 * G.adjMatrix ℝ i j * x i * x j * (y i / x i - y j / x j)^2 =
      d i j / 2 + d j i / 2 - t * (G.adjMatrix ℝ i j * y i * y j) := by
    have hs : G.adjMatrix ℝ j i = G.adjMatrix ℝ i j :=
      congrArg (fun A => A i j) (G.isSymm_adjMatrix (α := ℝ)).eq
    unfold d
    rw [hs]
    have hi := (hx i).ne'
    have hj := (hx j).ne'
    field_simp
    ring
  have hd : (∑ i, ∑ j, d i j) = ∑ i, field G t x i * y i ^ 2 := by
    simp only [field,d,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,mul_assoc]
  rw [qf_ham]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_div,
    ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => d j i),hd]
  ring

theorem graph_ground [Nonempty C] (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    IsGroundState (ham G t (field G t x)) x := by
  have he : qf (ham G t (field G t x)) x = 0 := by
    rw [edge_form G t hx]
    simp [div_self (hx _).ne']
  refine ⟨fun h => ?_,fun y => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty C›
    exact (hx i).ne' (congrFun h i)
  rw [he,zero_mul,edge_form G t hx]
  refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have := adj_nonneg G i j
  have := hx i
  have := hx j
  positivity

theorem graph_inverse (hc : G.Connected) (ht : 0 < t) (hx : ∀ i, 0 < x i) :
    IsGroundState (ham G t (field G t x)) x ∧
      ∀ v y, IsGroundState (ham G t v) y → (∀ i, y i ^ 2 = x i ^ 2) →
        ∃ c : ℝ, ∀ i, v i - field G t x i = c := by
  have := hc.nonempty
  have hg := graph_ground G ht hx
  exact ⟨hg,fun _ _ h hn => hk_single_particle G hc ht h hg hn⟩

theorem no_pin (hc : G.Connected) (ht : 0 < t) {v : C → ℝ}
    (h : IsGroundState (ham G t v) x) (i : C) : 0 < x i ^ 2 := by
  have hh := pos_of_nonneg G hc ht (abs_isGroundState G ht h) (fun _ => abs_nonneg _) i
  exact sq_pos_of_ne_zero (abs_pos.mp hh)

end
end DFT.Lattice.KohnSham.Pinning
