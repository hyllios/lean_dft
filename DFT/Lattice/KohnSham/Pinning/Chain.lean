/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Graph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Inversion on the symmetric three-site chain

Sites are numbered in path order, with the middle at index one.

## Main results

* `chain_inverse` determines all field differences for the prescribed occupations.
* `chain_interior` excludes either pinned endpoint.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite SimpleGraph

variable {p t : ℝ}

def orbital (p : ℝ) : Fin 3 → ℝ :=
  ![√(1-p)/√2,√p,√(1-p)/√2]

def bias (t p : ℝ) := √2*t*(1-2*p)/√(p*(1-p))

lemma orbital_sq (h : p ∈ Set.Icc (0 : ℝ) 1) :
    (fun i => orbital p i ^ 2) = ![(1-p)/2,p,(1-p)/2] := by
  ext i
  fin_cases i <;> norm_num [orbital,div_pow,Real.sq_sqrt h.1,
    Real.sq_sqrt (sub_nonneg.mpr h.2)]

lemma orbital_pos (h : p ∈ Set.Ioo (0 : ℝ) 1) : ∀ i, 0 < orbital p i := by
  have hp := h.1
  have hq := sub_pos.mpr h.2
  intro i
  fin_cases i <;> dsimp [orbital] <;> positivity

lemma site_field (t p : ℝ) :
    field (pathGraph 3) t (orbital p) =
      ![t * √p / (√(1-p)/√2),t * (√(1-p)/√2 + √(1-p)/√2) / √p,
        t * √p / (√(1-p)/√2)] := by
  ext i
  fin_cases i <;> norm_num [field,orbital,Fin.sum_univ_succ,adjMatrix_apply,pathGraph_adj]

lemma difference (t : ℝ) (h : p ∈ Set.Ioo (0 : ℝ) 1) :
    field (pathGraph 3) t (orbital p) 1 - field (pathGraph 3) t (orbital p) 0 = bias t p := by
  have hp := h.1
  have hq := sub_pos.mpr h.2
  rw [site_field,bias,Real.sqrt_mul hp.le]
  simp
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
  ring

theorem chain_inverse (ht : 0 < t) (h : p ∈ Set.Ioo (0 : ℝ) 1) :
    orbital p ⬝ᵥ orbital p = 1 ∧
    IsGroundState (ham (pathGraph 3) t (field (pathGraph 3) t (orbital p))) (orbital p) ∧
    ∀ v y, IsGroundState (ham (pathGraph 3) t v) y →
      (fun i => y i ^ 2) = ![(1-p)/2,p,(1-p)/2] → v 2 = v 0 ∧ v 1 - v 0 = bias t p := by
  obtain ⟨hg,hu⟩ := graph_inverse _ (connected_pathGraph_add_one 2) ht (orbital_pos h)
  have he := orbital_sq (Set.Ioo_subset_Icc_self h)
  refine ⟨?_,hg,fun v y hy hn => ?_⟩
  · rw [dotProduct]
    simp_rw [← sq]
    change (∑ i, (fun j => orbital p j ^ 2) i) = 1
    rw [he]
    simp [Fin.sum_univ_succ]
    ring
  obtain ⟨c,hc⟩ := hu v y hy (congrFun (hn.trans he.symm))
  have hr : field (pathGraph 3) t (orbital p) 2 = field (pathGraph 3) t (orbital p) 0 := by
    rw [site_field]
    rfl
  exact ⟨by linarith [hc 0,hc 2],by linarith [hc 0,hc 1,difference t h]⟩

theorem chain_interior (ht : 0 < t) {v y : Fin 3 → ℝ}
    (hy : IsGroundState (ham (pathGraph 3) t v) y) (hn : y ⬝ᵥ y = 1) :
    y 1 ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp := no_pin _ (connected_pathGraph_add_one 2) ht hy
  simp [dotProduct,Fin.sum_univ_succ] at hn
  exact ⟨hp 1,by nlinarith [hp 0,hp 2]⟩

end
end DFT.Lattice.KohnSham.Pinning
