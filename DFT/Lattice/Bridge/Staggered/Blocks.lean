/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Support
import DFT.Lattice.Bridge.Onsite.RealBlocks
import QM.ManyBody.Pairing.Generator

/-!
# Commuting doubled hopping and staggered source

Hopping swaps sites, and the pair field changes the sign on
the second site as well as flipping spin. The resulting doubled
matrices commute and square to the identity.

## Main results

* `involutions` proves the sign relations.
* `line_generator` computes the full doubled generator for real source strength.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Nambu

def line (l : ℝ) : Op := hop - (l : ℂ) • drive
def swapSites := Onsite.normal 0 0 (-1)
def stagger := anomalous (-1) 1 0
def X : Doubled := fromBlocks swapSites 0 0 (-swapSites)
def Y : Doubled := fromBlocks 0 (-stagger) stagger 0

lemma involutions : X * X = 1 ∧ Y * Y = 1 ∧ Y * X = X * Y := by
  have hx : swapSites * swapSites = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [swapSites,Onsite.normal,Matrix.one_apply]
  have hy : stagger * stagger = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [stagger,anomalous,Matrix.one_apply]
  have hc : stagger * swapSites = -(swapSites * stagger) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stagger,swapSites,anomalous,Onsite.normal,Matrix.mul_apply,Fin.sum_univ_four]
  simp [X,Y,fromBlocks_multiply,hx,hy,hc,fromBlocks_one]

lemma reference_herm (v w : ℝ) (a b : ℂ) : (reference v w a b).IsHermitian := by
  have ha : countAᴴ = countA := (num_isHermitian _).add (num_isHermitian _)
  have hb : countBᴴ = countB := (num_isHermitian _).add (num_isHermitian _)
  simp only [reference,IsHermitian,conjTranspose_add,conjTranspose_smul,hop_hermitian.eq,
    ha,hb,conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  simp [add_comm]

lemma reference_line (l : ℝ) : reference 0 0 (-l) l = line l := by
  simp [reference,line,drive]
  module

lemma line_herm (l : ℝ) : (line l).IsHermitian := by
  rw [← reference_line]; apply reference_herm

lemma line_quad (l : ℝ) : QuadraticFermion (line l) := by
  have h : QuadraticFermion (cre (0 : Fin 4) * ann 2 + cre 1 * ann 3) :=
    .add (.normal _ _) (.normal _ _)
  have a : QuadraticFermion pairA := .anomalous _ _
  have b : QuadraticFermion pairB := .anomalous _ _
  rw [line,drive,sub_eq_add_neg,sub_eq_add_neg]
  exact .add (.neg (.add h h.adjoint))
    (.neg (.smul _ (.add (.add a a.adjoint) (.neg (.add b b.adjoint)))))

set_option maxHeartbeats 1400000 in -- heartbeats: evaluate the four blocks of eight bilinears.
theorem line_generator (l : ℝ) : generator (line l) = X + (l : ℂ) • Y := by
  have ha (k : Fin 4) : ann k = doubledField (.inl k) := rfl
  have hc (k : Fin 4) : cre k = doubledField (.inr k) := rfl
  ext i j
  cases i with | inl i | inr i =>
    cases j with | inl j | inr j =>
      simp only [line, hop, drive, pairA, pairB, ha, hc, conjTranspose_add, conjTranspose_mul,
        adj, map_add, map_sub, map_neg, map_smul, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, generator_pair, Sum.swap_inl,
        Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, sub_self,
        add_zero, zero_add, X,Y, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      fin_cases i <;> fin_cases j <;> norm_num [swapSites,stagger,Onsite.normal,anomalous]

end

end DFT.Lattice.Bridge.Staggered
