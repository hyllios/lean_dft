/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Reduction

/-!
# Physical current versus the full weighted bond

A measured current and a known bond magnitude leave a sign
choice for the real part. Resolving this part removes the
ambiguity up to site phases at fixed energy zero.

## Main results

* `sign_choice` determines the real part up to sign.
* `gauge_of_bonds` proves uniqueness given the complex bond products.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

variable {V : Type*}

def current (H : Matrix V V ℂ) (u : V → ℂ) (i j : V) :=
  2 * (weighted H u i j).im

def Gauged (H G : Matrix V V ℂ) :=
  ∃ z : V → ℂ, (∀ i, ‖z i‖ = 1) ∧ ∀ i j, G i j = z i * H i j * conj (z j)

variable {u v : V → ℂ} {H G : Matrix V V ℂ}

theorem sign_choice (i j : V) (hn : ∀ i, ‖u i‖ ^ 2 = ‖v i‖ ^ 2)
    (ht : ‖H i j‖ = ‖G i j‖) (hc : current H u i j = current G v i j) :
    |(weighted H u i j).re| = |(weighted G v i j).re| := by
  have he : ‖weighted H u i j‖ ^ 2 = ‖weighted G v i j‖ ^ 2 := by
    simp only [weighted, norm_mul, Complex.norm_conj, mul_pow, hn, ht]
  have hi := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hc
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  have h := Complex.sq_norm_sub_sq_re (weighted H u i j)
  rw [he,hi] at h
  linarith [Complex.sq_norm_sub_sq_re (weighted G v i j)]

lemma partial_gauge (hu : ∀ i, u i ≠ 0) (hn : ∀ i, ‖u i‖ ^ 2 = ‖v i‖ ^ 2)
    (he : weighted H u = weighted G v) : Gauged H G := by
  let z := fun i => v i / u i
  have hz (i) : ‖z i‖ = 1 := by
    rw [show z i = v i / u i from rfl, norm_div,
      ← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn i),
      div_self (norm_ne_zero_iff.mpr (hu i))]
  have hv (i) : v i = z i * u i := (div_mul_cancel₀ _ (hu i)).symm
  have hx (i) : z i * conj (z i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  refine ⟨z, hz, fun i j => ?_⟩
  have h := congrFun (congrFun he i) j
  simp only [weighted, hv, map_mul] at h
  have hh : H i j = conj (z i) * G i j * z j := by
    apply mul_right_cancel₀ (hu j)
    apply mul_left_cancel₀ (show conj (u i) ≠ 0 by simpa using hu i)
    linear_combination h
  rw [hh]
  calc
    _ = z i * conj (z i) * G i j * (z j * conj (z j)) := by rw [hx, hx, one_mul, mul_one]
    _ = _ := by ring

variable [Fintype V]

lemma determined {K L : Matrix V V ℂ} (hk : K *ᵥ 1 = 0) (hl : L *ᵥ 1 = 0)
    (he : ∀ i j, i ≠ j → K i j = L i j) : K = L := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    have hs : ∑ j, K i j = ∑ j, L i j := by
      simpa [mulVec, dotProduct] using congrFun (hk.trans hl.symm) i
    have ht : ∑ j ∈ Finset.univ.erase i, K i j = ∑ j ∈ Finset.univ.erase i, L i j :=
      Finset.sum_congr rfl fun j hj => he i j (Finset.mem_erase.mp hj).1.symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ht,
      ← Finset.sum_erase_add Finset.univ (L i) (Finset.mem_univ i)] at hs
    exact add_left_cancel hs
  exact he i j h

theorem gauge_of_bonds (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hs : Simple H u) (ht : Simple G v) (hn : ∀ i, ‖u i‖ ^ 2 = ‖v i‖ ^ 2)
    (he : ∀ i j, i ≠ j → weighted H u i j = weighted G v i j) : Gauged H G :=
  partial_gauge hu hn (determined ((simple_iff hu).mp hs).2.1 ((simple_iff hv).mp ht).2.1 he)

end

end DFT.Lattice.Bridge.Current
