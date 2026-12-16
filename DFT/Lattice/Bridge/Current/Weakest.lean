/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Cut

/-!
# Only the weakest real bond can change sign

Select a bond minimizing the measured absolute real part.
All other signs are forced by positivity on segments.
The selected bond is also fixed if the minimum is tied.

## Main results

* `fixed_sign` proves uniqueness with the sign at a minimizing bond.
* `two_branches` gives the sharp upper bound on the number of solutions.
* `tied` gives uniqueness for a shared minimum.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Ring

variable {n : ℕ} {K G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

def Fits (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (A J : Fin (n + 1) → ℝ) : Prop :=
  Valid K ∧ Sparse K ∧ ∀ i, |realBond K i| = A i ∧ 2 * (K (finRotate _ i) i).im = J i

variable {A J : Fin (n + 1) → ℝ} {p q : Fin (n + 1)}

lemma forced (hn : 2 ≤ n) (hk : Fits K A J) (hp : A p ≤ A q) (he : p ≠ q) :
    realBond K q = A q := by
  have hh := positive_pair hn hk.2.1 hk.1 he
  rw [← (hk.2.2 p).1, ← (hk.2.2 q).1] at hp
  have h : 0 < realBond K q := by
    by_contra! h
    rw [abs_of_nonpos h] at hp
    linarith [le_abs_self (realBond K p)]
  exact (abs_of_pos h).symm.trans (hk.2.2 q).1

lemma determined_by_edges (hk : Fits K A J)
    (hg : G.IsHermitian) (hz : G *ᵥ 1 = 0) (hs : Sparse G)
    (hj : ∀ i, 2 * (G (finRotate _ i) i).im = J i)
    (h : ∀ i, realBond K i = realBond G i) : K = G := by
  have forward (i) : K i (finRotate _ i) = G i (finRotate _ i) := by
    apply Complex.ext
    · exact neg_injective (h i)
    have hh := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      ((hk.2.2 i).2.trans (hj i).symm)
    rw [← hk.1.1.apply i (finRotate _ i), ← hg.apply i (finRotate _ i)]
    simp only [← starRingEnd_apply, Complex.conj_im, hh]
  apply determined hk.1.2.1 hz
  intro i j hne
  by_cases hf : j = finRotate _ i
  · rw [hf, forward]
  by_cases hb : i = finRotate _ j
  · rw [hb, ← hk.1.1.apply, ← hg.apply, forward]
  rw [hk.2.1 i j hne hf hb, hs i j hne hf hb]

theorem fixed_sign (hn : 2 ≤ n) (hk : Fits K A J) (hg : Fits G A J)
    (hp : ∀ i, A p ≤ A i) (h : realBond K p = realBond G p) : K = G := by
  apply determined_by_edges hk hg.1.1 hg.1.2.1 hg.2.1 (fun i => (hg.2.2 i).2)
  intro i
  by_cases he : p = i
  · exact he ▸ h
  exact (forced hn hk (hp i) he).trans (forced hn hg (hp i) he).symm

theorem tied (hn : 2 ≤ n) (hk : Fits K A J) (hg : Fits G A J)
    (hp : ∀ i, A p ≤ A i) (he : p ≠ q) (hh : A p = A q) : K = G :=
  fixed_sign hn hk hg hp
    ((forced hn hk hh.ge he.symm).trans (forced hn hg hh.ge he.symm).symm)

theorem two_branches {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hn : 2 ≤ n) (hk : Fits K A J) (hg : Fits G A J) (hf : Fits F A J) :
    K = G ∨ K = F ∨ G = F := by
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ A Finset.univ_nonempty
  have hm (i) := hp i (Finset.mem_univ _)
  have he {L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hl : Fits L A J) :
      realBond L p = realBond K p ∨ realBond L p = -realBond K p :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by
      rw [← sq_abs, (hl.2.2 p).1, ← (hk.2.2 p).1, sq_abs])
  rcases he hg with h|h
  · exact Or.inl (fixed_sign hn hk hg hm h.symm)
  rcases he hf with e|e
  · exact Or.inr (Or.inl (fixed_sign hn hk hf hm e.symm))
  exact Or.inr (Or.inr (fixed_sign hn hg hf hm (h.trans e.symm)))

end Ring

end

end DFT.Lattice.Bridge.Current
