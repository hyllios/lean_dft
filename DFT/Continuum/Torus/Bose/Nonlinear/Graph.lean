/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.BoxUniform

/-!
# Cutoff-independent graph bound for a local potential

## Main results

* `local_bound` controls the compressed perturbation by the free H² graph norm.
* `mode_bounds` gives a gap and H² control for every normalized eigenmode.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix

/-- Weight for two spatial derivatives. -/
def w (p : Mom D) := 1 + kSq p

lemma w_pos (p : Mom D) : 0 < w p := bracket_pos p

/-- Squared constant of the Fourier H² to uniform embedding. -/
def embed (D : ℕ) := ∑' p : Mom D, (w p ^ 2)⁻¹

lemma embed_sum (hD : D ≤ 3) : Summable fun p : Mom D ↦ (w p ^ 2)⁻¹ :=
  du_summable_bracket_inv_sq hD

lemma embed_pos (hD : D ≤ 3) : 0 < embed D :=
  (embed_sum hD).tsum_pos (fun p ↦ by have := w_pos p; positivity) 0
    (by have := w_pos (0 : Mom D); positivity)

variable {S : Finset (Mom D)} {V : Fn D}

/-- Squared H² norm on the cutoff. -/
def graph (S : Finset (Mom D)) (u : S → ℂ) :=
  ∑ p : S, (w p.val * ‖u p‖) ^ 2

/-- The uniform smallness condition involves no cutoff parameter. -/
def Small (c g : ℝ) (V : Fn D) :=
  MemL2 V ∧ normL2Sq V * embed D ≤ (min c g / 4) ^ 2

/-- Compression of multiplication by the local potential. -/
def localMatrix (S : Finset (Mom D)) (V : Fn D) : Matrix S S ℂ :=
  fun i j ↦ V (i.val - j.val)

lemma column_sum (hV : MemL2 V) (j : S) :
    ∑ i : S, ‖localMatrix S V i j‖ ^ 2 ≤ normL2Sq V := by
  let e : S → Mom D := fun i ↦ i.val - j.val
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (sub_left_inj.mp h)
  have h := (hV.comp_injective he).tsum_le_tsum_of_inj e he
    (fun i _ ↦ by positivity) (fun i ↦ le_rfl) hV
  rw [tsum_fintype] at h
  exact h

lemma cutoff_embed (hD : D ≤ 3) (S : Finset (Mom D)) :
    ∑ p : S, (w p.val ^ 2)⁻¹ ≤ embed D := by
  rw [Finset.sum_coe_sort S (fun p ↦ (w p ^ 2)⁻¹)]
  exact (embed_sum hD).sum_le_tsum _ (fun i _ ↦ by positivity)

lemma local_bound (hV : MemL2 V) (u : S → ℂ) :
    ∑ i : S, ‖(localMatrix S V *ᵥ u) i‖ ^ 2 ≤
      normL2Sq V * (∑ j : S, (w j.val ^ 2)⁻¹) * graph S u := by
  let A := localMatrix S V
  have hi (i : S) : ‖(A *ᵥ u) i‖ ^ 2 ≤
      (∑ j : S, ‖A i j‖ ^ 2 * (w j.val ^ 2)⁻¹) * graph S u := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    have ht (j : S) : ‖A i j * u j‖ = ‖A i j‖ / w j.val * (w j.val * ‖u j‖) := by
      rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (w_pos _).ne']
    simp_rw [ht]
    simpa only [mul_pow, inv_pow, div_eq_mul_inv, graph] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : S ↦ ‖A i j‖ / w j.val)
        (fun j ↦ w j.val * ‖u j‖)
  refine (Finset.sum_le_sum (fun i _ ↦ hi i)).trans ?_
  rw [← Finset.sum_mul, Finset.sum_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold graph; positivity)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (column_sum hV j) (by positivity)


/-- The perturbed scalar Hamiltonian in the plane-wave basis. -/
def operator (c g : ℝ) (S : Finset (Mom D)) (V : Fn D) :=
  diagonal (fun i : S ↦ (energy c g i.val : ℂ)) + localMatrix S V

lemma operator_hermitian (c g : ℝ) (S : Finset (Mom D)) (hr : IsReal V) :
    (operator c g S V).IsHermitian := by
  apply IsHermitian.add
  · exact isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  · ext i j
    change star (V (j.val - i.val)) = V (i.val - j.val)
    rw [← neg_sub j.val i.val, hr]
    rfl

lemma graph_one {u : S → ℂ} (hu : ∑ i, ‖u i‖ ^ 2 = 1) : 1 ≤ graph S u := by
  rw [← hu]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket _)) _

theorem mode_bounds (hD : D ≤ 3) (hc : 0 < c) (hg : 0 < g) (hs : Small c g V)
    {u : S → ℂ} (hu : ∑ i, ‖u i‖ ^ 2 = 1) {x : ℝ}
    (he : operator c g S V *ᵥ u = x • u) :
    g / 2 ≤ x ∧ graph S u ≤ (4 / min c g) ^ 2 * x ^ 2 := by
  let m := min c g
  have hm : 0 < m := lt_min hc hg
  have ha (i : S) : ‖(localMatrix S V *ᵥ u) i‖ = |x - energy c g i.val| * ‖u i‖ := by
    have e := congrFun he i
    simp only [operator, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply,
      Complex.real_smul] at e
    rw [eq_sub_of_add_eq' e, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hp := graph_one hu
  have hb : ∑ i : S, (|x - energy c g i.val| * ‖u i‖) ^ 2 ≤ (m / 4) ^ 2 * graph S u := by
    simp_rw [← ha]
    exact (local_bound hs.1 u).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (cutoff_embed hD S) (nx_normL2Sq_nonneg _)).trans hs.2)
      (by linarith))
  have hl (p : Mom D) : m / 2 * w p ≤ energy c g p - g / 2 := by
    have := kSq_nonneg p
    have hm' : m ≤ c := min_le_left _ _
    have hm'' : m ≤ g := min_le_right _ _
    unfold energy w
    nlinarith
  have gap : g / 2 ≤ x := by
    by_contra! h
    have h' : (m / 2) ^ 2 * graph S u ≤ (m / 4) ^ 2 * graph S u := by
      refine le_trans ?_ hb
      rw [graph, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_pow, ← mul_assoc]
      have := w_pos i.val
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (by linarith [hl i.val, neg_le_abs (x - energy c g i.val)]) (norm_nonneg _)) _
    have := (mul_le_mul_iff_left₀ (show 0 < graph S u by linarith)).mp h'
    nlinarith
  refine ⟨gap, ?_⟩
  have h : (m / 2) ^ 2 * graph S u ≤
      2 * (∑ i : S, (|x - energy c g i.val| * ‖u i‖) ^ 2) + 2 * x ^ 2 * (∑ i, ‖u i‖ ^ 2) := by
    rw [graph, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, mul_pow, sq_abs]
    have := w_pos i.val
    have hi := pow_le_pow_left₀ (show 0 ≤ m / 2 * w i.val by positivity)
      (show m / 2 * w i.val ≤ energy c g i.val by linarith [hl i.val]) 2
    have hj : (m / 2) ^ 2 * w i.val ^ 2 ≤ 2 * (x - energy c g i.val)^2 + 2 * x^2 := by
      rw [← mul_pow]
      nlinarith [sq_nonneg (2*x - energy c g i.val)]
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hj (sq_nonneg ‖u i‖)
  rw [hu] at h
  change graph S u ≤ (4 / m) ^ 2 * x ^ 2
  field_simp
  nlinarith

end DFT.Continuum.Torus.Bose.Box
