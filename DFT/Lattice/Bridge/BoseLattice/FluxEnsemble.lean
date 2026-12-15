/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Pairing

/-!
# Common ground states at fixed hopping and pairing

## Main results

* `shared_ground` transfers an ensemble to any reference fitting its data.
* `no_fit` rules out a unique ground-state fit if a component has another amplitude.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Matrix.Spectral

variable {σ : Type*} [Fintype σ] {T Δ : Matrix ι ι ℂ} {n u v : ι → ℝ} {φ η ζ : ι → ℂ}

/-- Amplitude and number averaged with equal weights over a finite family. -/
def Average (X : σ → State ι) (n : ι → ℝ) (φ : ι → ℂ) : Prop :=
  ∀ i, (∑ s, ⟪(X s).x, (X s).y i⟫_ℂ) = Fintype.card σ * φ i ∧
    (∑ s, ‖(X s).y i‖ ^ 2) = Fintype.card σ * n i

private def work (u : ι → ℝ) (η : ι → ℂ) (n : ι → ℝ) (φ : ι → ℂ) :=
  ∑ i, (u i * n i - 2 * (η i * conj (φ i)).re)

private lemma affine (T Δ : Matrix ι ι ℂ) (u : ι → ℝ) (η : ι → ℂ) (a : State ι) :
    energy (field T u) Δ η a = energy T Δ 0 a +
      work u η (fun i ↦ ‖a.y i‖ ^ 2) (fun i ↦ ⟪a.x, a.y i⟫_ℂ) := by
  have he (i : ι) : (∑ j, field T u i j * ⟪a.y i, a.y j⟫_ℂ) =
      (∑ j, T i j * ⟪a.y i, a.y j⟫_ℂ) + (u i : ℂ) * (‖a.y i‖ : ℂ) ^ 2 := by
    simp only [field, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [energy, drive, he, Finset.sum_add_distrib, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero, work, inner_conj_symm, Complex.add_re, Complex.conj_re,
    Complex.sub_re, Complex.re_sum, Finset.sum_sub_distrib, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← Finset.mul_sum]
  ring

private lemma work_sum {X : σ → State ι} (h : Average X n φ) (u : ι → ℝ) (η : ι → ℂ) :
    ∑ s, work u η (fun i ↦ ‖(X s).y i‖ ^ 2) (fun i ↦ ⟪(X s).x, (X s).y i⟫_ℂ) =
      Fintype.card σ * work u η n φ := by
  unfold work
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.mul_sum, ← map_sum, (h i).1, (h i).2, map_mul, map_natCast]
  rw [mul_left_comm (η i), Complex.mul_re]
  simp
  ring

private lemma compare_work {X : σ → State ι} {a : State ι}
    (hg : ∀ s, Ground (field T u) Δ η (X s))
    (ha : Ground (field T v) Δ ζ a)
    (hx : Average X n φ)
    (hw : work v ζ n φ - work u η n φ ≤
      work v ζ (fun i ↦ ‖a.y i‖ ^ 2) (fun i ↦ ⟪a.x, a.y i⟫_ℂ) -
        work u η (fun i ↦ ‖a.y i‖ ^ 2) (fun i ↦ ⟪a.x, a.y i⟫_ℂ)) (s : σ) :
    Ground (field T v) Δ ζ (X s) := by
  let F (b : State ι) := energy (field T u) Δ η b
  let G (b : State ι) := energy (field T v) Δ ζ b
  have hf (k : σ) : F (X k) ≤ F a := (hg k).2 a ha.1
  have hh (k : σ) : G a ≤ G (X k) := ha.2 _ (hg k).1
  have he : (∑ k, G (X k)) - ∑ _ : σ, G a ≤ (∑ k, F (X k)) - ∑ _ : σ, F a := by
    unfold F G
    simp only [affine, Finset.sum_add_distrib, work_sum hx, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) (Fintype.card σ))]
  have hc : ∑ _ : σ, G a = ∑ k, G (X k) :=
    le_antisymm (Finset.sum_le_sum fun k _ ↦ hh k)
      (sub_nonpos.mp (he.trans (sub_nonpos.mpr (Finset.sum_le_sum fun k _ ↦ hf k))))
  have hu := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun k _ ↦ hh k)).mp
    hc s (Finset.mem_univ _)
  exact ⟨(hg s).1, fun b hb ↦ hu.symm.trans_le (ha.2 b hb)⟩

/-- Variational inequalities force equality for every member of an equal-weight ensemble. -/
theorem shared_ground {X : σ → State ι} {a : State ι}
    (hg : ∀ s, Ground (field T u) Δ η (X s))
    (ha : Ground (field T v) Δ ζ a)
    (hx : Average X (fun i ↦ ‖a.y i‖ ^ 2) (fun i ↦ ⟪a.x, a.y i⟫_ℂ)) (s : σ) :
    Ground (field T v) Δ ζ (X s) :=
  compare_work hg ha hx le_rfl s

/-- At fixed amplitude the sum of potentials decreases with uniform depletion.
A comparison in the reverse direction forces common ground vectors. -/
theorem compare_uniform {X : σ → State ι} {a : State ι} {d e : ℝ}
    (hg : ∀ s, Ground (field T u) Δ η (X s))
    (ha : Ground (field T v) Δ ζ a)
    (hx : Average X (fun i ↦ ‖φ i‖ ^ 2 + d) φ)
    (hp : ∀ i, ⟪a.x, a.y i⟫_ℂ = φ i)
    (hn : ∀ i, ‖a.y i‖ ^ 2 = ‖φ i‖ ^ 2 + e)
    (hw : ((∑ i, v i) - ∑ i, u i) * (d - e) ≤ 0) (s : σ) :
    Ground (field T v) Δ ζ (X s) := by
  apply compare_work hg ha hx _ s
  rw [funext hn, funext hp]
  simp only [work, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith

/-- Different amplitudes in an ensemble preclude a simple fit to the averaged data. -/
theorem no_fit {X : σ → State ι} (hg : ∀ s, Ground (field T u) Δ η (X s))
    (hx : Average X n φ) (s : σ) (i : ι) (hne : ⟪(X s).x, (X s).y i⟫_ℂ ≠ φ i)
    (v : ι → ℝ) (ζ : ι → ℂ) : ¬ Fits (field T v) Δ ζ n φ := by
  rintro ⟨⟨a, ha⟩, _, hd⟩
  have hn : (fun j ↦ ‖a.y j‖ ^ 2) = n := funext fun j ↦ (hd _ ha j).2
  have hp : (fun j ↦ ⟪a.x, a.y j⟫_ℂ) = φ := funext fun j ↦ (hd _ ha j).1
  have hs := shared_ground hg ha (by rw [hn, hp]; exact hx) s
  exact hne (hd _ hs i).1

end
end DFT.Lattice.Bridge.BoseLattice.Paired
