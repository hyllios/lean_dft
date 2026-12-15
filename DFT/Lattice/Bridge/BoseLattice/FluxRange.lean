/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Flux
import DFT.Lattice.Bridge.BoseLattice.FluxBranch

/-!
# Sharp uniform depletion threshold at fixed magnetic hopping

## Main results

* `degeneracy` rules out a simple ground vector even at the threshold.
* `uniform_range` characterizes all uniform depletions admitting a unique fit.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Flux

open Matrix Matrix.Spectral Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {u : Fin 4 → ℝ} {η φ : Fin 4 → ℂ} {a : State (Fin 4)} {d : ℝ}

private lemma branch_competitor (ha : Ground (field hop u) (-1) η a)
    (hp : ∀ i, ⟪a.x, a.y i⟫_ℂ = φ i)
    (hn : ∀ i, ‖a.y i‖ ^ 2 = ‖φ i‖ ^ 2 + d)
    {t : ℝ} (ht : 0 < t) (hl : t < 1 / 2)
    (hw : ((∑ i, u i) - 4 * shift t) * (depletion t - d) ≤ 0) :
    ∃ b, Ground (field hop u) (-1) η b ∧ ‖b.y 0‖ ^ 2 = ‖φ 0‖ ^ 2 + depletion t := by
  obtain ⟨ζ, ⟨b, hb⟩, _, he⟩ := branch ht hl φ
  have hx : Average (fun _ : Unit ↦ b) (fun i ↦ ‖φ i‖ ^ 2 + depletion t) φ := by
    intro i
    simp [(he b hb i).1, (he b hb i).2]
  exact ⟨b, compare_uniform (fun _ ↦ hb) ha hx hp hn (by simpa using hw) (), (he b hb 0).2⟩

private lemma same_ray (b : State (Fin 4)) (h : ∃ c : ℂ, ‖c‖ = 1 ∧ b.x = c • a.x) :
    ⟪b.x, b.y 0⟫_ℂ = ⟪a.x, a.y 0⟫_ℂ ∧ ‖b.y 0‖ = ‖a.y 0‖ := by
  obtain ⟨c, hc, he⟩ := h
  have hy : b.y 0 = c • a.y 0 := by
    apply lp.ext
    funext m
    simp only [b.down, he, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, a.down]
    ring
  rw [he, hy, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj c),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, norm_smul, hc]
  simp

/-- Above and at the threshold, any ground vector with the prescribed
data has another ground vector outside its phase orbit. -/
theorem degeneracy (hd : 1 / 3 ≤ d) (ha : Ground (field hop u) (-1) η a)
    (hp : ∀ i, ⟪a.x, a.y i⟫_ℂ = φ i)
    (hn : ∀ i, ‖a.y i‖ ^ 2 = ‖φ i‖ ^ 2 + d) :
    ∃ b, Ground (field hop u) (-1) η b ∧ ¬∃ c : ℂ, ‖c‖ = 1 ∧ b.x = c • a.x := by
  rcases le_or_gt (∑ i, u i) 5 with hs | hs
  · obtain ⟨X, hg, hx, ne⟩ := ensemble φ (show 1 / 3 < d + 1 by linarith)
    have hw : ((∑ i, u i) - ∑ i, potential i) * (d + 1 - d) ≤ 0 := by
      norm_num [potential]
      linarith
    refine ⟨_, compare_uniform hg ha hx hp hn hw (0, true), fun h ↦ ne ?_⟩
    exact (same_ray _ h).1.trans (hp 0)
  · obtain ⟨t, ht, hl, _, he⟩ := shifts (show 4 < (∑ i, u i) - 1 by linarith)
    have hh := (bounds ht hl).2.trans_le hd
    obtain ⟨b, hb, h0⟩ := branch_competitor ha hp hn ht hl
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    refine ⟨b, hb, fun h ↦ ?_⟩
    rw [(same_ray _ h).2, hn] at h0
    linarith

/-- Exact range with fixed pair strength and fixed hopping. Both the
potential and the source may vary freely from site to site. -/
theorem uniform_range (φ : Fin 4 → ℂ) (d : ℝ) :
    (∃ (v : Fin 4 → ℝ) (ζ : Fin 4 → ℂ),
      Fits (field hop v) (-1) ζ (fun i ↦ ‖φ i‖ ^ 2 + d) φ) ↔
      0 < d ∧ d < 1 / 3 := by
  refine ⟨?_, fun hd ↦ subcritical φ hd.1 hd.2⟩
  rintro ⟨v, ζ, ⟨b, hb⟩, hu, he⟩
  have hp := fun i ↦ (he b hb i).1
  have hn := fun i ↦ (he b hb i).2
  constructor
  · by_contra! hd
    obtain ⟨t, ht, hl, hs, _⟩ := shifts (show 4 < |∑ i, v i| + 5 by
      linarith [abs_nonneg (∑ i, v i)])
    have hh := hd.trans_lt (bounds ht hl).1
    obtain ⟨w, hw, h0⟩ := branch_competitor hb hp hn ht hl
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self (∑ i, v i)]) (by linarith))
    linarith [(he w hw 0).2]
  · by_contra! hd
    obtain ⟨w, hw, hw'⟩ := degeneracy hd hb hp hn
    exact hw' (hu b w hb hw)

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Flux
