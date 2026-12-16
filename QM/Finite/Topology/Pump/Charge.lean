/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Cycle
import QM.Finite.Topology.Pump.Chern

/-!
# Integrated particle current of the filled lower band

Positive current goes from B to the next A. Only an intercell leg
contributes to the flux across the cell boundary. The result is exact at
finite speed and independent of the number of cells.

## Main results

* `charges` evaluates all three cycles with the initial state fixed.
* `quantized` gives the slow limit even with varying ring length.
-/

namespace QM.Finite.Pump

noncomputable section
open Real ComplexConjugate Filter Topology
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L]

/-- Excitation probability at the turn. -/
def loss (ε : ℝ) := mix ε (duration ε) ^ 2

def charge (L : ℕ) [NeZero L] (b c : Bool) (ε : ℝ) : ℝ :=
  (∑ k : ZMod L, ((if c then transfer ε (incident b k ε) (residual c k ε) else 0)
    - (if b then transfer ε 1 0 else 0))) / L

theorem sum_phase (hL : 3 ≤ L) : ∑ k : ZMod L, phase true k = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have he : ∑ k : ZMod L, ZMod.stdAddChar (1 * k) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L one_ne_zero)
  simpa [phase] using he

theorem mean_sq (hL : 3 ≤ L) (u v : ℂ) :
    ∑ k : ZMod L, Complex.normSq (u + phase true k * v) =
      L * (Complex.normSq u + Complex.normSq v) := by
  have he (k : ZMod L) :
      (Complex.normSq (u + phase true k * v) : ℂ) =
        (Complex.normSq u + Complex.normSq v : ℂ) +
          phase true k * (v * conj u) + conj (phase true k) * (u * conj v) := by
    simp only [← Complex.mul_conj, map_add, map_mul]
    linear_combination v * conj v * phase_unit true k
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, he, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
    sum_phase hL, map_zero, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add]
  ring

theorem charges (hL : 3 ≤ L) {ε : ℝ} (he : 0 < ε) :
    charge L false true ε = (1 - loss ε) * (1 - 2 * loss ε) ∧
    charge L true false ε = -(1 - loss ε) ∧ charge L false false ε = 0 := by
  have h : (L : ℝ) ≠ 0 := by positivity
  have ha : Complex.normSq (amp ε (duration ε)) = 1 - loss ε := by
    unfold loss; linarith [amp_norm ε (duration ε)]
  have ht : transfer ε 1 0 = 1 - loss ε := by simp [integrated he, lo, ha]
  refine ⟨?_, ?_, by simp [charge]⟩
  · let A := amp ε (duration ε)
    let B : ℂ := mix ε (duration ε)
    have hB : Complex.normSq B = loss ε := by rw [Complex.normSq_ofReal, ← sq]; rfl
    have hc (k : ZMod L) :
        transfer ε (incident false k ε) (residual true k ε) =
          Complex.normSq (A^2 + phase true k * B^2) - loss ε := by
      have hp : Complex.normSq (phase true k) = 1 := by
        rw [Complex.normSq_eq_norm_sq, phase_norm, one_pow]
      rw [integrated he, lo, incident, residual, map_mul, hp, one_mul, hB]
      congr 2
      rw [show phase false k = 1 by rfl]
      unfold A B
      ring
    simp only [charge, Bool.false_eq_true, ↓reduceIte, hc, sub_zero, Finset.sum_sub_distrib,
      mean_sq hL, map_pow, hB, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold A
    rw [ha]
    field_simp
    ring
  · simp only [charge, Bool.false_eq_true, ↓reduceIte, ht, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, zero_sub, mul_div_cancel_left₀ _ h]

theorem loss_tends : Tendsto loss (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun ε => sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact sq_le_sq.mpr ((mix_bound (le_of_lt he) _).trans (le_abs_self ε))

/-- The ring length can depend on the speed, with no restriction on its growth. -/
theorem quantized (n : ℝ → ℕ) [∀ ε, NeZero (n ε)] (hn : ∀ ε, 3 ≤ n ε) (b : Bool) :
    Tendsto (fun ε => (charge (n ε) b (!b) ε : ℂ) -
      latticeChernNumber (mesh b (!b) : ZMod (n ε) × Fin 4 → _) (1,0) (0,1))
      (𝓝[>] 0) (𝓝 0) := by
  have h := loss_tends
  cases b
  · have hh := ((h.const_sub 1).mul ((h.const_mul 2).const_sub 1)).ofReal.sub_const 1
    norm_num at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    simp [chern_eq_winding (hn ε), winding (hn ε), (charges (hn ε) he).1]
  · have hh := (h.const_sub 1).neg.ofReal.sub_const (-1)
    norm_num at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    simp [chern_eq_winding (hn ε), winding (hn ε), (charges (hn ε) he).2.1]

end

end QM.Finite.Pump
