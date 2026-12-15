/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing
import QM.Finite.Ensemble.Response

/-!
# Static pair sources in finite fermion systems

The fixed Hamiltonian may include interactions. Number conservation is needed
only to locate zero response at zero source.

## Main results

* `source_eq_of_pairing_eq` recovers the source operator from the pair matrix.
* `negative_work` gives a strict sign for the induced response.
* `pairing_eq_zero_iff` and `remove_source` describe removal at fixed volume.
-/

namespace QM.ManyBody.PairSource

open Matrix QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {M : ℕ}

private def lowering (d : Matrix (Fin M) (Fin M) ℂ) : FockOp M :=
  ∑ i, ∑ j, d i j • (ann i * ann j)

/-- Complex pair coupling plus its adjoint. Redundant coefficients are allowed. -/
def source (d : Matrix (Fin M) (Fin M) ℂ) : FockOp M :=
  lowering d + (lowering d)ᴴ

lemma hermitian (d : Matrix (Fin M) (Fin M) ℂ) : (source d).IsHermitian := by
  rw [IsHermitian, source, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

@[simp] lemma source_zero : source (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by
  simp [source, lowering]

private lemma work {ρ : FockOp M} (h : ρ.IsHermitian) (d : Matrix (Fin M) (Fin M) ℂ) :
    (ρ * source d).trace.re = 2 * (∑ i, ∑ j, d i j * pairingMatrix ρ i j).re := by
  have he : (ρ * (lowering d)ᴴ).trace = star (ρ * lowering d).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, h.eq, trace_mul_comm]
  rw [source, Matrix.mul_add, trace_add, he]
  simp [lowering, Finset.mul_sum, trace_sum, trace_smul,
    pairingMatrix, two_mul]

private lemma source_trace (d : Matrix (Fin M) (Fin M) ℂ) :
    (source d).trace.re = 0 := by
  have hz : pairingMatrix (1 : FockOp M) = 0 :=
    pairingMatrix_eq_zero_of_commute (Commute.one_left _)
  simpa [hz] using work (isHermitian_one (n := Finset (Fin M)) (α := ℂ)) d

variable {H : FockOp M} (hH : H.IsHermitian) {β : ℝ} (hb : 0 < β)
  {d e : Matrix (Fin M) (Fin M) ℂ}

include hH hb in
/-- The measured pairing matrix identifies the entire source operator. -/
theorem source_eq_of_pairing_eq
    (he : pairingMatrix (gibbs (H + source d) β) = pairingMatrix (gibbs (H + source e) β)) :
    source d = source e := by
  have hd := hH.add (hermitian d)
  have he' := hH.add (hermitian e)
  have hg : gibbs (H + source d) β = gibbs (H + source e) β := by
    apply gibbs_eq_of_response_eq hd he' hb
    rw [add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      Complex.sub_re, Complex.sub_re]
    simp only [work (gibbs_isHermitian _), he]
  obtain ⟨c, hc⟩ := scalar_of_gibbs_eq hd he' hb hg
  rw [add_sub_add_left_eq_sub] at hc
  have ht := congrArg (fun A : FockOp M => A.trace.re) hc
  simp only [trace_sub, Complex.sub_re, source_trace, sub_zero, trace_smul, trace_one,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    Complex.natCast_re] at ht
  have h0 := (mul_eq_zero.mp ht.symm).resolve_right (by positivity)
  rw [h0, Complex.ofReal_zero, zero_smul] at hc
  exact sub_eq_zero.mp hc

variable (hn : Commute H numTot)

include hH hn in
/-- The number symmetry is inherited by the finite-volume Gibbs state. -/
theorem zero_pairing (β : ℝ) : pairingMatrix (gibbs H β) = 0 := by
  apply pairingMatrix_eq_zero_of_commute
  rw [gibbs_eq_exp hH]
  exact ((hn.smul_left _).exp_left).smul_left _

include hH hn hb in
/-- A nonzero source induces a response strictly lowering its coupling energy. -/
theorem negative_work (hd : source d ≠ 0) : (gibbs (H + source d) β * source d).trace.re < 0 := by
  have hk := hH.add (hermitian d)
  have hz : (gibbs H β * source d).trace.re = 0 := by
    rw [work (gibbs_isHermitian _), zero_pairing hH hn]
    simp
  have hl := gibbs_response_le hk hH hb
  rw [add_sub_cancel_left, hz] at hl
  refine hl.lt_of_ne fun he => hd ?_
  have h : gibbs (H + source d) β = gibbs H β := by
    apply gibbs_eq_of_response_eq hk hH hb
    rw [add_sub_cancel_left, hz, he]
  simpa only [source_zero] using source_eq_of_pairing_eq hH hb (d := d) (e := 0)
    (by rw [source_zero, add_zero, h])

include hH hn hb in
/-- At positive temperature vanishing pair amplitudes detect zero source. -/
theorem pairing_eq_zero_iff :
    pairingMatrix (gibbs (H + source d) β) = 0 ↔ source d = 0 := by
  constructor
  · intro h
    by_contra hd
    have hl := negative_work hH hb hn hd
    rw [work (gibbs_isHermitian _), h] at hl
    simp at hl
  intro hd
  rw [hd, add_zero, zero_pairing hH hn]

include hH hn in
/-- The source may approach zero along an arbitrary path at fixed volume. -/
theorem remove_source (β : ℝ) :
    Tendsto (fun d => pairingMatrix (gibbs (H + source d) β)) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun d => H + source d) := by
    unfold source lowering
    fun_prop
  have hg := continuous_gibbs hc (fun d => hH.add (hermitian d)) β
  have hp : Continuous (fun d => pairingMatrix (gibbs (H + source d) β)) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun d => (gibbs (H + source d) β * (ann i * ann j)).trace)
    exact (hg.mul continuous_const).matrix_trace
  simpa only [source_zero, add_zero, zero_pairing hH hn] using hp.tendsto 0

end
end QM.ManyBody.PairSource
