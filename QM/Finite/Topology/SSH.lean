/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Topology.DiscreteBerryPhase
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Berry phase of the Su–Schrieffer–Heeger chain

The unit cell puts the intracell hopping in the constant term of the lower-left
Bloch matrix entry. On an even cyclic grid, reflection relates the two halves of
the overlap product. Its sign is determined by the occupied orbitals at zero and
half the reciprocal period.

## Main results

* `ssh_spectrum` and `sshFrame_lowerBand` identify the two energies and a
  normalized frame of the lower band.
* `ssh_berryPhase` gives zero or π modulo 2π according to the ordering of the
  intracell and intercell hoppings.
-/

namespace QM.Finite

open Matrix ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Lower-left entry of the SSH Bloch Hamiltonian with positive-momentum phase. -/
noncomputable def sshHopping (v w : ℝ) (k : ZMod L) : ℂ :=
  v + w * ZMod.stdAddChar k

/-- Two-sublattice SSH Hamiltonian for intracell hopping `v` and intercell hopping `w`. -/
noncomputable def sshHamiltonian (v w : ℝ) (k : ZMod L) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, conj (sshHopping v w k); sshHopping v w k, 0]

theorem ssh_spectrum (v w : ℝ) (k : ZMod L) (E : ℂ) :
    E ∈ spectrum ℂ (sshHamiltonian v w k) ↔
      E = -(‖sshHopping v w k‖ : ℂ) ∨ E = (‖sshHopping v w k‖ : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_fin_two]
  let z := sshHopping v w k
  change (E - 0) * (E - 0) - (0 - conj z) * (0 - z) = 0 ↔ _
  rw [sub_zero, zero_sub, zero_sub, neg_mul_neg, Complex.conj_mul']
  rw [show E * E - (‖z‖ : ℂ) ^ 2 = (E - -(‖z‖ : ℂ)) * (E - (‖z‖ : ℂ)) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem hopping_ne_zero {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (k : ZMod L) : sshHopping v w k ≠ 0 := by
  intro h
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  apply hne
  simpa [ZMod.stdAddChar_apply, abs_of_pos hv, abs_of_pos hw] using he

private noncomputable def sshPhase (v w : ℝ) (k : ZMod L) : ℂ :=
  sshHopping v w k / ‖sshHopping v w k‖

private lemma phase_unit {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) (k : ZMod L) :
    conj (sshPhase v w k) * sshPhase v w k = 1 := by
  rw [Complex.conj_mul']
  simp [sshPhase, hopping_ne_zero hv hw hne]

private noncomputable def amplitude : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private lemma amplitude_sq : amplitude * amplitude = (2 : ℂ)⁻¹ := by
  unfold amplitude
  rw [← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A single-column occupied frame, in sublattice order, proportional to `(1,-z/|z|)`. -/
noncomputable def sshFrame (v w : ℝ) (k : ZMod L) : Matrix (Fin 2) Unit ℂ :=
  fun i _ => ![amplitude, -(amplitude * sshPhase v w k)] i

private lemma frameOverlap (v w : ℝ) (i j : ZMod L) :
    ((sshFrame v w i)ᴴ * sshFrame v w j) () () =
      (1 + conj (sshPhase v w i) * sshPhase v w j) / 2 := by
  have ha : conj amplitude = amplitude := Complex.conj_ofReal _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, sshFrame,
    ha]
  linear_combination (1 + conj (sshPhase v w i) * sshPhase v w j) * amplitude_sq

/-- Normalization and the lower-band eigenvalue equation at each momentum. -/
theorem sshFrame_lowerBand {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) (k : ZMod L) :
    (sshFrame v w k)ᴴ * sshFrame v w k = 1 ∧
      sshHamiltonian v w k * sshFrame v w k = (-(‖sshHopping v w k‖ : ℂ)) • sshFrame v w k := by
  constructor
  · ext i j
    cases i
    cases j
    rw [frameOverlap, phase_unit hv hw hne]
    norm_num
  · have hn : (‖sshHopping v w k‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hopping_ne_zero hv hw hne k))
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sshHamiltonian, sshFrame, sshPhase]
    all_goals field_simp
    linear_combination amplitude * Complex.conj_mul' (sshHopping v w k)

private lemma sshPhase_neg (v w : ℝ) (k : ZMod L) : sshPhase v w (-k) = conj (sshPhase v w k) := by
  have hz : sshHopping v w (-k) = conj (sshHopping v w k) := by
    simp only [sshHopping, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      map_add, map_mul, Complex.conj_ofReal]
    rw [← Circle.coe_inv_eq_conj (ZMod.toCircle k), Circle.coe_inv]
  simp [sshPhase, hz]

private lemma link_eq (v w : ℝ) (k : ZMod L) :
    overlapLink (sshFrame v w) 1 k = (1 + conj (sshPhase v w k) * sshPhase v w (k + 1)) / 2 := by
  exact (Matrix.det_unique _).trans (frameOverlap v w k (k + 1))

private lemma link_reflect (v w : ℝ) (k : ZMod L) :
    overlapLink (sshFrame v w) 1 (-k - 1) = overlapLink (sshFrame v w) 1 k := by
  rw [link_eq, link_eq, sub_add_cancel, show -k - 1 = -(k + 1) by ring, sshPhase_neg, sshPhase_neg]
  simp [mul_comm]

private lemma half_transport {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w) (m : ℕ) :
    let b := ∏ j ∈ Finset.range m, overlapLink (sshFrame v w) 1 (j : ZMod L)
    b * sshPhase v w (0 : ZMod L) = conj b * sshPhase v w (m : ZMod L) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    let k : ZMod L := m
    have step : overlapLink (sshFrame v w) 1 k * sshPhase v w k =
        conj (overlapLink (sshFrame v w) 1 k) * sshPhase v w (k + 1) := by
      rw [link_eq]
      simp only [map_div₀, map_add, map_one, map_mul, RingHomCompTriple.comp_apply,
        map_ofNat]
      linear_combination (sshPhase v w (k + 1) * phase_unit hv hw hne k -
        sshPhase v w k * phase_unit hv hw hne (k + 1)) / 2
    rw [Finset.prod_range_succ, Nat.cast_succ, map_mul]
    linear_combination overlapLink (sshFrame v w) 1 k * ih +
      conj (∏ j ∈ Finset.range m, overlapLink (sshFrame v w) 1 (j : ZMod L)) * step

open scoped Fin.CommRing in
private lemma product_halves (v w : ℝ) (m : ℕ) (hL : L = m + m) :
    berryOverlapProduct (sshFrame v w : ZMod L → _) =
      (∏ j ∈ Finset.range m, overlapLink (sshFrame v w) 1 (j : ZMod L)) ^ 2 := by
  let f (j : ℕ) := overlapLink (sshFrame v w) 1 (j : ZMod L)
  have hc (i : Fin L) : (ZMod.finEquiv L) i = (i.val : ZMod L) := by
    rw [← map_natCast (ZMod.finEquiv L), Fin.cast_val_eq_self]
  have hfull : berryOverlapProduct (sshFrame v w : ZMod L → _) = ∏ j ∈ Finset.range L, f j := by
    rw [berryOverlapProduct, ← Fin.prod_univ_eq_prod_range]
    simpa only [f, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hc] using
      ((ZMod.finEquiv L).toEquiv.prod_comp (overlapLink (sshFrame v w) 1)).symm
  have reflect (j : ℕ) (hj : j < m) : f (m + j) = f (m - 1 - j) := by
    have hnat : (m + j) + (m - 1 - j) + 1 = L := by omega
    have hz := congrArg (fun d : ℕ => (d : ZMod L)) hnat
    push_cast only [Nat.cast_add, Nat.cast_one] at hz
    rw [ZMod.natCast_self] at hz
    have hidx : ((m + j : ℕ) : ZMod L) = -((m - 1 - j : ℕ) : ZMod L) - 1 := by
      push_cast only [Nat.cast_add]
      linear_combination hz
    change overlapLink _ 1 ((m + j : ℕ) : ZMod L) = _
    rw [hidx, link_reflect]
  rw [hfull, congrArg (fun N => ∏ j ∈ Finset.range N, f j) hL, Finset.prod_range_add, pow_two]
  apply congrArg ((∏ j ∈ Finset.range m, f j) * ·)
  exact (Finset.prod_congr rfl fun j hj => reflect j (Finset.mem_range.mp hj)).trans
    (Finset.prod_range_reflect f m)

private lemma phase_endpoints {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (m : ℕ) (hL : L = m + m) :
    sshPhase v w (0 : ZMod L) = 1 ∧
    sshPhase v w (m : ZMod L) = if w < v then 1 else -1 := by
  have hm : 0 < m := by have := NeZero.pos L; omega
  have hc : ZMod.stdAddChar (m : ZMod L) = -1 := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_pi_mul_I]
    congr 1
    have hcast : (L : ℂ) = (m : ℂ) + m := by exact_mod_cast hL
    rw [hcast]
    apply (div_eq_iff (by exact_mod_cast (show m + m ≠ 0 by omega) : (m : ℂ) + m ≠ 0)).mpr
    ring
  constructor
  · have hz : sshHopping v w (0 : ZMod L) = ((v + w : ℝ) : ℂ) := by simp [sshHopping]
    rw [sshPhase, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hv hw),
      div_self (by exact_mod_cast (add_pos hv hw).ne')]
  · have hz : sshHopping v w (m : ZMod L) = ((v - w : ℝ) : ℂ) := by
      simp [sshHopping, hc, sub_eq_add_neg]
    rw [sshPhase, hz, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_pos (sub_pos.mpr h), div_self (by exact_mod_cast (sub_pos.mpr h).ne')]
    · have h' := sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt h) hne)
      rw [abs_of_neg h', Complex.ofReal_neg, div_neg, div_self (by exact_mod_cast h'.ne)]

/-- On an even grid the lower-band Berry phase, taken modulo 2π, is zero for stronger
intracell hopping and π for stronger intercell hopping. -/
theorem ssh_berryPhase {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (m : ℕ) (hL : L = m + m)
    (hlink : ∀ k : ZMod L, overlapLink (sshFrame v w) 1 k ≠ 0) :
    (discreteBerryPhase (sshFrame v w : ZMod L → _) : Real.Angle) =
      if w < v then 0 else (Real.pi : Real.Angle) := by
  let b := ∏ j ∈ Finset.range m, overlapLink (sshFrame v w) 1 (j : ZMod L)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hlink _
  obtain ⟨h0, hm⟩ := phase_endpoints hv hw hne m hL
  have ht := half_transport (L := L) hv hw hne m
  change b * _ = conj b * _ at ht
  rw [h0, mul_one, hm] at ht
  have hprod : berryOverlapProduct (sshFrame v w : ZMod L → _) =
      (Complex.normSq b : ℂ) * (if w < v then 1 else -1) := by
    rw [product_halves v w m hL]
    change b ^ 2 = _
    calc
      b ^ 2 = b * (conj b * (if w < v then 1 else -1)) := by rw [← ht, pow_two]
      _ = _ := by rw [← mul_assoc, Complex.mul_conj]
  rw [discreteBerryPhase, hprod, Complex.arg_real_mul _ (Complex.normSq_pos.mpr hb)]
  split_ifs <;> simp [Complex.arg_neg_one]

/-- The phase formula in any normalized occupied frame of the SSH lower band. -/
theorem ssh_berryPhase_of_projector_eq {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (m : ℕ) (hL : L = m + m) (u : ZMod L → Matrix (Fin 2) Unit ℂ)
    (hu : ∀ k, (u k)ᴴ * u k = 1)
    (hP : ∀ k, u k * (u k)ᴴ = sshFrame v w k * (sshFrame v w k)ᴴ)
    (hlink : ∀ k, overlapLink u 1 k ≠ 0) :
    (discreteBerryPhase u : Real.Angle) = if w < v then 0 else (Real.pi : Real.Angle) := by
  obtain ⟨hl, he⟩ := discreteBerryPhase_eq_of_projector_eq u (sshFrame v w) hu
    (fun k => (sshFrame_lowerBand hv hw hne k).1) hP hlink
  rw [he]
  exact ssh_berryPhase hv hw hne m hL hl

end QM.Finite
