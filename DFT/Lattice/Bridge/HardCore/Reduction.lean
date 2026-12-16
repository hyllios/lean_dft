/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Local

/-!
# Reduction to a single hard-core site

With the other occupations fixed, sum the principal two-by-two blocks
for the empty and occupied states. The lower off-diagonal entry then
has the phase convention of the annihilation expectation.

## Main results

* `reduced_entries` recovers the occupation and complex amplitude.
* `necessary` bounds all site data of a hard-core ensemble.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset DFT.Scope ComplexConjugate
open scoped ComplexOrder

variable {L : ℕ}

def emptyAt (i : Fin L) := univ.filter (fun u : Config L => i ∉ u)

def reduced (ρ : FockOp L) (i : Fin L) : Local :=
  ∑ u ∈ emptyAt i, ρ.submatrix ![u,insert i u] ![u,insert i u]

lemma reduced_pos {ρ : FockOp L} (h : ρ.PosSemidef) (i : Fin L) :
    (reduced ρ i).PosSemidef := posSemidef_sum _ fun _ _ => h.submatrix _

lemma occupied_sum (i : Fin L) (f : Config L → ℂ) :
    (∑ u ∈ emptyAt i, f (insert i u)) = ∑ u, if i ∈ u then f u else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun u _ => insert i u) (by simp) ?_ ?_ (by simp)
  · intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    simpa [hu',hv'] using congrArg (fun w : Config L => w.erase i) he
  · intro u hu
    exact ⟨u.erase i, by simp [emptyAt],insert_erase (mem_filter.mp hu).2⟩

lemma reduced_trace (ρ : FockOp L) (i : Fin L) : (reduced ρ i).trace = ρ.trace := by
  have he := occupied_sum i fun u => ρ u u
  simp only [reduced, trace, Matrix.diag, Fin.sum_univ_two, Matrix.sum_apply,
    submatrix_apply, cons_val_zero, cons_val_one]
  rw [he, emptyAt, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by by_cases h : i ∈ u <;> simp [h]

theorem reduced_entries (ρ : FockOp L) (i : Fin L) :
    (reduced ρ i) 1 1 = (ρ * occupation i).trace ∧
    (reduced ρ i) 1 0 = (ρ * lower i).trace := by
  have hd (A : FockOp L) (u : Config L) :
      (ρ * A) u u = (ρ *ᵥ A *ᵥ Pi.single u 1) u := by
    rw [mulVec_mulVec, mulVec_single_one]; rfl
  constructor
  · simp only [reduced, Matrix.sum_apply, submatrix_apply, cons_val_one, cons_val_zero]
    rw [occupied_sum i (fun u => ρ u u)]
    apply sum_congr rfl
    intro u _
    change _ = (ρ * occupation i) u u
    rw [hd, occupation_single, mulVec_smul]
    by_cases h : i ∈ u <;> simp [h]
  · have he := occupied_sum i (fun u => ρ u (u.erase i))
    have h₀ : (reduced ρ i) 1 0 = ∑ u ∈ emptyAt i, ρ (insert i u) ((insert i u).erase i) := by
      simp only [reduced, Matrix.sum_apply, submatrix_apply, cons_val_one, cons_val_zero]
      exact sum_congr rfl fun u hu => by rw [erase_insert (mem_filter.mp hu).2]
    rw [h₀, he]
    apply sum_congr rfl
    intro u _
    change _ = (ρ * lower i) u u
    rw [hd, lower_single]
    by_cases h : i ∈ u <;> simp [h]

lemma reduced_site {ρ : FockOp L} (h : ρ ∈ densMats)
    {m : Fin L → ℝ} {Φ : Fin L → ℂ} (hd : data ρ m Φ) (i : Fin L) :
    site (m i) (Φ i) = reduced ρ i := by
  let R := reduced ρ i
  have hp := reduced_pos h.1 i
  have ht : R 0 0 + R 1 1 = 1 := by
    simpa [trace, Matrix.diag, Fin.sum_univ_two, R] using (reduced_trace ρ i).trans h.2
  have hm : R 1 1 = (m i : ℂ) := by
    have hre : (R 1 1).re = m i := by unfold R; rw [(reduced_entries ρ i).1, (hd i).1]
    have hc : conj (R 1 1) = R 1 1 := hp.isHermitian.apply 1 1
    rw [← hre]
    exact (Complex.conj_eq_iff_re.mp hc).symm
  have hz : R 1 0 = Φ i := (reduced_entries ρ i).2.trans (hd i).2
  have ha : R 0 1 = conj (R 1 0) := (hp.isHermitian.apply 0 1).symm
  have he : site (m i) (Φ i) = R := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [site, ha, hz, hm]
    linear_combination hm - ht
  exact he

theorem necessary {ρ : FockOp L} (h : ρ ∈ densMats)
    {m : Fin L → ℝ} {Φ : Fin L → ℂ} (hd : data ρ m Φ) (i : Fin L) :
    Allowed (m i) (Φ i) := by
  rw [← local_iff, reduced_site h hd]
  exact reduced_pos h.1 i

end

end DFT.Lattice.Bridge.HardCore
