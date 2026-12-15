/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Dual
import DFT.Lattice.Bridge.PairingSelection
import QM.ManyBody.Pairing.EnsembleRange

/-!
# Exact coherence selected by nonzero hopping

## Main results

* `minimum` identifies the energy and all minimizing one-body matrices.
* `selected_matrix` fixes the full generalized density of the cooling state.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu DFT.Scope
open scoped ComplexOrder
noncomputable section

private abbrev Op := FockOp 4
private abbrev State := MState (Finset (Fin 4))

def normalOf (ρ : Op) : Block :=
  fun i j => generalizedRDM ρ (.inl i) (.inl j)

lemma normal_entry (ρ : Op) (i j : Fin 4) :
    normalOf ρ i j = (ρ * (cre i * ann j)).trace := by
  simp [normalOf, generalizedRDM, doubledField, ann]

lemma energy (ρ : Op) : trv hop ρ = kinetic (normalOf ρ) := by
  change (ρ * hop).trace.re = _
  simp only [kinetic, normal_entry, hop, Matrix.mul_neg, conjTranspose_add, conjTranspose_mul,
    ann, conjTranspose_conjTranspose, Matrix.mul_add, trace_neg, trace_add,
    Complex.neg_re, Complex.add_re]
  ring_nf

lemma matrix_of_state {ρ : Op} (h : ρ ∈ densMats) :
    generalizedRDM ρ = nambuMatrix (normalOf ρ) (pairingMatrix ρ) := by
  have hh := (generalizedRDM_posSemidef h.1).isHermitian
  ext (i | i) (j | j)
  · rfl
  · exact (hh.apply _ _).symm
  · rfl
  · have hc := compatible h.2 (.inr i) (.inr j)
    simpa [nambuMatrix, normalOf, Matrix.one_apply] using eq_sub_of_add_eq hc

private lemma charge {ρ : Op} (h : ρ ∈ densMats) (i j : Fin 4) :
    normalOf ρ i i + normalOf ρ j j = (trv (num i + num j) ρ : ℂ) := by
  have hh := (generalizedRDM_posSemidef h.1).isHermitian
  have hd (k : Fin 4) : (normalOf ρ k k).im = 0 := by
    have he : star (normalOf ρ k k) = normalOf ρ k k := hh.apply _ _
    have him := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  change _ = (↑(ρ * (num i + num j)).trace.re : ℂ)
  rw [Matrix.mul_add, trace_add, num, num, ← normal_entry, ← normal_entry]
  exact Complex.ext (by simp) (by simp [hd])

lemma fixed_data {ρ : Op} (h : ρ ∈ densMats) :
    Matches ρ ↔ normalOf ρ 0 0 + normalOf ρ 1 1 = 4 / 3 ∧
      normalOf ρ 2 2 + normalOf ρ 3 3 = 5 / 3 ∧ pairingMatrix ρ = pairs := by
  rw [Matches, charge h, charge h, countA, countB, site_densities.1, site_densities.2,
    anomalous_density, pairs]
  norm_num [Complex.div_re, Complex.normSq_ofNat]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by apply Complex.ofReal_injective; push_cast; exact h₁,
      by apply Complex.ofReal_injective; push_cast; exact h₂, h₃⟩

variable {r q t : ℝ}

lemma candidate_state (h : Root r q) :
    ∃ σ : State, Matches σ.m ∧ normalOf σ.m = normal q := by
  obtain ⟨σ, he⟩ := ensemble_iff.mpr ⟨candidate_compatible q, feasible h⟩
  change generalizedRDM σ.m = candidate q at he
  have hn : normalOf σ.m = normal q := by
    ext i j
    rw [normalOf, he]
    rfl
  refine ⟨σ, (fixed_data ⟨σ.psd, σ.tr'⟩).mpr ?_, hn⟩
  rw [hn]
  refine ⟨by norm_num [normal], by norm_num [normal], ?_⟩
  ext i j
  rw [← generalizedRDM_inr_inl, he]
  rfl

lemma slope_pos (h : Root r q) (ht : 0 < t * r) : 0 < t * slope r q := by
  have hq : 0 < t * q := by
    have hl := mul_pos ht h.pos
    have he : t * r * (r * q) = 26 * (t * q) := by
      linear_combination t * q * h.sq
    linarith
  unfold slope
  nlinarith only [ht, hq]

theorem minimum (h : Root r q) (ht : 0 < t * r) {ρ : Op}
    (hp : ρ ∈ densMats) (hm : Matches ρ) :
    -4 * t * q ≤ trv (t • hop) ρ ∧
      (trv (t • hop) ρ = -4 * t * q ↔ normalOf ρ = normal q) := by
  obtain ⟨ha, hb, hc⟩ := (fixed_data hp).mp hm
  have hg := matrix_of_state hp
  rw [hc] at hg
  have h1 := generalizedRDM_posSemidef hp.1
  have h2 := one_sub_generalizedRDM_posSemidef hp.1 hp.2
  rw [hg] at h1 h2
  obtain ⟨hlo, heq⟩ := optimal h ha hb h1 h2
  have hs := slope_pos h ht
  have hmul : t * slope r q * (t * kinetic (normalOf ρ) - -4 * t * q) =
      t ^ 2 * (slope r q * (kinetic (normalOf ρ) - kinetic (normal q))) := by
    rw [kinetic_normal]; ring
  rw [trv_smul, energy]
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (hmul.symm ▸
    mul_nonneg (sq_nonneg t) hlo) hs), ?_⟩
  constructor
  · intro hh
    rw [hh, sub_self, mul_zero] at hmul
    have ht0 : t ≠ 0 := left_ne_zero_of_mul ht.ne'
    exact heq ((mul_eq_zero.mp hmul.symm).resolve_left (pow_ne_zero _ ht0))
  intro hh
  rw [hh, kinetic_normal]
  ring

theorem selected_matrix (h : Root r q) (ht : 0 < t * r) :
    generalizedRDM (coolingState t).m = candidate q := by
  obtain ⟨σ, hm, hn⟩ := candidate_state h
  have hm' := (data_iff _ (hopping_hermitian t) ⟨σ.psd, σ.tr'⟩).mpr hm
  have hu : trv (t • hop) (coolingState t).m ≤ trv (t • hop) σ.m :=
    ((cooling_selected t).2 σ hm').1
  rw [(minimum h ht ⟨σ.psd, σ.tr'⟩ hm).2.mpr hn] at hu
  have hp : (coolingState t).m ∈ densMats := ⟨(coolingState t).psd, (coolingState t).tr'⟩
  obtain ⟨hl, he⟩ := minimum h ht hp (cooling_matches t)
  rw [matrix_of_state hp, he.mp (le_antisymm hu hl),
    ((fixed_data hp).mp (cooling_matches t)).2.2]
  rfl

lemma exists_root {t : ℝ} (ht : t ≠ 0) : ∃ r q, Root r q ∧ 0 < t * r := by
  let a := Real.sqrt 26
  let b := Real.sqrt (26 / 100 + 4 / 225)
  have ha : a ^ 2 = 26 := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = 26 / 100 + 4 / 225 := Real.sq_sqrt (by norm_num)
  have ha' : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hb' : a / 10 < b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  let q := (b - a/10)/2
  have hq : 0 < q := half_pos (sub_pos.mpr hb')
  have he : q ^ 2 + a * q / 10 = 1 / 225 := by
    unfold q
    linear_combination hb / 4 - ha / 400
  rcases ht.lt_or_gt with h | h
  · exact ⟨-a, -q, ⟨by rwa [neg_sq], by rwa [neg_sq, neg_mul_neg],
      by rw [neg_mul_neg]; exact mul_pos ha' hq⟩, mul_pos_of_neg_of_neg h (neg_neg_of_pos ha')⟩
  exact ⟨a, q, ⟨ha, he, mul_pos ha' hq⟩, mul_pos h ha'⟩

end
end DFT.Lattice.Bridge.PairedSites.Cooling
