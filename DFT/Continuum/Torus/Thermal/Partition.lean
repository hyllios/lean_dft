/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Variational

/-!
# Variational partition function

## Main results

* `variational_partition_isLUB` identifies the supremum of all finite Peierls sums
  with the exponential of the Helmholtz infimum over arbitrary finite-energy mixtures.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Real ForMathlib SturmLiouville
open DFT.Continuum.Line.GroundState DFT.Continuum.Torus.GroundState

variable {n : ℕ}

def heatSums (W : RingInteraction n) (v : RingDual) (β : ℝ) : Set ℝ :=
  {z | ∃ (m : ℕ) (u : Fin m → UnitFermion n), Orthonormal ℂ (physicalState ∘ u) ∧
    z = ∑ i, exp (-β * (internalEnergy W (u i) + v (stateDensity (u i))))}

lemma unitFermion_nonempty (n : ℕ) : Nonempty (UnitFermion n) := by
  let N : ℝ := (n + 1 : ℕ)
  obtain ⟨r, hr, _, h⟩ := local_fermion_trials n (N • ringOne) (by
    intro t ht
    rw [Submodule.coe_smul, fnE_smul' _ _ ht,
      show fnE ringOne.val t = 1 from periodicRep_eval _ _ ht]
    dsimp [N]; positivity) (by simp [ringIntegral_one, N]) 1
  obtain ⟨u, _, _⟩ := h 0 (by simp) (by simpa using hr.le)
  exact ⟨u⟩

theorem variational_partition_isLUB (W : RingInteraction n) (v : RingDual) {β : ℝ}
    (hβ : 0 < β) : IsLUB (heatSums W v β) (exp (-β * variationalFreeEnergy W β v)) := by
  let E (u : UnitFermion n) := internalEnergy W u + v (stateDensity u)
  have ex := unitFermion_nonempty n
  let A := variationalFreeEnergy W β v
  constructor
  · rintro _ ⟨m, u, hu, rfl⟩
    change (∑ i, exp (-β * E (u i))) ≤ exp (-β * A)
    cases m with
    | zero => simpa only [Finset.univ_eq_empty, Finset.sum_empty] using exp_nonneg (-β * A)
    | succ m =>
      let Z := ∑ i, exp (-β * E (u i))
      have hZ : 0 < Z := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
      let Γ : FormEnsemble n := {
        Index := Fin (m + 1), u := u, orthogonal := hu, p := fun i => exp (-β * E (u i)) / Z,
        nonneg := fun _ => div_nonneg (exp_nonneg _) hZ.le,
        mass := by
          convert hasSum_fintype (fun i => exp (-β * E (u i)) / Z) using 1
          rw [← Finset.sum_div, div_self hZ.ne'],
        kinetic := (hasSum_fintype _).summable }
      have he := (Γ.entropy_bound W v hβ).2.2.mpr (by simp [Γ, E, Z, tsum_fintype])
      change Γ.entropy = β * (Γ.internal W + v Γ.density) +
        log (∑' i, exp (-β * E (u i))) at he
      rw [tsum_fintype] at he
      have ha : A ≤ Γ.internal W - Γ.entropy / β + v Γ.density :=
        ciInf_le (ensemble_free_energy_bdd W v hβ) Γ
      have hx := (div_le_iff₀ hβ).mp
        (show Γ.entropy / β ≤ Γ.internal W + v Γ.density - A by linarith)
      exact (log_le_iff_le_exp hZ).mp (by linarith)
  · intro B hB
    have cap (m) (u : Fin m → UnitFermion n) (hu : Orthonormal ℂ (physicalState ∘ u)) :
        ∑ i, exp (-β * E (u i)) ≤ B := hB ⟨m, u, hu, rfl⟩
    have pure := Classical.choice ex
    have hpure : Orthonormal ℂ (physicalState ∘ fun _ : Fin 1 => pure) := by
      exact (FormEnsemble.pure pure).orthogonal.comp (fun _ : Fin 1 => ()) (by
        intro a b _; exact Subsingleton.elim _ _)
    have hpos : 0 < B := (exp_pos _).trans_le (by simpa using cap 1 (fun _ => pure) hpure)
    have : Nonempty (FormEnsemble n) := ⟨FormEnsemble.pure pure⟩
    have low : -log B / β ≤ A := by
      apply le_ciInf
      intro Γ
      obtain ⟨hs, hz⟩ := heat_sum_of_finite_bound E β B cap Γ.u Γ.orthogonal
      have idx : Nonempty Γ.Index := by
        by_contra! h
        have := Γ.mass.tsum_eq
        simp at this
      have hz0 := (exp_pos _).trans_le (hs.le_tsum (Classical.arbitrary Γ.Index)
        (fun _ _ => exp_nonneg _))
      have hl := log_le_log hz0 hz
      have he := (Γ.entropy_bound W v hβ).2.1
      change Γ.entropy ≤ β * (Γ.internal W + v Γ.density) + log (∑' i, exp (-β * E (Γ.u i))) at he
      unfold ensembleFreeEnergy
      rw [div_le_iff₀ hβ]
      field_simp [hβ.ne']
      nlinarith
    exact (le_log_iff_exp_le hpos).mp (by linarith [(div_le_iff₀ hβ).mp low])

end DFT.Continuum.Torus.Thermal
