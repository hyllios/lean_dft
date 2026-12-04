/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.MinMaxEigen
import QM.Schrodinger.HVZ.MinMaxWeyl
import QM.Schrodinger.HVZ.FermionicUpper
import QM.Schrodinger.HVZ.Ground

/-!
# Molecular min–max levels

## Main results

* `molecular_minMax` and `fermionic_minMax` identify every positive-index variational level
  with the corresponding eigenvalue below ionization, counted with multiplicity, or with
  the sector ionization threshold once the bound levels are exhausted.
-/

open Module Submodule
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A : H →ₗ.[ℂ] H}

/-- At least k eigenvalues satisfying P, counted with multiplicity. Distinct indices may
carry the same energy and must carry orthonormal eigenvectors. -/
def HasEigenfamily (A : H →ₗ.[ℂ] H) (k : ℕ) (P : ℝ → Prop) : Prop :=
  ∃ (v : Fin k → A.domain) (a : Fin k → ℝ), Orthonormal ℂ (fun i ↦ (v i : H)) ∧
    (∀ i, P (a i)) ∧ ∀ i, A (v i) = (a i : ℂ) • (v i : H)

/-- The level is the kth eigenvalue below s, or equals s after the discrete levels run out. -/
def IsMinMaxLevel (A : H →ₗ.[ℂ] H) (k : ℕ) (s : ℝ) : Prop :=
  let e := A.minMaxLevel k
  (e < s ∧ A.HasEigenfamily k (· ≤ e) ∧ ¬ A.HasEigenfamily k (· < e) ∧
    ∃ x : A.domain, ‖(x : H)‖ = 1 ∧ A x = (e : ℂ) • (x : H)) ∨
    (e = s ∧ ¬ A.HasEigenfamily k (· < s))

private theorem le_of_approx_family {k : ℕ} (v : Fin (k + 1) → A.domain)
    (hv : Orthonormal ℂ (fun i ↦ (v i : H))) (a : Fin (k + 1) → ℝ) {e δ b : ℝ}
    (ha : ∀ i, a i ≤ e)
    (hd : ∀ i, ‖A (v i) - (a i : ℂ) • (v i : H)‖ ≤ δ)
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    A.minMaxLevel (k + 1) ≤ e + ((k + 1 : ℕ) : ℝ) * δ := by
  obtain ⟨V, hV, hk, hu⟩ := trial_bound_of_orthonormal_approx v hv a ha hd
  obtain ⟨x, hx, hn, _⟩ := exists_unit_orthogonal_in_trial V (m := 0) Fin.elim0 (by omega)
  exact (minMaxLevel_le_trial V hk hb).trans (csSup_le ⟨_, x, hx, hn, rfl⟩ hu)

private theorem le_of_eigenfamily {k : ℕ} {e b : ℝ} (h : A.HasEigenfamily (k + 1) (· ≤ e))
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    A.minMaxLevel (k + 1) ≤ e := by
  obtain ⟨v, a, hv, ha, he⟩ := h
  simpa using le_of_approx_family v hv a ha (δ := 0) (fun i ↦ by simp [he i]) hb

private theorem lt_of_eigenfamily {k : ℕ} {e b : ℝ} (h : A.HasEigenfamily (k + 1) (· < e))
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    A.minMaxLevel (k + 1) < e := by
  obtain ⟨v, a, hv, ha, he⟩ := h
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  exact (le_of_eigenfamily ⟨v, a, hv, fun i ↦ hj i (Finset.mem_univ _), he⟩ hb).trans_lt (ha j)

/-- The min–max theorem at the bottom of the Weyl essential spectrum. -/
theorem isMinMaxLevel_of_essential [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (k : ℕ) {s b : ℝ} (hA : IsSelfAdjoint A) (hs : essSpectrum hA ⊆ Set.Ici s)
    (hess : s ∈ essSpectrum hA)
    (hb : ∀ u : A.domain, ‖(u : H)‖ = 1 → b ≤ (inner ℂ (u : H) (A u)).re) :
    A.IsMinMaxLevel (k + 1) s := by
  have approx (δ : ℝ) (hδ : 0 < δ) := exists_orthonormal_approx_of_essential hess hδ (k + 1)
  have hupper : A.minMaxLevel (k + 1) ≤ s := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := ε / (k + 1 : ℝ)
    obtain ⟨v, hv, hd⟩ := approx δ (by dsimp [δ]; positivity)
    have h := le_of_approx_family v hv (fun _ ↦ s) (fun _ ↦ le_rfl)
      (δ := δ) (fun i ↦ (hd i).le) hb
    convert h using 1
    push_cast; dsimp [δ]; field_simp
  obtain ⟨d⟩ := exists_variationalStep k hA hs hb
  obtain ⟨u, hu, hd⟩ := approx 1 one_pos
  obtain ⟨V, hV, hdim, _⟩ := trial_bound_of_orthonormal_approx u hu (fun _ ↦ s) (fun _ ↦ le_rfl)
    (fun i ↦ (hd i).le)
  have hl := le_minMaxLevel_of_orthogonal (fun i ↦ (d.v i : H)) d.count_le ⟨V, hV, hdim⟩ d.lower
  by_cases hlt : d.level < s
  · obtain ⟨hcnt, x, hn, ho, he⟩ := d.next hlt
    have hex : A.HasEigenfamily (d.count + 1) (· ≤ d.level) := by
      refine ⟨Matrix.vecCons x d.v, Matrix.vecCons d.level d.energy, ?_,
        Fin.forall_fin_succ.mpr ⟨le_rfl, d.ordered⟩, Fin.forall_fin_succ.mpr ⟨he, d.eigen⟩⟩
      convert (orthonormal_vecCons_iff.mpr
        ⟨hn, fun i ↦ inner_eq_zero_symm.mp (ho i), d.ortho⟩) using 1
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcnt] at hex
    have eq := (le_of_eigenfamily hex hb).antisymm hl
    left
    rw [eq]
    exact ⟨hlt, hex, fun h ↦ (lt_of_eigenfamily h hb).not_ge hl, x, hn, he⟩
  · have eq := hupper.antisymm ((le_of_not_gt hlt).trans hl)
    exact Or.inr ⟨eq, fun h ↦ (lt_of_eigenfamily h hb).ne eq⟩

end LinearPMap

open QuantumMechanics QM.Schrodinger.Kato

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

/-- The unrestricted molecular min–max levels, including multiplicity and threshold saturation. -/
theorem molecular_minMax (n k : ℕ) :
    (molecule (n + 1) R Z).hamiltonianOperator.closure.IsMinMaxLevel (k + 1) (molEnergy n R Z) := by
  apply LinearPMap.isMinMaxLevel_of_essential k (b := molEnergy (n + 1) R Z)
    (isSelfAdjoint_molecule R Z _) (essSpectrum_subset_Ici R Z n)
  · rw [hvz R Z n]; exact Set.mem_Ici.mpr le_rfl
  · intro u hu
    have h := formEnergy_mul_le (molecule_formValues_bddBelow R Z (n + 1)) u
    rwa [hu, one_pow, mul_one] at h

/-- All variational levels of the spinless fermionic Hamiltonian use the fermionic ion energy. -/
theorem fermionic_minMax (n k : ℕ) :
    (fermionicHamiltonian R Z (n + 1)).IsMinMaxLevel (k + 1) (fermionicEnergy R Z n) := by
  apply LinearPMap.isMinMaxLevel_of_essential k (b := fermionicEnergy R Z (n + 1))
    (isSelfAdjoint_fermionicHamiltonian R Z _) (fermionic_essSpectrum_subset_Ici R Z n)
  · rw [fermionic_hvz R Z n]; exact Set.mem_Ici.mpr le_rfl
  · intro u hu
    have h := fermionicEnergy_mul_le R Z u
    rwa [hu, one_pow, mul_one] at h

/-- The first unrestricted molecular min–max level is the molecular ground energy. -/
theorem molecular_minMaxLevel_one (n : ℕ) :
    (molecule n R Z).hamiltonianOperator.closure.minMaxLevel 1 = molEnergy n R Z :=
  LinearPMap.minMaxLevel_one _

/-- The first fermionic min–max level equals the variational energy on the closed domain. -/
theorem fermionic_minMaxLevel_one (n : ℕ) :
    (fermionicHamiltonian R Z n).minMaxLevel 1 = fermionicEnergy R Z n :=
  LinearPMap.minMaxLevel_one _

end QM.Schrodinger.HVZ
