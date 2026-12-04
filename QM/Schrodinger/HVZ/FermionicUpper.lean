/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicCompact
import QM.Schrodinger.HVZ.FermionicPacket
import QM.Schrodinger.HVZ.FermionicLower
import QM.Schrodinger.HVZ.Upper

/-!
# The fermionic HVZ theorem

## Main results

* `fermionic_hvz` identifies the essential spectrum of a spinless molecular Hamiltonian with
  the half-line starting at the ground energy of the antisymmetric residual ion.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology
open PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private theorem projected_weyl_vector (n : ℕ) {lam : ℝ} (hlam : fermionicEnergy R Z n ≤ lam)
    (m : ℕ) :
    let Q := molecule (n + 1) R Z
    ∃ f : 𝓢(Space ((n + 1) * 3), ℂ), schwartzIncl volume f ∈ fermionicSector (n + 1) ∧
      ‖schwartzIncl volume f‖ = 1 ∧ (∀ x, f x ≠ 0 → (m : ℝ) < ‖x‖) ∧
      ‖Q.hamiltonianOperator (Q.schwartzDom _ (molecule_potential R Z _) f) -
        (lam : ℂ) • schwartzIncl volume f‖ ≤
        (n + 1 : ℝ) * ‖antisymmetrize (n + 1)‖ * (3 / ((m : ℝ) + 1)) := by
  let δ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Φ, hc, hΦ, h1, hi, he⟩ := exists_compact_fermionic_approx_eigen R Z n hδ
  obtain ⟨v, hv, hd, hfar, hsep, k, a, L, hfun⟩ :=
    exists_separated_weyl_vector R Z n hlam m Φ hc h1 hi he
  let w := antisymmetricTrial v
  let I := schwartzIncl (d := (n + 1) * 3) volume
  let A := antisymmetrize (n + 1)
  let Q := molecule (n + 1) R Z
  let hQ := molecule_potential R Z (n + 1)
  let H (g : 𝓢(Space ((n + 1) * 3), ℂ)) := Q.hamiltonianOperator (Q.schwartzDom _ hQ g)
  have hres (p : Equiv.Perm (Fin n)) x :
      v (electronPerm (residualPerm 0 p) x) = ((p.sign : ℤ) : ℂ) • v x := by
    have e := electronPerm_splitPos (0 : Fin (n + 1)) p (pos 0 x) (restPos 0 x)
    rw [splitPos_pos_restPos] at e
    simp only [hfun, e, weylFun, pos_splitPos_self, restPos_splitPos,
      (schwartzIncl_mem_fermionic_iff Φ).mp hΦ, smul_eq_mul]
    ring
  -- On the placement occupied by the trial, the average has amplitude at least 1/(n+1).
  have hpoint (x : Space ((n + 1) * 3)) :
      (n + 1 : ℝ)⁻¹ ^ 2 * ‖v x‖ ^ 2 ≤ ‖w x‖ ^ 2 := by
    by_cases h : v x = 0
    · simp [h]
    · have hval := antisymmetricTrial_eq_on_separated v hsep hres (hsep x h)
      change _ ≤ ‖antisymmetricTrial v x‖ ^ 2
      rw [hval, norm_mul, mul_pow, norm_inv]
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw : (n + 1 : ℝ)⁻¹ ≤ ‖I w‖ := by
    have h := integral_mono ((integrable_norm_sq_schwartz v).const_mul _)
      (integrable_norm_sq_schwartz w) hpoint
    rw [integral_const_mul, hv, mul_one, ← norm_schwartzIncl_sq] at h
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h
  have hp : 0 < ‖I w‖ := lt_of_lt_of_le (by positivity : 0 < (n + 1 : ℝ)⁻¹) hw
  let c : ℂ := ((‖I w‖⁻¹ : ℝ) : ℂ)
  have hcn : ‖c‖ = ‖I w‖⁻¹ := by simp [c]
  have hcle : ‖c‖ ≤ (n + 1 : ℝ) := by
    rw [hcn, inv_le_comm₀ hp (by positivity)]
    exact hw
  have hIw : I w = A (I v) := (antisymmetrize_schwartzIncl v).symm
  have hwdef : H w - (lam : ℂ) • I w = A (H v - (lam : ℂ) • I v) := by
    rw [map_sub, map_smul, hIw]
    exact congrArg (· - (lam : ℂ) • A (I v)) (hamiltonian_antisymmetricTrial R Z v)
  have hdom : Q.schwartzDom _ hQ (c • w) = c • Q.schwartzDom _ hQ w := Subtype.ext (map_smul I _ _)
  have hI : I (c • w) = c • I w := map_smul I _ _
  refine ⟨c • w, hI ▸ (fermionicSector _).smul_mem _ (hIw ▸ antisymmetrize_mem _), ?_, ?_, ?_⟩
  · change ‖I (c • w)‖ = 1
    rw [hI, norm_smul, hcn, inv_mul_cancel₀ hp.ne']
  · intro x hn
    by_contra! h
    have hz (p : Equiv.Perm (Fin (n + 1))) : exchangeSchwartz p v x = 0 := by
      change v (electronPerm p x) = 0
      by_contra h'
      have hfar' := hfar _ h'
      exact (not_lt_of_ge h) (by simpa using hfar')
    exact hn (by simp [w, antisymmetricTrial, _root_.smul_apply, _root_.sum_apply, hz])
  · change ‖Q.hamiltonianOperator (Q.schwartzDom _ hQ (c • w)) - (lam : ℂ) • I (c • w)‖ ≤ _
    rw [hdom, LinearPMap.map_smul, hI, smul_comm (lam : ℂ) c, ← smul_sub, norm_smul]
    change ‖c‖ * ‖H w - (lam : ℂ) • I w‖ ≤ _
    rw [hwdef, mul_assoc]
    exact mul_le_mul hcle ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
      (norm_nonneg _) (by positivity)

/-- The fermionic essential spectrum is the half-line from the fermionic ion energy. -/
theorem fermionic_hvz (n : ℕ) :
    essSpectrum (isSelfAdjoint_fermionicHamiltonian R Z (n + 1)) =
      Set.Ici (fermionicEnergy R Z n) := by
  apply (fermionic_essSpectrum_subset_Ici R Z n).antisymm
  intro lam hlam
  choose f hs hn hf hd using projected_weyl_vector R Z n hlam
  let Q := molecule (n + 1) R Z
  let hQ := molecule_potential R Z (n + 1)
  let v (k : ℕ) : (fermionicHamiltonian R Z (n + 1)).domain :=
    ⟨⟨schwartzIncl volume (f k), hs k⟩, (LinearPMap.le_closure _).1
      (Q.mem_hamiltonian_domain_schwartz _ hQ (f k))⟩
  refine ⟨v, ?_, fun g ↦ weaklyNull_of_escaping_support f hn hf g.val, ?_⟩
  · change Tendsto (fun k ↦ ‖schwartzIncl volume (f k)‖) _ _
    simp [hn]
  · have hcl k : (fermionicHamiltonian R Z (n + 1) (v k)).val =
        Q.hamiltonianOperator (Q.schwartzDom _ hQ (f k)) := ((LinearPMap.le_closure _).2 rfl).symm
    apply squeeze_zero (g := fun k : ℕ ↦ (n + 1 : ℝ) * ‖antisymmetrize (n + 1)‖ *
      (3 / ((k : ℝ) + 1))) (fun k ↦ norm_nonneg _)
    · intro k
      change ‖(fermionicHamiltonian R Z (n + 1) (v k)).val -
        (lam : ℂ) • schwartzIncl volume (f k)‖ ≤ _
      rw [hcl]
      exact hd k
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
        ((n + 1 : ℝ) * ‖antisymmetrize (n + 1)‖ * 3)
      simpa [mul_assoc, div_eq_mul_inv] using h

end QM.Schrodinger.HVZ
