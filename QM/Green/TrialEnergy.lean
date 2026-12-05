/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GalitskiiMigdal
import QM.Green.Uniqueness

/-!
# A fixed-interaction minimum principle for the exact Green's function

For a trial Green's function at the same interaction and particle number, the occupied spectral
weight gives its density operator and the full first moment gives its one-body Hamiltonian.
Galitskii–Migdal then gives its ground energy. Changing the one-body Hamiltonian to the target
adds the full one-body energy difference evaluated at the trial density.

## Main results

* `trialEnergy_eq_expectation` identifies this spectral functional with the target Hamiltonian's
  expectation in the trial state.
* `isLeast_trialEnergy` gives the attained minimum on the gapped representable domain.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology

variable {M N : ℕ}

/-- The sum of the boundary residues of a Green's function, weighted by `f`. Used on Green's
functions with a finite Lehmann representation. -/
noncomputable def spectralMoment (G : ℂ → Matrix (Fin M) (Fin M) ℂ) (f : ℝ → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ∑ᶠ x : ℝ, f x • limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => (I * η) • G (x + I * η))

/-- Any finite Lehmann representation computes the same spectral moment, including when several
terms share a pole or have zero weight. -/
theorem spectralMoment_eq_sum {ι : Type*} [Fintype ι] {G : ℂ → Matrix (Fin M) (Fin M) ℂ}
    {ω : ι → ℝ} {W : ι → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ z : ℂ, 0 < z.im → G z = ∑ k, (z - ω k)⁻¹ • W k) (f : ℝ → ℂ) :
    spectralMoment G f = ∑ k, f (ω k) • W k := by
  classical
  have hr (x : ℝ) : limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => (I * η) • G (x + I * η)) =
      res ω W x :=
    (tendsto_residue_of_lehmann hG x).limUnder_eq
  let T := Finset.univ.image ω
  rw [spectralMoment, sum_smul_eq_sum_res f ω W (T := T) (fun k => by simp [T])]
  simp_rw [hr]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  have hne (k : ι) : ω k ≠ x := fun hk => h (by simp [T, ← hk])
  exact hx (by simp [res, hne])

/-- Energy evaluated from the trial Green's function. `D` is the occupied density operator, `K`
its energy-weighted analogue, and `h'` the reconstructed one-body Hamiltonian. -/
noncomputable def trialEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (μ : ℝ) (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  let D := spectralMoment G (fun x => if x < μ then 1 else 0)
  let K := spectralMoment G (fun x => if x < μ then (x : ℂ) else 0)
  let h' := spectralMoment G (fun x => (x : ℂ)) - fockMat 0 V Dᵀ
  ((2 : ℂ)⁻¹ * (K.trace + (h' * D).trace) + ((h - h') * D).trace).re

variable {h h' : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
variable {G : ℂ → Matrix (Fin M) (Fin M) ℂ} {Ψ Ψ' : Fock M} {E E' μ : ℝ}

/-- Spectral evaluation gives the trial ground energy plus the full one-body correction. -/
theorem trialEnergy_eq_ground_add_trace_of_activeGap (h : Matrix (Fin M) (Fin M) ℂ)
    (hH' : (ham h' V).IsHermitian)
    (hs : IsNGround (ham h' V) N Ψ' E') (hg : IsActiveGapPure hH' N Ψ' E' μ)
    (hG : ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) Ψ' z) :
    trialEnergy h V μ G = E' + ((h - h') * (rdm1 Ψ')ᵀ).trace.re := by
  let ω := lehmannPole hH' E'
  let W := lehmannWeight hH' Ψ'
  have hexp (z : ℂ) (hz : 0 < z.im) : G z = ∑ k, (z - ω k)⁻¹ • W k :=
    (hG z hz).trans (greenMat_eq_lehmann hH' hs.2.1 hz)
  have hD := sum_lt_lehmannWeight_of_activeGap hH' (isNumConserving_ham h' V) hs.1 hs.2.1 hg
  have hrec : spectralMoment G (fun x => (x : ℂ)) - fockMat 0 V (rdm1 Ψ') = h' := by
    rw [spectralMoment_eq_sum hexp, sum_lehmannPole_smul_weight h' V hH' hs.2.1 hs.1.1,
      fockMat_eq_add, add_sub_cancel_right]
  have hgm : (E' : ℂ) = (2 : ℂ)⁻¹ *
      ((spectralMoment G (fun x => if x < μ then (x : ℂ) else 0)).trace +
        (h' * (rdm1 Ψ')ᵀ).trace) := by
    rw [galitskii_migdal_of_activeGap h' V hH' hs hg, spectralMoment_eq_sum hexp, ← hD]
    congr 1
    simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [ω, W]
    split_ifs <;> simp
  have hocc := (spectralMoment_eq_sum hexp (fun x => if x < μ then 1 else 0)).trans hD
  simp only [trialEnergy, hocc,
    transpose_transpose, hrec, ← hgm, add_re, ofReal_re]

/-- The reconstructed trial energy is the full target expectation. Only the trial needs a gap. -/
theorem trialEnergy_eq_expectation_of_activeGap (h : Matrix (Fin M) (Fin M) ℂ) (hH' : (ham h' V).IsHermitian)
    (hs : IsNGround (ham h' V) N Ψ' E') (hg : IsActiveGapPure hH' N Ψ' E' μ)
    (hG : ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) Ψ' z) :
    trialEnergy h V μ G = (inner ℂ Ψ' (toFockCLM (ham h V) Ψ')).re := by
  rw [trialEnergy_eq_ground_add_trace_of_activeGap h hH' hs hg hG, inner_ham_eq h h', hs.2.1,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hs.1.1]
  simp [pairing, trace, Matrix.mul_apply]

/-- Spectral evaluation gives the trial ground energy plus the full one-body correction. -/
theorem trialEnergy_eq_ground_add_trace (h : Matrix (Fin M) (Fin M) ℂ)
    (hH' : (ham h' V).IsHermitian)
    (hs : IsNGround (ham h' V) N Ψ' E') (hg : IsChemGap (ham h' V) N E' μ)
    (hG : ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) Ψ' z) :
    trialEnergy h V μ G = E' + ((h - h') * (rdm1 Ψ')ᵀ).trace.re :=
  trialEnergy_eq_ground_add_trace_of_activeGap h hH' hs
    (activeGapPure_of_chemGap hH' (isNumConserving_ham h' V) hg Ψ') hG

/-- The reconstructed trial energy is the full target expectation. Only the trial needs a gap. -/
theorem trialEnergy_eq_expectation (h : Matrix (Fin M) (Fin M) ℂ) (hH' : (ham h' V).IsHermitian)
    (hs : IsNGround (ham h' V) N Ψ' E') (hg : IsChemGap (ham h' V) N E' μ)
    (hG : ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) Ψ' z) :
    trialEnergy h V μ G = (inner ℂ Ψ' (toFockCLM (ham h V) Ψ')).re :=
  trialEnergy_eq_expectation_of_activeGap h hH' hs
    (activeGapPure_of_chemGap hH' (isNumConserving_ham h' V) hg Ψ') hG

/-- A gapped pure ground-state representation at the fixed interaction, with its spectral cutoff.
Green's functions are compared on the open upper half plane. -/
def IsGappedGroundGreen (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (N : ℕ) (μ : ℝ)
    (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (h' : Matrix (Fin M) (Fin M) ℂ) (Ψ' : Fock M) (E' : ℝ),
    (ham h' V).IsHermitian ∧ IsNGround (ham h' V) N Ψ' E' ∧
    IsChemGap (ham h' V) N E' μ ∧ ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) Ψ' z

/-- The trial energy is independent of the admissible gap cutoff, even if the two
representations of the same Green's function use different ground states. -/
theorem trialEnergy_eq_of_gaps (h : Matrix (Fin M) (Fin M) ℂ) {ν : ℝ}
    (hμ : IsGappedGroundGreen V N μ G) (hν : IsGappedGroundGreen V N ν G) :
    trialEnergy h V μ G = trialEnergy h V ν G := by
  obtain ⟨a, ψ, e, ha, hs, hgap, hG⟩ := hμ
  obtain ⟨b, φ, e', hb, hs', hgap', hG'⟩ := hν
  have heq z (hz : 0 < (z : ℂ).im) := (hG z hz).symm.trans (hG' z hz)
  have hγ : rdm1 ψ = rdm1 φ := by
    rw [← rdm1Ens_single ψ, ← rdm1Ens_single φ]
    apply rdm1Ens_eq_of_gap ha hb (isNumConserving_ham a V) (isNumConserving_ham b V)
      (E := fun _ => e) (E' := fun _ => e') (isNEnsemble_single hs.1) _ (fun _ => hgap)
      (isNEnsemble_single hs'.1) _ (fun _ => hgap')
    · intro z hz
      simpa only [greenEns_single] using heq z hz
    · intro k; fin_cases k; exact hs.2.1
    · intro k; fin_cases k; exact hs'.2.1
  obtain rfl := eq_of_greenMat_eq ha hb hs.2.1 hs.1.1 hs'.2.1 hs'.1.1 heq hγ
  have le₁ := hs.2.2 φ hs'.1
  have le₂ := hs'.2.2 ψ hs.1
  rw [hs'.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, hs'.1.1] at le₁
  rw [hs.2.1, inner_smul_right, inner_self_eq_norm_sq_to_K, hs.1.1] at le₂
  have he : e = e' := le_antisymm (by simpa using le₁) (by simpa using le₂)
  rw [trialEnergy_eq_ground_add_trace h ha hs hgap hG,
    trialEnergy_eq_ground_add_trace h hb hs' hgap' hG', hγ, he]

/-- Every admissible trial gives an upper bound, even for a target without a gap. -/
theorem groundEnergy_le_trialEnergy (hs : IsNGround (ham h V) N Ψ E)
    (hG : IsGappedGroundGreen V N μ G) : E ≤ trialEnergy h V μ G := by
  obtain ⟨h', Ψ', E', hH', hs', hg', hG'⟩ := hG
  rw [trialEnergy_eq_expectation h hH' hs' hg' hG']
  exact hs.2.2 _ hs'.1

/-- The target's own gapped Green's function attains its exact energy. -/
theorem trialEnergy_self (hH : (ham h V).IsHermitian) (hs : IsNGround (ham h V) N Ψ E)
    (hg : IsChemGap (ham h V) N E μ) : trialEnergy h V μ (greenMat (ham h V) Ψ) = E := by
  rw [trialEnergy_eq_expectation h hH hs hg (fun _ _ => rfl), hs.2.1,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hs.1.1]
  simp

/-- Exact minimum principle over all admissible Green's functions and all their valid cutoffs. -/
theorem isLeast_trialEnergy (hH : (ham h V).IsHermitian) (hs : IsNGround (ham h V) N Ψ E)
    (hg : IsChemGap (ham h V) N E μ) :
    IsLeast ((fun p : (ℂ → Matrix (Fin M) (Fin M) ℂ) × ℝ => trialEnergy h V p.2 p.1) ''
      {p | IsGappedGroundGreen V N p.2 p.1}) E := by
  constructor
  · exact ⟨(greenMat (ham h V) Ψ, μ), ⟨h, Ψ, E, hH, hs, hg, fun _ _ => rfl⟩,
      trialEnergy_self hH hs hg⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact groundEnergy_le_trialEnergy hs hp

/-- The trial domain using only the nonzero addition and removal weights. -/
def IsActiveGappedGroundGreen (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (N : ℕ) (μ : ℝ)
    (G : ℂ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (h' : Matrix (Fin M) (Fin M) ℂ) (ψ : Fock M) (e : ℝ) (hH : (ham h' V).IsHermitian),
    IsNGround (ham h' V) N ψ e ∧ IsActiveGapPure hH N ψ e μ ∧
      ∀ z : ℂ, 0 < z.im → G z = greenMat (ham h' V) ψ z

/-- Every admissible trial gives an upper bound, even for a target without a gap. -/
theorem groundEnergy_le_trialEnergy_of_activeGap (hs : IsNGround (ham h V) N Ψ E)
    (hG : IsActiveGappedGroundGreen V N μ G) : E ≤ trialEnergy h V μ G := by
  obtain ⟨h', Ψ', E', hH', hs', hg', hG'⟩ := hG
  rw [trialEnergy_eq_expectation_of_activeGap h hH' hs' hg' hG']
  exact hs.2.2 _ hs'.1

/-- The target's own gapped Green's function attains its exact energy. -/
theorem trialEnergy_self_of_activeGap (hH : (ham h V).IsHermitian) (hs : IsNGround (ham h V) N Ψ E)
    (hg : IsActiveGapPure hH N Ψ E μ) : trialEnergy h V μ (greenMat (ham h V) Ψ) = E := by
  rw [trialEnergy_eq_expectation_of_activeGap h hH hs hg (fun _ _ => rfl), hs.2.1,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hs.1.1]
  simp

/-- Exact minimum principle over all admissible Green's functions and all their valid cutoffs. -/
theorem isLeast_trialEnergy_of_activeGap (hH : (ham h V).IsHermitian) (hs : IsNGround (ham h V) N Ψ E)
    (hg : IsActiveGapPure hH N Ψ E μ) :
    IsLeast ((fun p : (ℂ → Matrix (Fin M) (Fin M) ℂ) × ℝ => trialEnergy h V p.2 p.1) ''
      {p | IsActiveGappedGroundGreen V N p.2 p.1}) E := by
  constructor
  · exact ⟨(greenMat (ham h V) Ψ, μ), ⟨h, Ψ, E, hH, hs, hg, fun _ _ => rfl⟩,
      trialEnergy_self_of_activeGap hH hs hg⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact groundEnergy_le_trialEnergy_of_activeGap hs hp

end QM.Green
