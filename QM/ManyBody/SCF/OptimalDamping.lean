/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.HartreeFockAufbau
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Optimal damping for finite-basis Hartree–Fock theory

At each ensemble density the linear Fock energy selects an occupied projector.
An exact line search toward it selects the next density. Both minimizations allow ties.
The matrix pairing uses the convention of `hfEnergy_add_smul_fock`.

## Main results

* `exists_optimalDampingStep` gives a step from every admissible initial density.
* `optimalDamping_energy_antitone` gives monotonicity of the energies.
* `optimalDamping_cluster_stationary` gives the Hartree–Fock first-order inequality
  at every accumulation point of the densities.
-/

namespace QM.ManyBody

open Matrix Set Filter
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

variable {M : ℕ}
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Ensemble one-body densities with particle number `N`. -/
def hfDensitySet (M N : ℕ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {D | D.PosSemidef ∧ (1 - D).PosSemidef ∧ D.trace = N}

open scoped MatrixOrder in
private lemma compact_hfDensitySet (N : ℕ) : IsCompact (hfDensitySet M N) := by
  have hc : IsClosed (hfDensitySet M N) :=
    isClosed_setOfPred_posSemidef.inter
      ((isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)).inter
        (isClosed_eq (by fun_prop) continuous_const))
  refine (isCompact_closedBall (0 : Mat[M]) 1).of_isClosed_subset hc fun D hD => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg D hD.1.nonneg).mpr hD.2.1

private lemma segment_mem_hfDensitySet {N : ℕ} {D P : Mat[M]}
    (hD : D ∈ hfDensitySet M N) (hP : P ∈ hfDensitySet M N) {s : ℝ} (hs : s ∈ Icc 0 1) :
    D + (s : ℂ) • (P - D) ∈ hfDensitySet M N := by
  have h0 : (0 : ℂ) ≤ (s : ℂ) := Complex.zero_le_real.mpr hs.1
  have h1 : (0 : ℂ) ≤ ((1 - s : ℝ) : ℂ) := Complex.zero_le_real.mpr (sub_nonneg.mpr hs.2)
  have he : D + (s : ℂ) • (P - D) = ((1 - s : ℝ) : ℂ) • D + (s : ℂ) • P := by
    push_cast; module
  have he' : 1 - (D + (s : ℂ) • (P - D)) =
      ((1 - s : ℝ) : ℂ) • (1 - D) + (s : ℂ) • (1 - P) := by push_cast; module
  refine ⟨he ▸ (hD.1.smul h1).add (hP.1.smul h0),
    he' ▸ (hD.2.1.smul h1).add (hP.2.1.smul h0), ?_⟩
  rw [trace_add, trace_smul, trace_sub, hP.2.2, hD.2.2, sub_self, smul_zero, add_zero]

variable (h : Mat[M]) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- The real Fock energy linear in its second density argument. -/
noncomputable def fockPairing (D Q : Mat[M]) : ℝ :=
  (∑ a, ∑ b, fockMat h V D a b * Q a b).re

private lemma continuous_fockPairing : Continuous (fun p : Mat[M] × Mat[M] => fockPairing h V p.1 p.2) := by
  unfold fockPairing fockMat
  simp only [Matrix.of_apply]
  fun_prop

private lemma fockPairing_sub (D P Q : Mat[M]) :
    fockPairing h V D (P - Q) = fockPairing h V D P - fockPairing h V D Q := by
  simp only [fockPairing, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

/-- An exact optimal damping step. The trial projector minimizes the linear Fock energy
over the full ensemble density set. The accepted density minimizes the actual energy
on the segment, including its endpoints. -/
def OptimalDampingStep (N : ℕ) (D D' : Mat[M]) : Prop :=
  ∃ P ∈ hfDensitySet M N, P * P = P ∧ IsMinOn (fockPairing h V D) (hfDensitySet M N) P ∧
    ∃ s ∈ Icc (0 : ℝ) 1, D' = D + (s : ℂ) • (P - D) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, hfEnergy h V D' ≤ hfEnergy h V (D + (t : ℂ) • (P - D))

/-- The linear problem admits a rank-`N` minimizing projector, and the closed segment
admits an energy minimizer. -/
theorem exists_optimalDampingStep {N : ℕ} {D : Mat[M]} (hD : D ∈ hfDensitySet M N) :
    ∃ D' ∈ hfDensitySet M N, OptimalDampingStep h V N D D' := by
  have hc : Continuous (fockPairing h V D) :=
    (continuous_fockPairing h V).comp (f := fun Q : Mat[M] => (D, Q)) (by fun_prop)
  obtain ⟨A, hA, hmin⟩ := (compact_hfDensitySet N).exists_isMinOn ⟨D, hD⟩ hc.continuousOn
  obtain ⟨P, hPh, hPP, htr, hlin⟩ := lieb_variational (fockMat h V D) 0 PosSemidef.zero
    hA.1 hA.2.1 hA.2.2
  have hPA : fockPairing h V D P ≤ fockPairing h V D A := by
    simpa [fockPairing, hfEnergy, pairForm] using hlin
  obtain ⟨hc₁, hc₂⟩ := one_sub_proj hPh hPP
  have hP : P ∈ hfDensitySet M N :=
    ⟨posSemidef_of_proj hPh hPP, posSemidef_of_proj hc₁ hc₂, htr⟩
  have hcseg : Continuous (fun s : ℝ => hfEnergy h V (D + (s : ℂ) • (P - D))) :=
    (continuous_hfEnergy h V).comp (f := fun s : ℝ => D + (s : ℂ) • (P - D)) (by fun_prop)
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hcseg.continuousOn
  exact ⟨_, segment_mem_hfDensitySet hD hP hs, P, hP, hPP,
    isMinOn_iff.mpr (fun Q hQ => hPA.trans (hmin hQ)), s, hs, rfl, isMinOn_iff.mp hsmin⟩

variable {h V} {N : ℕ} {D : ℕ → Mat[M]}

/-- The Hartree–Fock energy is nonincreasing along any optimal damping sequence. -/
theorem optimalDamping_energy_antitone (steps : ∀ k, OptimalDampingStep h V N (D k) (D (k + 1))) :
    Antitone (fun k => hfEnergy h V (D k)) := by
  apply antitone_nat_of_succ_le
  intro k
  obtain ⟨_, _, _, _, _, _, _, hmin⟩ := steps k
  simpa using hmin 0 (left_mem_Icc.mpr zero_le_one)

/-- All cluster points satisfy the ensemble Hartree–Fock variational inequality.
The assertion concerns accumulation points and allows several stationary densities. -/
theorem optimalDamping_cluster_stationary (h0 : D 0 ∈ hfDensitySet M N)
    (steps : ∀ k, OptimalDampingStep h V N (D k) (D (k + 1)))
    {A : Mat[M]} (hA : MapClusterPt A atTop D) :
    A ∈ hfDensitySet M N ∧ ∀ Q ∈ hfDensitySet M N, 0 ≤ fockPairing h V A (Q - A) := by
  have hmono := optimalDamping_energy_antitone steps
  choose P hP _ hmin s hs hnext hline using steps
  have hD (k : ℕ) : D k ∈ hfDensitySet M N := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [hnext k]; exact segment_mem_hfDensitySet ih (hP k) (hs k)
  obtain ⟨u, hu, hDu⟩ := hA.tendsto_subseq
  have hK := compact_hfDensitySet (M := M) N
  refine ⟨hK.isClosed.mem_of_tendsto hDu (.of_forall fun j => hD (u j)), ?_⟩
  obtain ⟨B, _, v, hv, hPv⟩ := hK.tendsto_subseq (fun j => hP (u j))
  let p := u ∘ v
  have hp := hu.tendsto_atTop.comp hv.tendsto_atTop
  have hd : Tendsto (D ∘ p) atTop (𝓝 A) := hDu.comp hv.tendsto_atTop
  have hb : Tendsto (P ∘ p) atTop (𝓝 B) := hPv
  let E := hfEnergy h V
  have hE := continuous_hfEnergy h V
  have hall : Tendsto (E ∘ D) atTop (𝓝 (E A)) :=
    (tendsto_iff_tendsto_subseq_of_antitone hmono hp).mpr
      (hE.continuousAt.tendsto.comp hd)
  have hsucc : Tendsto (fun j => E (D (p j + 1))) atTop (𝓝 (E A)) :=
    hall.comp ((tendsto_add_atTop_nat 1).comp hp)
  have stationary : 0 ≤ fockPairing h V A (B - A) := by
    apply nonneg_of_forall_lin_quad (c := (pairForm V (B - A) (B - A)).re)
    intro t ht ht'
    have hseg := hE.continuousAt.tendsto.comp (hd.add (tendsto_const_nhds.smul (hb.sub hd)) :
      Tendsto (fun j => D (p j) + (t : ℂ) • (P (p j) - D (p j))) atTop
        (𝓝 (A + (t : ℂ) • (B - A))))
    have hle : E A ≤ E (A + (t : ℂ) • (B - A)) :=
      le_of_tendsto_of_tendsto' hsucc hseg fun j => hline (p j) t ⟨ht.le, ht'⟩
    change hfEnergy h V A ≤ hfEnergy h V _ at hle
    rw [hfEnergy_add_smul_fock] at hle
    unfold fockPairing
    linarith
  intro Q hQ
  have pairB := hd.prodMk_nhds hb
  have constQ : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q) := tendsto_const_nhds
  have pairQ := hd.prodMk_nhds constQ
  have limB := ((continuous_fockPairing h V).tendsto (A, B)).comp pairB
  have limQ := ((continuous_fockPairing h V).tendsto (A, Q)).comp pairQ
  have hBQ : fockPairing h V A B ≤ fockPairing h V A Q :=
    le_of_tendsto_of_tendsto' limB limQ fun j => isMinOn_iff.mp (hmin (p j)) Q hQ
  rw [fockPairing_sub] at stationary ⊢
  linarith

end QM.ManyBody
