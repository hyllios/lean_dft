/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Reconstruction.Analytic
import QM.Schrodinger.Kato.Steiner

/-!
# A patch of constancy from one common molecular eigenvector

## Main results

* `Ground.patch` uses continuity and normalization to vary one electron.
  It needs no unique continuation theorem for the wavefunction.
-/

noncomputable section

namespace DFT.Continuum.Coulomb.Reconstruction

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Set Filter Topology

variable {N K J : ℕ} {R : Fin K → Kato.R3} {Z : Fin K → ℝ}
  {S : Fin J → Kato.R3} {W : Fin J → ℝ} {u : MolecularTrial N} {ρ : Kato.R3 → ℝ}

private lemma avoid {T : Set Kato.R3} (hT : T.Finite) (i : Fin N) :
    ∀ᵐ x : Space (N * 3), pos i x ∉ T := by
  have hh : ∀ᵐ r : Kato.R3, r ∉ T := by
    rw [ae_iff]
    simpa using hT.measure_zero volume
  have hm := measurePreserving_embedPos i
  rw [← hm.map_eq]
  refine (ae_map_iff hm.measurable.aemeasurable
    (hT.isClosed.isOpen_compl.measurableSet.preimage (posCLM i).continuous.measurable)).mpr ?_
  simpa only [posCLM_apply, pos_embedPos_self, Measure.volume_eq_prod,
    mem_compl_iff] using
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (OtherSpace i)))).ae hh

private lemma representative (hN : 1 ≤ N) (hr : Function.Injective R) (h : Ground u R Z) :
    ∃ v : Space (N * 3) → ℂ, Continuous v ∧ u.state.val =ᵐ[volume] v := by
  obtain ⟨v, hv, he, _⟩ := (molecule N R Z).steiner_cusp R Z hN rfl rfl hr
    (u.operatorVector R Z).property h.full
  exact ⟨v, hv, he⟩

private lemma open_patch (hN : 1 ≤ N) (hr : Function.Injective R)
    (h : Ground u R Z) (g : Ground u S W) :
    ∃ x : Space (N * 3), (∀ i, pos i x ∉ range R ∪ range S) ∧
      ∀ᶠ y in 𝓝 x, ∑ i, difference R Z S W (pos i y) =
        fermionicEnergy R Z N - fermionicEnergy S W N := by
  obtain ⟨v, hv, he⟩ := representative hN hr h
  let T := range R ∪ range S
  have hT : T.Finite := (finite_range R).union (finite_range S)
  let A := {x : Space (N * 3) | v x ≠ 0 ∧ ∀ i, pos i x ∉ T}
  have ho : IsOpen A := by
    change IsOpen ({x | v x ≠ 0} ∩ {x | ∀ i, pos i x ∉ T})
    refine (isOpen_ne_fun hv continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      hT.isClosed.isOpen_compl.preimage (posCLM i).continuous
  have ha : A.Nonempty := by
    by_contra hn
    have hz : u.state.val = 0 := by
      apply Lp.ext
      filter_upwards [he, ae_all_iff.mpr (avoid hT), Lp.coeFn_zero (E := ℂ)
        (p := 2) (μ := (volume : Measure (Space (N * 3))))] with x hx hx' h0
      rw [hx, h0]
      exact of_not_not fun hne ↦ hn ⟨x, hne, hx'⟩
    have hn' : ‖u.state.val‖ = 1 := u.normalized
    simp [hz] at hn'
  let F := fun x : Space (N * 3) ↦ ∑ i : Fin N, difference R Z S W (pos i x)
  let c := fermionicEnergy R Z N - fermionicEnergy S W N
  have hf : F =ᵐ[volume.restrict A] fun _ ↦ c := by
    rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
    filter_upwards [h.cancel g, he] with x hx hvx
    exact fun hA ↦ hx (hvx.symm ▸ hA.1)
  have hc : ContinuousOn F A := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt F
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hi := hx.2 i
    exact (((analytic_nuclear (fun h ↦ hi (Or.inl h)) Z).continuousAt.sub
      (analytic_nuclear (fun h ↦ hi (Or.inr h)) W).continuousAt).comp
        (posCLM i).continuous.continuousAt)
  have eq := Measure.eqOn_of_ae_eq hf hc continuousOn_const (by
    rw [ho.interior_eq]
    exact subset_closure)
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, hx.2, eventually_of_mem (ho.mem_nhds hx) fun _ hy ↦ eq hy⟩

theorem Ground.patch (h : Ground u R Z) (hN : 1 ≤ N) (hr : Function.Injective R)
    (g : Ground u S W) :
    ∃ (x : Kato.R3) (c : ℝ), x ∉ range R ∪ range S ∧
      ∀ᶠ y in 𝓝 x, difference R Z S W y = c := by
  obtain ⟨x, hx, he⟩ := open_patch hN hr h g
  let i : Fin N := ⟨0, hN⟩
  let a := fun r ↦ embedPos i r (otherProj i x)
  have hc : Continuous a :=
    (continuous_posAdj i).add (continuous_const (y := otherAdj i (otherProj i x)))
  have ht : Tendsto a (𝓝 (pos i x)) (𝓝 x) := by
    simpa only [a, embedPos_pos_otherProj] using hc.tendsto (pos i x)
  refine ⟨pos i x, difference R Z S W (pos i x), hx i, ?_⟩
  filter_upwards [ht.eventually he] with y hy
  have heq := hy.trans he.self_of_nhds.symm
  let f := fun (j : Fin N) r ↦ difference R Z S W (pos j r)
  have hsum : ∑ j ∈ Finset.univ.erase i, f j (a y) = ∑ j ∈ Finset.univ.erase i, f j x := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := (Finset.mem_erase.mp hj).1
    have hp : pos j (a y) = pos j (a (pos i x)) := by
      ext l
      unfold a
      rw [pos_embedPos_of_ne hj', pos_embedPos_of_ne hj']
    simpa only [a, embedPos_pos_otherProj] using congrArg (difference R Z S W) hp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ difference R Z S W (pos j x)) (Finset.mem_univ i)] at heq
  change f i (a y) + (∑ j ∈ Finset.univ.erase i, f j (a y)) =
    f i x + (∑ j ∈ Finset.univ.erase i, f j x) at heq
  rw [hsum] at heq
  simpa only [f, a, pos_embedPos_self] using add_right_cancel heq

end DFT.Continuum.Coulomb.Reconstruction
