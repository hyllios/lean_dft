/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingEnsemble

/-!
# Thermal representation of the paired-site data

## Main results

* `thermal_exists` represents the fixed ground-state data at any positive
  temperature with arbitrary prescribed hopping.
* `thermal_cooling` gives the exact inverse-temperature scaling at zero hopping.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite DFT.Scope Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- All the source fields with the internal operator held fixed. -/
def reference (T : FockOp 4) (hT : T.IsHermitian) (v : Source → ℝ) :=
  (scScope T hT).ham v

lemma matches_iff (T : FockOp 4) (hT : T.IsHermitian) (β : ℝ) (v : Source → ℝ) :
    Matches (gibbs (reference T hT v) β) ↔
      (scScope T hT).thermal β v = (scScope T hT).dens witness :=
  (data_iff T hT ⟨(gibbs_posDef ((scScope T hT).isHermitian_ham v) β).posSemidef,
    trace_gibbs ((scScope T hT).isHermitian_ham v) β⟩).symm

/-- Even the zero-temperature interacting data have a positive-temperature
quadratic representative for every prescribed one-body hopping. -/
theorem thermal_exists (T : FockOp 4) (hT : T.IsHermitian) {β : ℝ} (hb : 0 < β) :
    ∃ v, Matches (gibbs (reference T hT v) β) := by
  obtain ⟨v, hv⟩ := ((scScope T hT).thermal_iff_full_rank hb).mpr
    ⟨_, full_rank_witness.2.1, full_rank_witness.1, rfl⟩
  exact ⟨v, (matches_iff T hT β v).mpr hv⟩

/-- Every representation of these data has the same Hamiltonian up to a scalar. -/
theorem reference_unique (T : FockOp 4) (hT : T.IsHermitian) {β : ℝ} (hb : 0 < β)
    {v w : Source → ℝ} (hv : Matches (gibbs (reference T hT v) β))
    (hw : Matches (gibbs (reference T hT w) β)) :
    ∃ c : ℝ, reference T hT v - reference T hT w = (c : ℂ) • (1 : FockOp 4) :=
  (scScope T hT).thermal_unique hb
    (((matches_iff T hT β v).mp hv).trans ((matches_iff T hT β w).mp hw).symm)

/-- The zero-hopping reference includes only site and pair fields. -/
def sources := reference 0 isHermitian_zero

/-- The state stays fixed all along this cooling path. Every representing
Hamiltonian has the same inverse-temperature scaling up to a scalar shift. -/
theorem thermal_cooling :
    ∃ v : Source → ℝ, Tendsto (fun β : ℝ => β⁻¹ • v) atTop (𝓝 0) ∧
      ∀ β : ℝ, 0 < β →
      gibbs (sources (β⁻¹ • v)) β = gibbs (sources v) 1 ∧
      Matches (gibbs (sources (β⁻¹ • v)) β) ∧
      ∀ w, Matches (gibbs (sources w) β) →
        ∃ c : ℝ, sources w - β⁻¹ • sources v = (c : ℂ) • (1 : FockOp 4) := by
  let S := scScope 0 isHermitian_zero
  have hx := S.mem_intrinsicInterior_of_posDef full_rank_witness.1 full_rank_witness.2.1
  obtain ⟨v, hv⟩ := S.thermal_scaling rfl hx
  refine ⟨v, ?_, fun β hb => ?_⟩
  · simpa using (tendsto_inv_atTop_zero.smul (tendsto_const_nhds (x := v)) :
      Tendsto (fun β : ℝ => β⁻¹ • v) atTop (𝓝 ((0 : ℝ) • v)))
  · obtain ⟨hg, hm, hu⟩ := hv β hb
    exact ⟨hg, (matches_iff _ _ _ _).mpr hm, fun w hw => hu w ((matches_iff _ _ _ _).mp hw)⟩

-- Entropy contributes at most log(dim)/β to the internal energy excess.
lemma gibbs_bound {d m : Type*} [Fintype d] [Nonempty d] [DecidableEq d] [Fintype m]
    (S : Scope ℂ d m) (v : m → ℝ) {β : ℝ} (hb : 0 < β) :
    trv (S.ham v) (gibbs (S.ham v) β) ≤
      S.E v + β⁻¹ * Real.log (Fintype.card d) := by
  obtain ⟨ψ, hp, he⟩ := S.exists_isGS v
  have hs := pure_mem_densMats hp
  let τ : MState d := {
    M := ⟨_, hs.1.isHermitian.isSelfAdjoint⟩
    nonneg := HermitianMat.zero_le_iff.mpr hs.1
    tr := by
      refine (HermitianMat.trace_eq_re_trace
        (⟨_, hs.1.isHermitian.isSelfAdjoint⟩ : HermitianMat d ℂ)).trans ?_
      change (vecMulVec ψ (star ψ)).trace.re = 1
      rw [hs.2, Complex.one_re] }
  have hf := freeEnergy_le (S.isHermitian_ham v) hb τ
  change _ ≤ trv (S.ham v) (vecMulVec ψ (star ψ)) - _ at hf
  rw [trv_pure, he] at hf
  have hg := freeEnergy_gibbsState (S.isHermitian_ham v) hb
  rw [gibbsState_mat] at hg
  have hu := Sᵥₙ_le_log_d (gibbsState (S.isHermitian_ham v) β)
  rw [Finset.card_univ] at hu
  change (gibbs (S.ham v) β * S.ham v).trace.re ≤ _
  linarith [mul_le_mul_of_nonneg_left hu (inv_pos.mpr hb).le,
    mul_nonneg (inv_pos.mpr hb).le (Sᵥₙ_nonneg τ)]

private lemma scalar_gibbs (c β : ℝ) :
    gibbs ((c : ℂ) • (1 : FockOp 4)) β = (16 : ℂ)⁻¹ • (1 : FockOp 4) := by
  have he : (c : ℂ) • (1 : FockOp 4) = algebraMap ℝ (FockOp 4) c := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [he, gibbs, partitionFn, boltzmann, cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, trace_smul, smul_eq_mul, smul_smul]
  congr 1
  generalize ha : Real.exp (-β * c) = z
  have hn : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha ▸ (Real.exp_pos _).ne')
  norm_num [trace_one, Fintype.card_finset]
  field_simp

/-- Fixed fields cannot even converge to the target upon cooling. -/
theorem no_fixed_cooling (v : Source → ℝ) :
    ¬ Tendsto (fun β => (scScope 0 isHermitian_zero).thermal β v) atTop
      (𝓝 ((scScope 0 isHermitian_zero).dens witness)) := by
  let S := scScope 0 isHermitian_zero
  have energy (σ : FockOp 4) : trv (S.ham v) σ = S.dens σ ⬝ᵥ v := by
    rw [S.trv_ham, show S.H0 = 0 from rfl]
    simp [trv]
  intro ht
  have hw : S.IsEnsGS v witness := by
    refine ⟨full_rank_witness.2.1, le_antisymm ?_ (S.E_le_trv _ full_rank_witness.2.1)⟩
    rw [energy]
    have hu : Tendsto (fun β : ℝ => S.E v + β⁻¹ * Real.log (16 : ℝ)) atTop (𝓝 (S.E v)) := by
      simpa using (tendsto_const_nhds (x := S.E v)).add
        (tendsto_inv_atTop_zero.mul_const (Real.log (16 : ℝ)))
    have ht' := (show Continuous (fun x => x ⬝ᵥ v) from
      continuous_id.dotProduct continuous_const).continuousAt.tendsto.comp ht
    apply le_of_tendsto_of_tendsto ht' hu
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
    have h := gibbs_bound S v hb
    rw [energy] at h
    change S.dens (gibbs (S.ham v) β) ⬝ᵥ v ≤ _
    simpa [Fintype.card_finset] using h
  obtain ⟨c, hc⟩ := zero_hopping_scalar hw full_rank_witness.2.2
  let G := (16 : ℂ)⁻¹ • (1 : FockOp 4)
  have he : (fun β => S.thermal β v) = fun _ => S.dens G := by
    funext β
    unfold thermal
    rw [show S.ham v = _ from hc, scalar_gibbs]
  rw [show (fun β => (scScope 0 isHermitian_zero).thermal β v) = _ from he] at ht
  have heq : S.dens G = S.dens witness := tendsto_nhds_unique tendsto_const_nhds ht
  have hm : Matches (gibbs (reference 0 isHermitian_zero v) 1) :=
    (matches_iff _ _ _ _).mpr ((congrFun he 1).trans heq)
  rw [reference, hc, scalar_gibbs] at hm
  have hp := congrFun (congrFun hm.2.2 1) 0
  rw [anomalous_density] at hp
  change (G * (ann (1 : Fin 4) * ann 0)).trace = _ at hp
  unfold G at hp
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_pair, smul_zero] at hp
  norm_num [Pairing.onsite] at hp

end

end DFT.Lattice.Bridge.PairedSites
