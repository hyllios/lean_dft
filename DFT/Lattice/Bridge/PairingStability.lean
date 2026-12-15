/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingEnsemble
import QM.Finite.HellmannFeynman

/-!
# Stability of the two-site obstruction under hopping

## Main results

* `simple_branch` follows the lowest eigenvector on the full Fock space.
* `hopping_stability` gives the simultaneous obstruction and ensemble
  and thermal representations for the moving ground-state data.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite DFT.Scope Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- Spin-preserving hopping with amplitude minus one. -/
def hop : FockOp 4 :=
  let L := cre 0 * ann 2 + cre 1 * ann 3;
  -(L + Lᴴ)

lemma hop_hermitian : hop.IsHermitian := by
  simp only [hop, IsHermitian, conjTranspose_neg, conjTranspose_add, conjTranspose_conjTranspose]
  rw [add_comm]

lemma hopping_hermitian (t : ℝ) : (t • hop).IsHermitian :=
  hop_hermitian.smul (by simp [IsSelfAdjoint])

section
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A normalized eigenvector spanning the bottom eigenspace. -/
def SimpleBottom (H : Matrix d d ℂ) (e : ℝ) (u : EuclideanSpace ℂ d) : Prop :=
  ‖u‖ = 1 ∧ H *ᵥ u.ofLp = e • u.ofLp ∧ (H - e • (1 : Matrix d d ℂ)).PosSemidef ∧
  ∀ x : d → ℂ, H *ᵥ x = e • x → ∃ c : ℂ, x = c • u.ofLp

private lemma clm_eigen (H : Matrix d d ℂ) (a : ℝ) (x : EuclideanSpace ℂ d) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)) H x = (a : ℂ) • x ↔ H *ᵥ x.ofLp = a • x.ofLp := by
  rw [← WithLp.toLp_ofLp 2 x, toEuclideanCLM_toLp, Complex.coe_smul, ← WithLp.toLp_smul]
  exact (WithLp.toLp_injective 2).eq_iff

private lemma isolated_bottom {H : Matrix d d ℂ} {e g : ℝ} (hH : H.IsHermitian)
    (_hg : 0 < g) (hp : ((g / 2) • (1 : Matrix d d ℂ) + (H - e • 1)).PosDef)
    (iso : ∀ (r : ℝ) (x : EuclideanSpace ℂ d), x ≠ 0 →
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)) H x = (r : ℂ) • x → |r - e| < g → r = e) :
    (H - e • (1 : Matrix d d ℂ)).PosSemidef := by
  let M := H - e • (1 : Matrix d d ℂ)
  have hm : M.IsHermitian := hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  apply hm.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let u := hm.eigenvectorBasis i
  let a := hm.eigenvalues i
  have he : M *ᵥ u.ofLp = a • u.ofLp := hm.mulVec_eigenvectorBasis i
  have hu : ‖u‖ = 1 := hm.eigenvectorBasis.orthonormal.norm_eq_one i
  have hq := hp.posSemidef.dotProduct_mulVec_nonneg u.ofLp
  change 0 ≤ star u.ofLp ⬝ᵥ (((g / 2) • (1 : Matrix d d ℂ) + M) *ᵥ u.ofLp) at hq
  rw [add_mulVec, he, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_comm (star _), ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_one_of_norm_eq_one hu] at hq
  have hlo : 0 ≤ g / 2 + a := by
    simpa [Complex.real_smul, Complex.nonneg_iff] using hq
  change 0 ≤ a
  by_contra! h
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ht := iso (a + e) u hne (by
    rw [clm_eigen, add_smul]
    unfold M at he
    rw [sub_mulVec, smul_mulVec, one_mulVec] at he
    exact sub_eq_iff_eq_add.mp he) (by rw [abs_lt]; constructor <;> linarith)
  linarith

private lemma continue_bottom {H T : Matrix d d ℂ} {e : ℝ} {u : EuclideanSpace ℂ d}
    (hu : SimpleBottom H e u) (hT : T.IsHermitian) :
    ∃ (E : ℝ → ℝ) (ψ : ℝ → EuclideanSpace ℂ d), ψ 0 = u ∧ ContinuousAt ψ 0 ∧
      ∀ᶠ t in 𝓝 0, SimpleBottom (H + t • T) (E t) (ψ t) := by
  let op := Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)
  let A (t : ℝ) := op (H + t • T)
  have heq : A = fun t => op H + t • op T := by
    funext t
    unfold A
    rw [map_add, ← Complex.coe_smul, map_smul]
    rfl
  have ha : AnalyticAt ℝ A 0 := by
    rw [heq]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have herm (t : ℝ) : (H + t • T).IsHermitian := by
    have hh := hu.2.2.1.isHermitian.add
      (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint e))
    rw [sub_add_cancel] at hh
    exact hh.add (hT.smul (by simp [IsSelfAdjoint]))
  have hsa : ∀ᶠ t in 𝓝 (0 : ℝ), IsSelfAdjoint (A t) :=
    Eventually.of_forall fun t => (herm t).isSelfAdjoint.map op
  have h0 : A 0 = op H := by simp [A]
  have hev : A 0 u = (e : ℂ) • u := by rw [h0]; exact (clm_eigen _ _ _).mpr hu.2.1
  have hs : ∀ x, A 0 x = (e : ℂ) • x → ∃ z : ℂ, x = z • u := by
    rw [h0]
    intro x hx
    obtain ⟨z, hz⟩ := hu.2.2.2 _ ((clm_eigen _ _ _).mp hx)
    exact ⟨z, WithLp.ofLp_injective 2 hz⟩
  obtain ⟨E, ψ, hE, hψ, g, hg, h⟩ := analytic_eigenpair_of_simple ha hsa hu.1 hev hs
  have hcont := h.self_of_nhds.1.continuousAt
  refine ⟨E, ψ, hψ, h.self_of_nhds.2.1.continuousAt, ?_⟩
  let M (t : ℝ) := (g / 2) • (1 : Matrix d d ℂ) + (H + t • T - E t • 1)
  have hpd : (M 0).PosDef := by
    simp only [M, hE, zero_smul, add_zero]
    exact (PosDef.one.smul (half_pos hg)).add_posSemidef hu.2.2.1
  have hM : ContinuousAt M 0 := by unfold M; fun_prop
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).IsHermitian :=
    Eventually.of_forall fun t =>
      (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (g / 2))).add
        ((herm t).sub (isHermitian_one.smul (by simp [IsSelfAdjoint] : IsSelfAdjoint (E t))))
  filter_upwards [h, eventually_posDef hpd hM hh] with t ht ht'
  obtain ⟨_, _, hunit, hvec, _, hi⟩ := ht
  refine ⟨hunit, (clm_eigen _ _ _).mp hvec, isolated_bottom (herm t) hg ht'
    (fun r x hx hy hz => (hi r x hx hy hz).1), ?_⟩
  intro x hx
  by_cases hn : WithLp.toLp 2 x = 0
  · exact ⟨0, by simpa using congrArg WithLp.ofLp hn⟩
  obtain ⟨c, hc⟩ := (hi (E t) _ hn ((clm_eigen _ _ _).mpr hx) (by simpa using hg)).2
  exact ⟨c, congrArg WithLp.ofLp hc⟩

end

/-- The perturbed vector is a ground state on all sixteen configurations. -/
theorem simple_branch :
    ∃ (E : ℝ → ℝ) (ψ : ℝ → Fock 4), ψ 0 = ground ∧ ContinuousAt ψ 0 ∧
      ∀ᶠ t in 𝓝 0, SimpleBottom (K + t • hop) (E t) (ψ t) := by
  apply continue_bottom (e := -5) _ hop_hermitian
  refine ⟨ground_unit, ?_, ?_, ?_⟩
  · simpa only [← Complex.coe_smul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      using ground_energy.2.1
  · rw [neg_smul, sub_neg_eq_add, ← Complex.coe_smul, Complex.ofReal_ofNat]
    exact ground_energy.2.2
  · intro x hx
    apply (ground_unique x).mp
    simpa only [← Complex.coe_smul, Complex.ofReal_neg, Complex.ofReal_ofNat] using hx

private abbrev Block := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Doubled := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ

private def projections : Set Doubled :=
  {G | G.IsHermitian ∧ G * G = G ∧ G = nambuMatrix G.toBlocks₁₁ G.toBlocks₂₁}

private def measured (G : Doubled) : ℂ × ℂ × Block :=
  (G.toBlocks₁₁ 0 0 + G.toBlocks₁₁ 1 1, G.toBlocks₁₁ 2 2 + G.toBlocks₁₁ 3 3, G.toBlocks₂₁)

private lemma compact_data : IsCompact (measured '' projections) := by
  have hn : Continuous (fun G : Doubled => G.toBlocks₁₁) :=
    continuous_id.matrix_submatrix _ _
  have ha : Continuous (fun G : Doubled => G.toBlocks₂₁) :=
    continuous_id.matrix_submatrix _ _
  have hd : Continuous (fun G : Doubled => nambuMatrix G.toBlocks₁₁ G.toBlocks₂₁) :=
    hn.matrix_fromBlocks ha.matrix_conjTranspose ha (continuous_const.sub hn.matrix_transpose)
  have hc : IsClosed projections :=
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
      ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_eq continuous_id hd))
  have hs : projections ⊆ Metric.closedBall (0 : Doubled) 1 := by
    rintro G ⟨hg, hp, _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := CStarRing.norm_star_mul_self (x := G)
    rw [show star G = G from hg.eq, hp] at h
    nlinarith
  refine ((isCompact_closedBall _ _).of_isClosed_subset hc hs).image ?_
  exact ((hn.matrix_elem 0 0).add (hn.matrix_elem 1 1)).prodMk
    (((hn.matrix_elem 2 2).add (hn.matrix_elem 3 3)).prodMk ha)

private def data (Ψ : Fock 4) := (siteA Ψ, siteB Ψ, pairingMatrix (fockDensity Ψ))

private lemma cont_fock : Continuous (fun Ψ : Fock 4 => fockDensity Ψ) := by
  apply continuous_matrix
  intro i j
  simp only [fockDensity, vecMulVec_apply, Pi.star_apply]
  fun_prop

private lemma cont_data : Continuous data := by
  have hk : Continuous (fun Ψ : Fock 4 => pairingMatrix (fockDensity Ψ)) := by
    apply continuous_matrix
    intro i j
    exact (cont_fock.mul (continuous_const (y := ann i * ann j))).matrix_trace
  have hn (i : Fin 4) : Continuous (fun Ψ : Fock 4 => rdm1 Ψ i i) :=
    continuous_id.inner ((creOp i).continuous.comp (annOp i).continuous)
  exact ((hn 0).add (hn 1)).prodMk (((hn 2).add (hn 3)).prodMk hk)

/-- All Hermitian normal completions are excluded, including spin coherences. -/
def Obstructed (u : Fock 4) : Prop :=
  ∀ γ : Block, γ.IsHermitian → γ 0 0 + γ 1 1 = siteA u → γ 2 2 + γ 3 3 = siteB u →
    let G := nambuMatrix γ (pairingMatrix (fockDensity u))
    G * G ≠ G

private lemma nearby_obstructed : ∀ᶠ u in 𝓝 ground, Obstructed u := by
  have hx : data ground ∉ measured '' projections := by
    rintro ⟨G, ⟨hG, hi, he⟩, hm⟩
    have ha := congrArg Prod.fst hm
    have hb := congrArg (fun z => z.2.1) hm
    have hp : G.toBlocks₂₁ = pairingMatrix (fockDensity ground) :=
      congrArg (fun z => z.2.2) hm
    rw [hp] at he
    have h := no_completion G.toBlocks₁₁ (hG.submatrix Sum.inl) ha hb
    dsimp only at h
    rw [← he] at h
    exact h hi
  have hn := cont_data.continuousAt.eventually (compact_data.isClosed.isOpen_compl.mem_nhds hx)
  filter_upwards [hn] with u hu
  intro γ hγ ha hb
  dsimp only
  intro he
  let G := nambuMatrix γ (pairingMatrix (fockDensity u))
  have hg : G.IsHermitian := hγ.fromBlocks (conjTranspose_conjTranspose _)
    (isHermitian_one.sub hγ.transpose)
  exact hu ⟨G, ⟨hg, he, rfl⟩, Prod.ext ha (Prod.ext hb rfl)⟩

theorem Obstructed.no_vacuum {u : Fock 4} (h : Obstructed u) (Ψ : Fock 4) (U : Doubled)
    (ha : siteA Ψ = siteA u) (hb : siteB Ψ = siteB u)
    (hα : pairingMatrix (fockDensity Ψ) = pairingMatrix (fockDensity u)) :
    ¬ IsBogoliubovVacuum Ψ U := by
  intro hv
  have hp := hv.projector
  rw [generalizedRDM_blocks hv.unit, hα] at hp
  exact h (rdm1 Ψ) (rdm1_isHermitian Ψ) ha hb hp

/-- Perturb the positive definite witness by the change of ground projector. -/
def movedWitness (u : Fock 4) := witness + fockDensity u - fockDensity ground

private lemma nearby_positive : ∀ᶠ u in 𝓝 ground, (movedWitness u).PosDef := by
  have hc : Continuous movedWitness := (continuous_const.add cont_fock).sub continuous_const
  have hh (u : Fock 4) := (posSemidef_vecMulVec_self_star u.ofLp).isHermitian
  have h0 : movedWitness ground = witness := add_sub_cancel_right _ _
  apply eventually_posDef full_rank_witness.1
  · exact h0 ▸ hc.continuousAt (x := ground)
  · exact Eventually.of_forall fun u =>
      (full_rank_witness.1.isHermitian.add (hh u)).sub (hh ground)

lemma pure_state {u : Fock 4} (hu : ‖u‖ = 1) : fockDensity u ∈ densMats :=
  ⟨posSemidef_vecMulVec_self_star _, trace_fockDensity hu⟩

lemma site_traces {u : Fock 4} (hu : ‖u‖ = 1) :
    (trv countA (fockDensity u) : ℂ) = siteA u ∧
    (trv countB (fockDensity u) : ℂ) = siteB u := by
  have hn (i : Fin 4) : (fockDensity u * num i).trace = rdm1 u i i := by
    have h := congrFun (congrFun (generalizedRDM_blocks hu) (.inl i)) (.inl i)
    simpa [generalizedRDM, doubledField, num, ann, nambuMatrix] using h
  simp only [trv, countA, countB, Matrix.mul_add, trace_add, hn, siteA, siteB]
  have hr (i j : Fin 4) :
      (((rdm1 u i i + rdm1 u j j).re : ℝ) : ℂ) = rdm1 u i i + rdm1 u j j := by
    apply Complex.conj_eq_iff_re.mp
    change star (rdm1 u i i + rdm1 u j j) = _
    rw [star_add, (rdm1_isHermitian u).apply i i, (rdm1_isHermitian u).apply j j]
  exact ⟨hr 0 1, hr 2 3⟩

private lemma ground_matches : Matches (fockDensity ground) := by
  obtain ⟨ha, hb⟩ := site_traces ground_unit
  simp [Matches, ← ha, ← hb]

private lemma witness_data (T : FockOp 4) (hT : T.IsHermitian) (u : Fock 4) :
    (scScope T hT).dens (movedWitness u) = (scScope T hT).dens (fockDensity u) := by
  let S := scScope T hT
  have he := (data_iff T hT (pure_state ground_unit)).mpr ground_matches
  have hd := S.dens_add (movedWitness u) (fockDensity ground)
  rw [show movedWitness u + fockDensity ground = _ from sub_add_cancel _ _, S.dens_add] at hd
  rw [show S.dens (fockDensity ground) = S.dens witness from he, add_comm (S.dens witness)] at hd
  exact (add_right_cancel hd).symm

/-- The measured data of a nearby vector are accessible in both ensembles.
The hopping in the reference may be prescribed independently. -/
theorem nearby_representable :
    ∀ᶠ u in 𝓝 ground, ‖u‖ = 1 →
      (movedWitness u).PosDef ∧ movedWitness u ∈ densMats ∧
      ∀ (T : FockOp 4) (hT : T.IsHermitian),
        let S := scScope T hT
        S.dens (movedWitness u) = S.dens (fockDensity u) ∧
        (∃ v Γ, S.IsEnsGS v Γ ∧ S.dens Γ = S.dens (fockDensity u)) ∧
        ∀ β : ℝ, 0 < β → ∃ v, S.thermal β v = S.dens (fockDensity u) ∧
          ∀ w, S.thermal β w = S.dens (fockDensity u) →
            ∃ c : ℝ, S.ham w - S.ham v = (c : ℂ) • (1 : FockOp 4) := by
  filter_upwards [nearby_positive] with u hu
  intro hn
  have hs : movedWitness u ∈ densMats := by
    refine ⟨hu.posSemidef, ?_⟩
    rw [movedWitness, trace_sub, trace_add, full_rank_witness.2.1.2,
      (pure_state hn).2, (pure_state ground_unit).2, add_sub_cancel_right]
  refine ⟨hu, hs, fun T hT => ?_⟩
  let S := scScope T hT
  have he := witness_data T hT u
  have hx := S.mem_intrinsicInterior_of_posDef hu hs
  obtain ⟨v, Γ, hv, hg, _⟩ := S.ensemble_vrep hx
  refine ⟨he, ⟨v, Γ, hv, hg.trans he⟩, fun β hb => ?_⟩
  obtain ⟨w, hw⟩ := (S.thermal_iff_full_rank hb).mpr ⟨_, hs, hu, he⟩
  exact ⟨w, hw, fun w' hw' => S.thermal_unique hb (hw'.trans hw.symm)⟩

/-- On one interval around zero the interacting ground state remains simple.
No projector completion exists, but an ensemble and a thermal state at each
positive temperature realize the new data with exactly the same hopping. -/
theorem hopping_stability :
    ∃ (E : ℝ → ℝ) (ψ : ℝ → Fock 4), ψ 0 = ground ∧ ContinuousAt ψ 0 ∧
      ∀ᶠ t in 𝓝 0, SimpleBottom (K + t • hop) (E t) (ψ t) ∧ Obstructed (ψ t) ∧
        (movedWitness (ψ t)).PosDef ∧ movedWitness (ψ t) ∈ densMats ∧
        let S := scScope (t • hop) (hopping_hermitian t)
        let x := S.dens (fockDensity (ψ t))
        S.dens (movedWitness (ψ t)) = x ∧
        (∃ v Γ, S.IsEnsGS v Γ ∧ S.dens Γ = x) ∧
        ∀ β : ℝ, 0 < β → ∃ v, S.thermal β v = x ∧
          ∀ w, S.thermal β w = x → ∃ c : ℝ, S.ham w - S.ham v = (c : ℂ) • (1 : FockOp 4) := by
  obtain ⟨E, ψ, h0, hc, hb⟩ := simple_branch
  refine ⟨E, ψ, h0, hc, ?_⟩
  have ht : Tendsto ψ (𝓝 0) (𝓝 ground) := h0 ▸ hc.tendsto
  filter_upwards [hb, ht.eventually nearby_obstructed, ht.eventually nearby_representable]
    with t hg ho hr
  obtain ⟨hp, hs, he⟩ := hr hg.1
  exact ⟨hg, ho, hp, hs, he _ (hopping_hermitian t)⟩

end

end DFT.Lattice.Bridge.PairedSites
