/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingDegeneracy
import DFT.Lattice.Bridge.PairingThermal

/-!
# Closing of the auxiliary gap at fixed superconducting data

## Main results

* `Obstructed.gap_bound` bounds the first spacing of any matching quadratic
  reference by a target-dependent constant times the temperature.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite DFT.Scope Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

private abbrev Op := FockOp 4
private abbrev X := Fock 4 × Op

private lemma test_zero {L : Op} (hL : L.IsHermitian) :
    (scScope L hL).ham 0 = L := by
  simp [ham, pot, scScope]

private lemma nonneg {L Γ : Op} (hp : L.PosSemidef) (hg : Γ ∈ densMats) :
    0 ≤ trv L Γ := by
  let S := scScope L hp.isHermitian
  have he : S.ham 0 = L := test_zero _
  rw [← he]
  apply le_trans _ (S.E_le_trv 0 hg)
  obtain ⟨ψ, _, hψ⟩ := S.exists_isGS 0
  rw [← hψ, he]
  exact hp.re_dotProduct_nonneg ψ

private lemma complement {ψ : Fock 4} (hu : ‖ψ‖ = 1) :
    SimpleBottom (1 - fockDensity ψ) 0 ψ := by
  let P := fockDensity ψ
  have hn : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_one_of_norm_eq_one hu]
  have hh : P.IsHermitian := (pure_state hu).1.isHermitian
  have hi : P * P = P := by
    unfold P fockDensity
    rw [vecMulVec_mul_vecMulVec, hn, one_smul]
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [sub_mulVec, one_mulVec, fockDensity, vecMulVec_mulVec, hn, MulOpposite.op_one,
      one_smul, sub_self, zero_smul]
  · rw [zero_smul, sub_zero]
    have h := posSemidef_conjTranspose_mul_self (1 - P)
    rw [conjTranspose_sub, conjTranspose_one, hh.eq, Matrix.sub_mul, Matrix.mul_sub P,
      Matrix.one_mul, Matrix.mul_one, hi, sub_self, sub_zero] at h
    exact h
  · intro x hx
    rw [sub_mulVec, one_mulVec, zero_smul, sub_eq_zero, fockDensity,
      vecMulVec_mulVec] at hx
    refine ⟨star ψ.ofLp ⬝ᵥ x, hx.trans ?_⟩
    ext i
    exact mul_comm _ _

private lemma outside_pos {ψ : Fock 4} (hu : ‖ψ‖ = 1) {Γ : Op} (hg : Γ ∈ densMats)
    (hne : Γ ≠ fockDensity ψ) : 0 < trv (1 - fockDensity ψ) Γ := by
  let L := 1 - fockDensity ψ
  have hp : L.PosSemidef := by
    simpa [L] using (complement hu).2.2.1
  apply lt_of_le_of_ne (nonneg hp hg)
  intro h
  let S := scScope L hp.isHermitian
  have he : S.ham 0 = L := test_zero _
  have hs : SimpleBottom (S.ham 0) 0 ψ := he.symm ▸ complement hu
  have hm : S.IsEnsGS 0 Γ := by
    refine ⟨hg, ?_⟩
    rw [he, ← h]
    apply le_antisymm
    · obtain ⟨x, _, hx⟩ := S.exists_isGS 0
      rw [← hx, he]
      exact hp.re_dotProduct_nonneg x
    · apply (S.E_le_trv 0 hg).trans
      rw [he, h]
  exact hne (hs.ensemble hm)

private def G (ψ : Fock 4) := generalizedRDM (fockDensity ψ)

private def candidates (u : Fock 4) : Set X :=
  {z | ‖z.1‖ = 1 ∧ G z.1 * G z.1 = G z.1 ∧ z.2 ∈ densMats ∧
    (scScope 0 isHermitian_zero).dens z.2 = (scScope 0 isHermitian_zero).dens (fockDensity u)}

private def outside (z : X) := trv (1 - fockDensity z.1) z.2

private lemma cont_fock_density : Continuous (fun ψ : Fock 4 => fockDensity ψ) := by
  apply continuous_matrix
  intro i j
  simp only [fockDensity, vecMulVec_apply, Pi.star_apply]
  fun_prop

private lemma compact_candidates (u : Fock 4) : IsCompact (candidates u) := by
  have hc : Continuous G := by
    apply continuous_matrix
    intro i j
    exact (cont_fock_density.mul continuous_const).matrix_trace
  have hp := isCompact_sphere (0 : Fock 4) 1 |>.prod
    (isCompact_densMats (d := Finset (Fin 4)) (𝕜 := ℂ))
  apply hp.of_isClosed_subset
  · exact (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq ((hc.comp continuous_fst).mul (hc.comp continuous_fst))
        (hc.comp continuous_fst)).inter
        ((isCompact_densMats.isClosed.preimage continuous_snd).inter
          (isClosed_eq ((scScope 0 isHermitian_zero).continuous_dens.comp continuous_snd)
            continuous_const)))
  · intro z hz
    exact ⟨by simpa [Metric.mem_sphere] using hz.1, hz.2.2.1⟩

private lemma cont_outside : Continuous outside := by
  exact Complex.continuous_re.comp (continuous_snd.mul ((continuous_const (y := (1 : Op))).sub
    (cont_fock_density.comp continuous_fst))).matrix_trace


private lemma uniform_outside {u : Fock 4} (ho : Obstructed u) (hu : ‖u‖ = 1) :
    ∃ δ > 0, ∀ z ∈ candidates u, δ ≤ outside z := by
  by_cases hn : (candidates u).Nonempty
  · obtain ⟨z, hz, hm⟩ := (compact_candidates u).exists_isMinOn hn cont_outside.continuousOn
    refine ⟨outside z, ?_, fun _ hw => hm hw⟩
    obtain ⟨hψ, hi, hg, hd⟩ := hz
    apply outside_pos hψ hg
    intro he
    rw [he] at hd
    obtain ⟨ha, hb, hα⟩ :=
      (dens_eq_iff 0 isHermitian_zero (pure_state hψ) (pure_state hu)).mp hd
    unfold G at hi
    rw [generalizedRDM_blocks hψ, hα] at hi
    apply ho (rdm1 z.1) (rdm1_isHermitian _) _ _ hi
    · change siteA z.1 = siteA u
      rw [← (site_traces hψ).1, ← (site_traces hu).1, ha]
    · change siteB z.1 = siteB u
      rw [← (site_traces hψ).2, ← (site_traces hu).2, hb]
  exact ⟨1, one_pos, fun z hz => (hn ⟨z, hz⟩).elim⟩

private lemma trv_diff (L K Γ : Op) : trv (L - K) Γ = trv L Γ - trv K Γ := by
  simp [trv, Matrix.mul_sub, trace_sub]

private lemma energy_upper (S : Scope ℂ (Finset (Fin 4)) Source)
    (v : Source → ℝ) {ψ : Fock 4} {e : ℝ} (hs : SimpleBottom (S.ham v) e ψ) :
    S.E v ≤ e := by
  apply (S.E_le_trv v (pure_state hs.1)).trans_eq
  rw [trv, trace_mul_comm, fockDensity, mul_vecMulVec, hs.2.1, smul_vecMulVec, trace_smul]
  rw [show (vecMulVec ψ.ofLp (star ψ.ofLp)).trace = 1 from trace_fockDensity hs.1]
  simp

private lemma lower_bound {H Γ : Op} {e g : ℝ} {ψ : Fock 4}
    (hΓ : Γ ∈ densMats) (hgap : (H - e • (1 : Op) - g • (1 - fockDensity ψ)).PosSemidef) :
    g * trv (1 - fockDensity ψ) Γ ≤ trv H Γ - e := by
  have hz : trv (1 : Op) Γ = 1 := by simp [trv, hΓ.2]
  have hlow := nonneg hgap hΓ
  rw [trv_diff, trv_diff, trv_smul, trv_smul, hz, mul_one] at hlow
  exact sub_nonneg.mp hlow

private lemma upper_bound (S : Scope ℂ (Finset (Fin 4)) Source)
    (v : Source → ℝ) {β : ℝ} (hb : 0 < β) :
    trv (S.ham v) (gibbs (S.ham v) β) ≤ S.E v + β⁻¹ * Real.log 16 := by
  simpa [Fintype.card_finset] using gibbs_bound S v hb

private lemma combine {g δ x y e E β : ℝ} (hδ : 0 < δ)
    (he : E ≤ e) (hlow : g * x ≤ y - e) (hhi : y ≤ E + β⁻¹ * Real.log 16)
    (hmin : g * δ ≤ g * x) : g ≤ Real.log 16 / δ / β := by
  rw [div_right_comm, le_div_iff₀ hδ, div_eq_mul_inv, mul_comm _ β⁻¹]
  linarith only [he, hlow, hhi, hmin]

/-- At fixed obstructed data, any simple-ground-state spacing of the
matching quadratic Hamiltonian is at most a constant times temperature. -/
theorem Obstructed.gap_bound {u : Fock 4} (ho : Obstructed u) (hu : ‖u‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Op) (hT : T.IsHermitian) (v : Source → ℝ) (β e g : ℝ) (ψ : Fock 4),
      let S := scScope T hT
      0 < β → QuadraticFermion (S.ham v) → S.thermal β v = S.dens (fockDensity u) →
      SimpleBottom (S.ham v) e ψ → 0 ≤ g →
      (S.ham v - e • (1 : Op) - g • (1 - fockDensity ψ)).PosSemidef → g ≤ C / β := by
  obtain ⟨δ, hδ, hd⟩ := uniform_outside ho hu
  refine ⟨Real.log 16 / δ, div_pos (Real.log_pos (by norm_num)) hδ, ?_⟩
  intro T hT v β e g ψ S hb hq ht hs hg hgap
  let Γ : Op := gibbs (S.ham v) β
  have hΓ : Γ ∈ densMats :=
    ⟨(gibbs_posDef (S.isHermitian_ham v) β).posSemidef, trace_gibbs (S.isHermitian_ham v) β⟩
  have hc : (ψ, Γ) ∈ candidates u := by
    have hi := hq.projector (Ψ := ψ) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    refine ⟨hs.1, hi, hΓ, ?_⟩
    exact (dens_eq_iff 0 isHermitian_zero hΓ (pure_state hu)).mpr
      ((dens_eq_iff T hT hΓ (pure_state hu)).mp ht)
  have hmin : g * δ ≤ g * trv (1 - fockDensity ψ) Γ :=
    mul_le_mul_of_nonneg_left (hd (ψ, Γ) hc) hg
  exact combine (x := trv (1 - fockDensity ψ) Γ) hδ (energy_upper S v hs)
    (lower_bound hΓ hgap) (upper_bound S v hb) hmin

end

end DFT.Lattice.Bridge.PairedSites
