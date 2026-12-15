/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingStability
import DFT.Scope.Degeneracy
import QM.ManyBody.QuadraticFermions

/-!
# Degeneracy of quadratic references for the paired sites

## Main results

* `Obstructed.degenerate` excludes every simple quadratic ground space
  supporting a matching ensemble.
* `degenerate_reference` applies this result to any prescribed quadratic
  hopping with site and pairing fields.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody DFT.Scope
open scoped ComplexOrder
noncomputable section

section
variable {d m : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype m]

/-- Every minimizing ensemble on a simple ground space is its rank-one projector. -/
lemma SimpleBottom.ensemble {S : Scope ℂ d m} {v : m → ℝ} {e : ℝ} {ψ : EuclideanSpace ℂ d}
    {Γ : Matrix d d ℂ} (h : SimpleBottom (S.ham v) e ψ) (hg : S.IsEnsGS v Γ) :
    Γ = vecMulVec ψ.ofLp (star ψ.ofLp) := by
  obtain ⟨hu, hx, hp, hs⟩ := h
  let P := vecMulVec ψ.ofLp (star ψ.ofLp)
  have hn : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_one_of_norm_eq_one hu]
  have hP : P ∈ densMats :=
    ⟨posSemidef_vecMulVec_self_star _, by unfold P; rw [trace_vecMulVec, dotProduct_comm, hn]⟩
  have he : S.E v = e := by
    apply (S.isEnsGS_of_matrix_certificate (v := v) (e := e) _ hP _).1
    · change (S.ham v - (e : ℂ) • 1).PosSemidef
      rwa [Complex.coe_smul]
    · unfold P
      rw [mul_vecMulVec, hx, smul_vecMulVec]
      exact (Complex.coe_smul e P).symm
  have hh := IsEnsGS.ham_mul S hg
  rw [he] at hh
  change S.ham v * Γ = (e : ℂ) • Γ at hh
  rw [Complex.coe_smul] at hh
  have hcol (i : d) : ∃ z : ℂ, Γ.col i = z • ψ.ofLp := by
    apply hs
    rw [← mulVec_single_one, mulVec_mulVec, hh, smul_mulVec]
  choose c hc using hcol
  have hΓ : Γ = vecMulVec ψ.ofLp c := by
    ext i j
    change Γ.col j i = ψ.ofLp i * c j
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_comm]
  have htr := hg.1.2
  rw [hΓ, trace_vecMulVec, dotProduct_comm] at htr
  have hleft : P * Γ = Γ := by
    unfold P
    rw [hΓ, vecMulVec_mul_vecMulVec, hn, one_smul]
  have hright := congrArg conjTranspose hleft
  rw [conjTranspose_mul, hg.1.1.isHermitian.eq, hP.1.isHermitian.eq] at hright
  rw [← hright, hΓ]
  unfold P
  rw [vecMulVec_mul_vecMulVec, htr, one_smul]

end

lemma hop_quadratic : QuadraticFermion hop := by
  have h := (QuadraticFermion.normal (M := 4) 0 2).add (QuadraticFermion.normal 1 3)
  exact (h.add h.adjoint).neg

lemma reference_quadratic {T : FockOp 4} (hT : T.IsHermitian) (hq : QuadraticFermion T)
    (v : Source → ℝ) : QuadraticFermion ((scScope T hT).ham v) := by
  apply hq.add
  apply QuadraticFermion.sum
  intro i
  apply QuadraticFermion.smul_real
  rcases i with (_ | (⟨i, j⟩ | ⟨i, j⟩))
  · rename_i b
    cases b
    · exact (QuadraticFermion.normal (M := 4) 0 0).add (QuadraticFermion.normal 1 1)
    · exact (QuadraticFermion.normal (M := 4) 2 2).add (QuadraticFermion.normal 3 3)
  · have h := QuadraticFermion.anomalous i j
    exact h.add h.adjoint
  · have h := QuadraticFermion.smul (-Complex.I) (QuadraticFermion.anomalous i j)
    exact h.add h.adjoint

/-- A matching ensemble of a quadratic Hamiltonian requires degeneracy. -/
theorem Obstructed.degenerate {u : Fock 4} (ho : Obstructed u) (hu : ‖u‖ = 1)
    {T Γ : FockOp 4} {hT : T.IsHermitian} {v : Source → ℝ}
    (hq : QuadraticFermion ((scScope T hT).ham v))
    (hg : (scScope T hT).IsEnsGS v Γ)
    (hd : (scScope T hT).dens Γ = (scScope T hT).dens (fockDensity u)) :
    ¬ ∃ e ψ, SimpleBottom ((scScope T hT).ham v) e ψ := by
  rintro ⟨e, ψ, h⟩
  obtain ⟨ha, hb, hα⟩ := (dens_eq_iff T hT hg.1 (pure_state hu)).mp hd
  have he : Γ = fockDensity ψ := h.ensemble hg
  rw [he] at ha hb hα
  obtain ⟨U, hU⟩ := hq.vacuum h.1 h.2.1 h.2.2.1 h.2.2.2
  apply ho.no_vacuum ψ U _ _ hα hU
  · rw [← (site_traces h.1).1, ← (site_traces hu).1, ha]
  · rw [← (site_traces h.1).2, ← (site_traces hu).2, hb]

/-- Site potentials and pair fields cannot restore a simple ground space. -/
theorem degenerate_reference {u : Fock 4} (ho : Obstructed u) (hu : ‖u‖ = 1)
    {T Γ : FockOp 4} {hT : T.IsHermitian} {v : Source → ℝ} (hq : QuadraticFermion T)
    (hg : (scScope T hT).IsEnsGS v Γ)
    (hd : (scScope T hT).dens Γ = (scScope T hT).dens (fockDensity u)) :
    ¬ ∃ e ψ, SimpleBottom ((scScope T hT).ham v) e ψ :=
  ho.degenerate hu (reference_quadratic hT hq v) hg hd

end

end DFT.Lattice.Bridge.PairedSites
