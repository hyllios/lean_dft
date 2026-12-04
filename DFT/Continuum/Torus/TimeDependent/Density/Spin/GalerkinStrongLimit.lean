/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinFamily
import DFT.Continuum.Torus.TimeDependent.Density.Spin.LimitFields
import DFT.Continuum.Torus.TimeDependent.Density.PlaneWave.OrbitalLimit
import DFT.Continuum.Torus.TimeDependent.Density.PlaneWave.Primitive

/-!
# Strong limit for the common finite-spin Galerkin evolution

The simultaneous compactness subsequence yields all orbitals in the same
physical feedback. The full-space primitive and graph argument applies to
arbitrary component states, including jointly exchanging entangled spinors.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in -- Infer the dependent finite cutoff spaces at cofinal indices.
/-- A genuine finite-spin Galerkin family converges to a strong solution of
its own nonlinear feedback equation, with the original common integral bound. -/
theorem spin_galerkin_strong_limit {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (hτ : τ ∈ Ioc 0 T) (hB : 0 ≤ B) {fermi : Bool} {f : (Fin N → σ) → Wf N D}
    {ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n)}
    {V W : ℕ → ℝ → Fn D} {φ : ℕ → ℕ} {y : ℝ → (Fin N → σ) → Wf N D}
    (g : SpinPlaneFamily v ρ ρ' ρ'' T τ B fermi f ψ V W φ y) :
    let Z := fun t => spinEllipticField v (ρ t) (ρ'' t) (y t)
    let A := spinNlsPot Z ρ' y
    SpinSolution v A f τ y ∧ (∀ i, InClass (fun t => y t i) τ) ∧
      (∀ t ∈ Icc 0 τ, SpinExchange fermi (y t)) ∧
      (∀ t ∈ Icc 0 τ, IsReal (Z t) ∧ IsSpinVPsi v (ρ t) (ρ'' t) (y t) (Z t)) ∧
      BddHs 2 Z τ ∧ (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (A t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (A t)) volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (A t)) ≤ B := by
  classical
  let Z (t : ℝ) := spinEllipticField v (ρ t) (ρ'' t) (y t)
  let A := spinNlsPot Z ρ' y
  have hstate n i t (ht : t ∈ Icc 0 τ) := g.state n i t ht
  obtain ⟨hZ,hmA,hcA,hconvA,_,hZB,hae,hI,hIB⟩ := spin_limit_fields hD hv d hτ hB
    (spinPlaneOrb ψ) y V φ g.strictMono
    (fun n i t ht => ⟨(hstate n i t ht).1,(hstate n i t ht).2.1,(hstate n i t ht).2.2.1⟩)
    g.compact (fun n t ht => (g.elliptic n t ht).2) W g.feedback
    (fun n => (g.field n).1) g.field_coeff g.integrable g.integrated
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hS : ∀ p, ∀ᶠ n in atTop, p ∈ nxS (N := N) (D := D) (φ n) := by
    intro p
    filter_upwards [eventually_ge_atTop ⌈kSqN p⌉₊] with n hn
    apply nx_mem_nxS.2
    have h1 : (n : ℝ) ≤ φ n := by exact_mod_cast g.strictMono.id_le n
    have h2 : kSqN p ≤ (⌈kSqN p⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈kSqN p⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h0 (i : Fin N → σ) : y 0 i = f i := by
    funext p
    exact tendsto_nhds_unique ((g.compact i).modes 0 ⟨le_rfl,hτ.1.le⟩ p)
      ((g.initial_mode i p).comp g.strictMono.tendsto_atTop)
  have hs (i : Fin N → σ) : IsSolution v A (f i) τ (fun t => y t i) := by
    have h11 (t : ℝ) (ht : t ∈ Icc 0 τ) :
        Tendsto (fun n => normH11Sq (spinPlaneOrb ψ (φ n) t i - y t i)) atTop (𝓝 0) := by
      apply tendsto_order.2
      exact ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (normH11Sq_nonneg' _),
        fun ε hε => ((g.compact i).uniform ε hε).mono fun _ hn => hn t ht⟩
    obtain ⟨z,H,F,he,hz,hcF,hi,hp⟩ := planeWave_primitive hD hv hτ.1.le
      (fun n => nxS (φ n)) hS (fun n => ψ (φ n) i) (fun n => W (φ n)) A (fun t => y t i)
      (fun n t ht => (g.ode (φ n) i t (sub ht)).mono sub) (fun n => (g.rhs_continuous (φ n) i).mono sub)
      (fun n t ht => ⟨(hstate (φ n) i t ht).2.2.2,((g.field (φ n)).1 t ht).memL2,g.field_bound (φ n) t ht⟩)
      hmA (fun t ht => ⟨((g.compact i).h2 t ht).1,
        (nx_H11_le_H12 ((g.compact i).mixed t ht).1).1,((g.compact i).h2 t ht).2⟩)
      hconvA h11 hcA (g.compact i).continuous_mixed
    exact orbital_strong_of_primitive hD hv hτ.1.le hae hI _ _ (h0 i) (g.compact i).h2
      z H F (fun t ht => (he t ht).1) (fun t ht => (he t ht).2.1.symm)
      (fun t ht => (he t ht).2.2.symm) hz hcF hi hp
  refine ⟨hs,fun i => ?_,?_,hZ,hZB,hae,hI,hIB⟩
  · obtain ⟨hc,_,u,hd,hu,_⟩ := hs i
    exact ⟨hc,⟨B,(g.compact i).mixed⟩,u,hd,hu⟩
  · intro t ht π i p
    have h₁ := (g.compact (i ∘ π)).modes t ht (p ∘ π)
    have h₂ := (g.compact i).modes t ht p
    have h := (tendsto_const_nhds (x := if fermi then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1)).mul h₂
    exact tendsto_nhds_unique h₁ (h.congr fun n => (g.exchange (φ n) t (sub ht) π i p).symm)

end DFT.Continuum.Torus.TimeDependent.Density
