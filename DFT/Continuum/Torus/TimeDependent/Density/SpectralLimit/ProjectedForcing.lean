/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.LimitPotential

/-!
# Convergence of the projected nonlinear forcing

## Main results

Strong convergence of the states and one-body potentials gives strong L² convergence
of the many-body forcing along the physical cutoff sequence. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
variable (hτ : τ ∈ Ioc 0 T) {x₀ : exchangeSector N D fermionic}
variable (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
variable {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range}
variable {x : ℝ → exchangeSector N D fermionic}
variable (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x)

include he hD hv data d hτ in
/-- The projected physical forces are uniformly bounded and converge in the sector at every time. -/
theorem SpectralLimitData.projected_forcing :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    let F := fun t => sectorPotentialAction (W t) (x t)
    let Z := fun n t => sectorPotentialAction (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t).val
    let P := fun n => b.energyProjection E hf (L n)
    ∃ M, (∀ n, ∀ t ∈ Icc 0 τ, ‖P n (Z n t)‖ ≤ M) ∧
      ∀ t ∈ Icc 0 τ, Tendsto (fun n => P n (Z n t)) atTop (𝓝 (F t)) := by
  let Φ := fun t => ((x t).val : Wf N D)
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
  let F := fun t => sectorPotentialAction (W t) (x t)
  let A (n : ℕ) (t : ℝ) := nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
  let Z (n : ℕ) (t : ℝ) := sectorPotentialAction (A n t) (ψ n t).val
  let P (n : ℕ) := b.energyProjection E hf (L n)
  have hp := d.potential he hD hv hτ data
  obtain ⟨M, hM, hMb⟩ := hp.uniform
  obtain ⟨C, hC, hb⟩ := nx_potAct_L2 (N := N) hD
  have hwm n t : MemL2 (A n t) :=
    ((data.spectralPotential_props b E hf he hD hv (L n)).1 t (ψ n t)).memL2
  have hnorm (n : ℕ) (v : S) : ‖P n v‖ ≤ ‖v‖ := by
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le v
  have hconv (s : ℝ) (hs : s ∈ Icc 0 τ) : Tendsto (fun n => Z n s) atTop (𝓝 (F s)) := by
    apply spectral_potAct_tendsto (B := B) hD (fun n => A n s) (fun n => (ψ n s).val)
      (W s) (x s) ((hp.bounded.choose_spec s hs).1.memL2) (d.limit_h2 s hs).1
      (nx_H11_le_H12 (d.limit_h12 s hs).1).1
    · exact Eventually.of_forall fun n => ⟨hwm n s, (d.approx_h2 n s hs).1,
        (nx_H11_le_H12 (d.approx_h12 n s hs).1).1, (d.approx_h2 n s hs).2⟩
    · exact hp.converge s hs
    · rw [tendsto_order]
      exact ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (normH11Sq_nonneg' _),
        fun ε hε => (d.uniform_h11 ε hε).mono fun k hk => hk s hs⟩
  have hproj (s : ℝ) (hs : s ∈ Icc 0 τ) : Tendsto (fun n => P n (Z n s)) atTop (𝓝 (F s)) := by
    have hp0 := ((spectralCutoff_projection b E hf).2 (F s)).comp d.cofinal
    have hd : Tendsto (fun n => P n (Z n s - F s)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => hnorm n _)
        (tendsto_iff_norm_sub_tendsto_zero.1 (hconv s hs))
    simpa only [map_sub, sub_add_cancel, zero_add, Function.comp_apply, P] using hd.add hp0
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 τ) : ‖P n (Z n s)‖ ≤ √(C*M*B) := by
    apply (hnorm n _).trans
    have hn : ‖Z n s‖ ^ 2 = normL2SqN (Z n s).val := by
      simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (Z n s).val
    have heq := sectorPotentialAction_apply hD (A n s) (ψ n s).val (hwm n s) (d.approx_h2 n s hs).1
    change ‖Z n s‖ ^ 2 = normL2SqN (sectorPotentialAction (A n s) (ψ n s).val).val at hn
    rw [heq] at hn
    have h := (hb (A n s) _ (hwm n s) (d.approx_h2 n s hs).1).2
    have h' : ‖Z n s‖ ^ 2 ≤ C*M*B := by
      rw [hn]
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hMb n s hs) hC)
        (d.approx_h2 n s hs).2 (ne_normHsSqN_nonneg ..) (mul_nonneg hC hM))
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h'
  exact ⟨_, hbound, hproj⟩

end DFT.Continuum.Torus.TimeDependent.Density
