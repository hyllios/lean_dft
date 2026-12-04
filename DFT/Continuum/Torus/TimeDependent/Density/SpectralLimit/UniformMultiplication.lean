/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Multiplication
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.UniformFields

/-!
# Uniform Hilbert convergence of states and forcing in Lemma 3.9

## Main results

* `SpectralLimitData.uniform_state` gives uniform L² convergence on the common interval.
* `SpectralLimitData.uniform_product` gives uniform L² convergence of the unprojected
  multiplication terms at TeX line 1116.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
local notation3 "S" => ↥(exchangeSector N D fermionic)
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}
variable {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ} {x₀ : exchangeSector N D fermionic}
variable {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range}
variable {x : ℝ → exchangeSector N D fermionic}
variable (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x)

omit [NeZero N] in
private theorem sector_norm_sq (z : S) : ‖z‖ ^ 2 = normL2SqN z.val := by
  simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z.val

include d in
/-- The Arzelà–Ascoli subsequence in the ordinary exchange Hilbert norm. -/
theorem SpectralLimitData.uniform_state : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
    ‖(ψ n t).val - x t‖ < ε := by
  intro ε hε
  filter_upwards [d.uniform_h11 (ε^2) (by positivity)] with n hn
  intro t ht
  have ha := (nx_H11_le_H12 (d.approx_h12 n t ht).1).1
  have hx := (nx_H11_le_H12 (d.limit_h12 t ht).1).1
  have h := (nx_normL2SqN_le_H11 (ha.sub hx)).trans_lt (hn t ht)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((sector_norm_sq _).trans_lt h)

private theorem product_bound (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (u w : Fn D) (a z : S),
      MemL2 u → MemL2 w → MemHsN 2 a.val → MemHsN 2 z.val → NxH11 a.val → NxH11 z.val →
      ‖sectorPotentialAction u a - sectorPotentialAction w z‖^2 ≤
        2*C*normHsSqN 2 a.val*normL2Sq (u-w) +
        2*K*normL2Sq w*normH11Sq ((a.val : Wf N D)-(z.val : Wf N D)) := by
  obtain ⟨C,hC,h⟩ := nx_potAct_L2 (N := N) hD
  obtain ⟨K,hK,h'⟩ := spectral_potAct_h11 (N := N) hD
  refine ⟨C,hC,K,hK,fun u w a z hu hw ha hz hma hmz => ?_⟩
  have h₁ := h (u-w) a.val (qb_memL2_sub hu hw) ha
  have h₂ := h w ((a.val : Wf N D)-(z.val : Wf N D)) hw (ne_memHsN_sub ha hz)
  have h₃ := h' w ((a.val : Wf N D)-(z.val : Wf N D)) hw (ne_memHsN_sub ha hz) (hma.sub hmz)
  rw [sector_norm_sq]
  change normL2SqN (⇑(sectorPotentialAction u a).val - ⇑(sectorPotentialAction w z).val) ≤ _
  rw [sectorPotentialAction_apply hD _ _ hu ha, sectorPotentialAction_apply hD _ _ hw hz]
  have eqn : potAct u a.val - potAct w z.val =
      potAct (u-w) a.val + potAct w ((a.val : Wf N D)-(z.val : Wf N D)) := by
    rw [ne_potAct_sub_left hu hw ha.memL2N, potAct_sub hw ha.memL2N hz.memL2N]
    abel
  rw [eqn]
  exact (normL2SqN_add_le h₁.1 h₂.1).trans (by linarith only [h₁.2, h₃])

include d in
/-- The unprojected physical forces converge uniformly in the ordinary many-body Hilbert norm. -/
theorem SpectralLimitData.uniform_product
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) (hτ : τ ∈ Ioc 0 T)
    (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    let A := fun n t => nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      ‖sectorPotentialAction (A n t) (ψ n t).val - sectorPotentialAction (W t) (x t)‖ < ε := by
  let Φ (t : ℝ) : Wf N D := (x t).val
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
  let A (n : ℕ) (t : ℝ) := nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
  obtain ⟨C,hC,K,hK,h⟩ := product_bound (N := N) (fermionic := fermionic) hD
  obtain ⟨M,hM⟩ := (d.potential he hD hv hτ data).bounded
  have hB := (ne_normHsSqN_nonneg 2 _).trans (d.limit_h2 0 ⟨le_rfl,hτ.1.le⟩).2
  have hM₀ := (nx_normHsSq_nonneg 1 _).trans (hM 0 ⟨le_rfl,hτ.1.le⟩).2
  let R := 2*C*B + 2*K*M + 1
  have hR : 0 < R := by dsimp [R]; positivity
  dsimp only
  intro ε hε
  let δ := ε^2/R
  have hδ : 0 < δ := div_pos (by positivity) hR
  filter_upwards [d.uniform_fields he hD hv hτ data δ hδ, d.uniform_h11 δ hδ] with n hu hx
  intro t ht
  have hA := ((data.spectralPotential_props b E hf he hD hv (L n)).1 t (ψ n t)).memL2
  have hw : normL2Sq (W t) ≤ M := (nx_normL2Sq_le_H1 (hM t ht).1).trans (hM t ht).2
  have ha := d.approx_h2 n t ht
  have hy := d.limit_h2 t ht
  have hm := h (A n t) (W t) (ψ n t).val (x t) hA (hM t ht).1.memL2 ha.1 hy.1
    (nx_H11_le_H12 (d.approx_h12 n t ht).1).1 (nx_H11_le_H12 (d.limit_h12 t ht).1).1
  have h₁ : normL2Sq (A n t - W t) ≤ δ := (hu t ht).2.2.le
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  apply hm.trans_lt
  calc
    _ ≤ 2*C*B*δ + 2*K*M*δ := by
      gcongr
      · exact nx_normL2Sq_nonneg _
      · exact ha.2
      · exact normH11Sq_nonneg' _
      · exact (hx t ht).le
    _ < R*δ := by dsimp only [R]; nlinarith only [hδ]
    _ = ε^2 := by dsimp only [δ]; field_simp

end DFT.Continuum.Torus.TimeDependent.Density
