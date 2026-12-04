/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# Continuity and spatial Lipschitz bounds for the viscous field

## Main results

* `viscosity_field_lipschitz` and `viscosity_field_time` give the space
  and time estimates for the nonlinear potential at an arbitrary viscosity.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology
variable {D N : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D} {Ψ₀ : Wf N D}
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

/-- The feedback field extended to the real line by clamping its density data. -/
noncomputable def nxUViscosity (ν : ℝ) (Vee : Fn D) (ρ ρ' ρ'' : ℝ → Fn D)
    (T t : ℝ) (a : Wf N D) : Fn D :=
  nxV Vee ρ ρ'' (nxClamp T t) a + ν • (-divCurrent a - ρ' (nxClamp T t))

private theorem sub_scaled {f g : Fn D} (hf : MemL2 f) (hg : MemL2 g) (ν : ℝ) :
    normL2Sq (f - ν • g) ≤ 2*normL2Sq f + 2*ν^2*normL2Sq g := by
  have h := nx_normL2Sq_sub_le2 hf (((paper_aux_memHs_zero hg).smul ν).memL2)
  have he : normL2Sq (ν • g) = ν^2*normL2Sq g := by
    simp only [normL2Sq, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, tsum_mul_left]
  rw [he] at h
  linarith

/-- Uniform local Lipschitz estimate on the mixed Sobolev space. -/
theorem viscosity_field_lipschitz (ν : ℝ) (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∃ A ≥ 0, ∀ t ∈ Icc 0 T, ∀ a z : Wf N D,
      MemH12 a → MemH12 z → MemHsN 2 a → MemHsN 2 z →
      normL2Sq (nxUViscosity ν Vee ρ ρ' ρ'' T t a - nxUViscosity ν Vee ρ ρ' ρ'' T t z) ≤
        A * normH11Sq (a - z) * (normH12Sq a + normH12Sq z) := by
  obtain ⟨C, hC, hV⟩ := data.nx_V_lip hD hv
  obtain ⟨_, _, hS⟩ := data.nx_V_spec (Vee := Vee) hD
  obtain ⟨_, _, hQ⟩ := nx_qPsi_bound (N := N) hD hv
  obtain ⟨J, hJ, hdiv⟩ := nx_dj_lip (N := N) hD
  refine ⟨2*C+4*ν^2*J, by positivity, fun t ht a z ha hz ha₂ hz₂ => ?_⟩
  have e : nxUViscosity ν Vee ρ ρ' ρ'' T t a - nxUViscosity ν Vee ρ ρ' ρ'' T t z =
      (nxV Vee ρ ρ'' t a - nxV Vee ρ ρ'' t z) - ν • (divCurrent a - divCurrent z) := by
    simp only [nxUViscosity, nx_clamp_of_mem ht, smul_sub, smul_neg]; abel
  rw [e]
  obtain ⟨ha₁, ha'⟩ := nx_H11_le_H12 ha
  obtain ⟨hz₁, hz'⟩ := nx_H11_le_H12 hz
  have hqa := (hQ _ ha).1
  have hqz := (hQ _ hz).1
  have hra := paper_aux_isReal_qPsi hD hv ha
  have hrz := paper_aux_isReal_qPsi hD hv hz
  have hh := ((hS t ht a ha hqa hra).2.1.1.sub (hS t ht z hz hqz hrz).2.1.1).memL2
  obtain ⟨hj, hjb⟩ := hdiv a z ha₂ hz₂ ha₁ hz₁
  apply (sub_scaled hh hj ν).trans
  have hvb := hV t ht a z ha hz hqa hqz hra hrz
  have h1 := nx_H1_le_H11 (ha₁.sub hz₁)
  have hxx := normH11Sq_nonneg' (a-z)
  have hy := add_nonneg (du_normH12Sq_nonneg a) (du_normH12Sq_nonneg z)
  have hvb' := hvb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) hy)
  have hjb' := hjb.trans (mul_le_mul_of_nonneg_left
    (by linarith : normH11Sq a + normH11Sq z ≤ 2 * (normH12Sq a + normH12Sq z))
    (mul_nonneg hJ hxx))
  nlinarith only [hvb', mul_le_mul_of_nonneg_left hjb' (sq_nonneg ν)]

/-- Continuity in time at fixed state at both endpoints. -/
theorem viscosity_field_time (ν : ℝ) (hD : D ≤ 3)
    (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {a : Wf N D} (ha : MemH12 a)
    (hq : MemL2 (qPsi Vee a)) (hr : IsReal (qPsi Vee a)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => normL2Sq (nxUViscosity ν Vee ρ ρ' ρ'' T s a -
      nxUViscosity ν Vee ρ ρ' ρ'' T t a)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hv := data.nx_V_cont hD ha hq hr
  have hc := data.mem_D.2.2.1
  have hlim := ((hv.2 t ht).const_mul 2).add ((hc.2 t ht).const_mul (2*ν^2))
  simp only [mul_zero, add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) _ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e : nxUViscosity ν Vee ρ ρ' ρ'' T s a - nxUViscosity ν Vee ρ ρ' ρ'' T t a =
      (nxV Vee ρ ρ'' s a - nxV Vee ρ ρ'' t a) - ν • (ρ' s - ρ' t) := by
    simp only [nxUViscosity, nx_clamp_of_mem hs, nx_clamp_of_mem ht, smul_sub]; abel
  rw [e]
  have hV := (hv.1 s hs).sub (hv.1 t ht)
  have hR := (hc.1 s hs).sub (hc.1 t ht)
  exact (sub_scaled hV.memL2 hR.memL2 ν).trans (add_le_add
    (mul_le_mul_of_nonneg_left (nx_normL2Sq_le_H2 hV) zero_le_two)
    (mul_le_mul_of_nonneg_left (nx_normL2Sq_le_H2 hR) (by positivity)))

end DFT.Continuum.Torus.TimeDependent.Density
