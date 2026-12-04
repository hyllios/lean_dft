/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Continuum.Line.GroundState.Existence.ContHK
import DFT.Continuum.Line.GroundState.UCP.AbsW
import DFT.Continuum.Line.GroundState.UCP.Invariant

/-!
# Unique continuation for bosonic `H¹₀` ground states

For bosons on the line with any continuous one-body potential `v` and continuous interaction
`w`, every `H¹₀` ground state is nonzero almost everywhere (`gs_ne_zero_W_bos`):

* `|Ψ|` is again a ground state (`isGS_abs`), nonnegative and nonzero;
* its zero set is invariant under small translations inside the cube (`zero_set_translate`,
  through Moser's logarithmic estimate);
* an invariant set is null or conull (`null_or_conull`); conull would make `|Ψ| = 0`.

Hence `UcpW .bos` holds (`ucpW_bos`), with no smoothness assumption; Hohenberg–Kohn follows in
`Line/GroundState/HK/Dirichlet/LiebCont` (`hk_line_W_cont_stat`).
-/

open DFT.Continuum.General

open QM.Finite

namespace DFT.Continuum.Line.GroundState

open MeasureTheory Set SturmLiouville Real Filter Topology

variable {n : ℕ} {w : Cfg n → ℝ} {hw : Continuous w}

/-- **Bosonic `H¹₀` ground states of continuous potentials are nonzero almost everywhere.** -/
theorem gs_ne_zero_W_bos {v : C01} {Ψ : Cfg n → ℝ} (hΨ : IsGS (settingW .bos n w hw) v Ψ) :
    ∀ᵐ x ∂μN n, Ψ x ≠ 0 := by
  set u : Cfg n → ℝ := fun x => |Ψ x|
  have hu : IsGS (settingW .bos n w hw) v u := isGS_abs hΨ
  have hu0 : ∀ᵐ x ∂μN n, 0 ≤ u x := ae_of_all _ fun x => abs_nonneg _
  have hne : ¬ ∀ᵐ x ∂μN n, u x = 0 := fun h => hu.2.1.ne'
    (show ip (μ := μN n) u u = 0 from integral_eq_zero_of_ae (h.mono fun x hx => by
      simp only [Pi.zero_apply, hx, mul_zero]))
  filter_upwards [ae_ne_zero_of_logData hu.1.1.aestronglyMeasurable hne fun a ha ha2 =>
    ⟨u, logData_Qa hu hu0 ha ha2, eqOn_refl _ _⟩] with x hx
  exact abs_ne_zero.1 hx

/-- **Unique continuation for bosonic `H¹₀` ground states.** -/
theorem ucpW_bos (w : Cfg n → ℝ) (hw : Continuous w) : UcpW .bos n w hw :=
  fun _ _ hΨ => gs_ne_zero_W_bos hΨ

end DFT.Continuum.Line.GroundState
