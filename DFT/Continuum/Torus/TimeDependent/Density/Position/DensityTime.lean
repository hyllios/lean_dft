/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Defs
import ForMathlib.Analysis.Fourier.TorusSobolevTime

/-!
# Admissible density trajectories in weak spatial derivative norms

## Main results

`inD_iff_position` identifies each regularity requirement in Definition 2.5
on the whole closed time interval. Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open ForMathlib Set Filter Topology UnitAddTorus

variable {D : ℕ}
local notation "X" => TorusL2 (Fin D)

/-- Continuity of a Sobolev-valued curve in the weak spatial derivative norm. -/
def ContinuousInWs (s : ℕ) (f : ℝ → X) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemWs s (f t)) ∧ ∀ t ∈ Icc 0 T,
    Tendsto (fun r => wsNormSq s (f r - f t)) (𝓝[Icc 0 T] t) (𝓝 0)

/-- Differentiation of a Sobolev-valued curve in the weak spatial derivative norm,
with both curve and derivative in the Sobolev domain, also at the endpoints. -/
def HasDerivativeInWs (s : ℕ) (f g : ℝ → X) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemWs s (f t)) ∧ (∀ t ∈ Icc 0 T, MemWs s (g t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun r => wsNormSq s ((r - t)⁻¹ • (f r - f t) - g t))
      (𝓝[Icc 0 T \ {t}] t) (𝓝 0)

/-- The paper's trajectory class, with the actual spatial derivatives in every
time norm. Order zero consists of the single zeroth derivative in L². -/
theorem inD_iff_position (f g h : ℝ → X) (T : ℝ) :
    InD (fun t => mFourierCoeff (f t)) (fun t => mFourierCoeff (g t))
      (fun t => mFourierCoeff (h t)) T ↔
      ContinuousInWs 4 f T ∧ HasDerivativeInWs 2 f g T ∧ ContinuousInWs 2 g T ∧
        HasDerivativeInWs 0 g h T ∧ ContinuousInWs 0 h T := by
  constructor
  · rintro ⟨hf, hfg, hg, hgh, hh⟩
    have hf2 : ∀ t ∈ Icc 0 T, MemWs 2 (f t) := fun t ht =>
      (summable_sobolev_iff_hasWeakDerivMulti 2 _).mp (memHs_mono (by decide : 2 ≤ 4) (hf.1 t ht))
    have hg0 : ∀ t ∈ Icc 0 T, MemWs 0 (g t) := fun t ht =>
      (summable_sobolev_iff_hasWeakDerivMulti 0 _).mp (memHs_mono (by decide : 0 ≤ 2) (hg.1 t ht))
    exact ⟨(contHs_iff_wsNormSq _ _ _).mp hf,
      ⟨hf2, (hasDerivHs_iff_wsNormSq _ _ _ _ hf2).mp hfg⟩, (contHs_iff_wsNormSq _ _ _).mp hg,
      ⟨hg0, (hasDerivHs_iff_wsNormSq _ _ _ _ hg0).mp hgh⟩, (contHs_iff_wsNormSq _ _ _).mp hh⟩
  · rintro ⟨hf, hfg, hg, hgh, hh⟩
    exact ⟨(contHs_iff_wsNormSq _ _ _).mpr hf, (hasDerivHs_iff_wsNormSq _ _ _ _ hfg.1).mpr hfg.2,
      (contHs_iff_wsNormSq _ _ _).mpr hg, (hasDerivHs_iff_wsNormSq _ _ _ _ hgh.1).mpr hgh.2,
      (contHs_iff_wsNormSq _ _ _).mpr hh⟩

end DFT.Continuum.Torus.TimeDependent.Density
