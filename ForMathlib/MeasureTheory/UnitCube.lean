/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Miguel A. L. Marques
-/
import ForMathlib.Analysis.SturmLiouville.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Measures on the unit cube

* `cubeVolume d`: Lebesgue measure restricted to the open cube `(0, 1)^d`;
* `productVolume d`: the product of `d` copies of Lebesgue measure on `(0, 1)`.

They agree (`MeasureTheory.UnitCube` in `ForMathlib.Analysis.Sobolev.CubeTrace`); this file only
holds the definitions, so that users need not import the trace theory.
-/

namespace MeasureTheory.UnitCube

open Set SturmLiouville

/-- Lebesgue measure restricted to the open unit cube. -/
noncomputable abbrev cubeVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (univ.pi fun _ => Ioo (0 : ℝ) 1)

/-- The product of `d` copies of Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev productVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => vol01

end MeasureTheory.UnitCube
