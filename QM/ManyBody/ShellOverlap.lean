/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import ForMathlib.Analysis.ShellConvolution
public import Physlib.SpaceAndTime.Space.Module
import PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier

/-!
# Overlap of two spherical momentum shells

The convolution of ordinary area on two shells gives the overlap used in the
finite-momentum exchange integral. The angular Fourier formula is
Tom Ole Diem's `Sphere3.sphere_fourier` in Physlib.

## Main results

* `sphereAreaMeasure_conv` gives the overlap as an equality of measures on momentum space.
-/

public section

namespace QM.ManyBody

open MeasureTheory Metric Real
open scoped ENNReal

/-- Two momentum shells of positive radii have overlap density `2πRS/‖k‖`
between the inner and outer tangencies. -/
theorem sphereAreaMeasure_conv {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    sphereAreaMeasure (Space 3) R ∗ sphereAreaMeasure (Space 3) S =
      volume.withDensity (fun k : Space 3 => ENNReal.ofReal (shellOverlapWeight R S ‖k‖)) := by
  apply sphereAreaMeasure_conv_of_fourier (Space.finrank_eq_dim (d := 3)) _ hR hS
  intro k hk r hr
  convert Sphere3.sphere_fourier k hk hr using 1
  apply integral_congr_ae
  filter_upwards with n
  rw [BoundedContinuousFunction.innerProbChar_apply, real_inner_smul_left,
    real_inner_comm n.val k, mul_comm _ Complex.I]

end QM.ManyBody
