/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.MeasureTheory.Integral.Pi
import DFT.Continuum.Line.GroundState.Sine.OneD
import ForMathlib.MeasureTheory.UnitCube

/-!
# The sine basis of the cube

On the cube `(0, 1)^d`, with the product measure `productVolume d`, the products
`s_m(x) = Π_j √2 sin(π (m_j + 1) x_j)` are orthonormal, and Parseval holds for continuous functions:
`Σ_m ⟨s_m, f⟩² = ∫ f²`. The proof is an induction on `d`: split off the first coordinate (Fubini),
apply the induction hypothesis to each slice, exchange the sum and the integral (Tonelli in
`ℝ≥0∞`) and use one-dimensional Parseval for each coefficient function.

* `smd`.
* `smd_orthonormal`: orthonormality.
* `parseval`: **Parseval** for continuous functions, in `ℝ≥0∞`.
-/

namespace DFT.Continuum.Line.GroundState.Sine

open MeasureTheory Set Filter Topology SturmLiouville
open MeasureTheory.UnitCube

/-- The product sine `Π_j √2 sin(π (m_j + 1) x_j)`. -/
noncomputable def smd {d : ℕ} (m : Fin d → ℕ) (x : Fin d → ℝ) : ℝ := ∏ j, sn (m j + 1) (x j)

lemma continuous_smd {d : ℕ} (m : Fin d → ℕ) : Continuous (smd m) :=
  continuous_finsetProd _ fun j _ => (continuous_sn _).comp (continuous_apply j)

/-- **Orthonormality.** -/
lemma smd_orthonormal {d : ℕ} (m m' : Fin d → ℕ) :
    ∫ x, smd m x * smd m' x ∂productVolume d = if m = m' then 1 else 0 :=
  orthonormal_prod (b := fun k => sn (k + 1)) (fun k l => by
    simp [sn_orthonormal (Nat.succ_pos k) (Nat.succ_pos l)]) m m'

/-! ### Parseval -/

lemma smd_cons {d : ℕ} (k : ℕ) (m : Fin d → ℕ) (t : ℝ) (y : Fin d → ℝ) :
    smd (Fin.cons k m : Fin (d + 1) → ℕ) (Fin.cons t y) = sn (k + 1) t * smd m y := by
  simp only [smd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Parseval** for continuous functions on the cube: `Σ_m ⟨s_m, f⟩² = ∫ f²`. -/
theorem parseval : ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}, Continuous f →
    ∑' m : Fin d → ℕ, ENNReal.ofReal ((∫ x, smd m x * f x ∂productVolume d) ^ 2) =
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂productVolume d :=
  parseval_prod (b := fun k => sn (k + 1)) (fun _ => continuous_sn _) fun hg => parseval1 hg

/-- The coefficient `⟨s_m, f⟩`. -/
noncomputable def cf {d : ℕ} (m : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, smd m x * f x ∂productVolume d

/-- **Parseval**, real form: `Σ_m ⟨s_m, f⟩² = ∫ f²`. -/
theorem hasSum_sq_cube {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    HasSum (fun m => cf m f ^ 2) (∫ x, f x * f x ∂productVolume d) :=
  hasSum_sq_prod (b := fun k => sn (k + 1)) (fun _ => continuous_sn _) (fun hg => parseval1 hg) hf

lemma cf_add {d : ℕ} (m : Fin d → ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) : cf m (fun x => f x + g x) = cf m f + cf m g := by
  simp only [cf, mul_add]
  exact integral_add (integrable_productVolume ((continuous_smd m).mul hf))
    (integrable_productVolume ((continuous_smd m).mul hg))

lemma cf_sub {d : ℕ} (m : Fin d → ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) : cf m (fun x => f x - g x) = cf m f - cf m g := by
  simp only [cf, mul_sub]
  exact integral_sub (integrable_productVolume ((continuous_smd m).mul hf))
    (integrable_productVolume ((continuous_smd m).mul hg))

/-- **Parseval for pairs**: `Σ_m ⟨s_m, f⟩ ⟨s_m, g⟩ = ∫ f g`. -/
theorem hasSum_pair_cube {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hg : Continuous g) : HasSum (fun m => cf m f * cf m g) (∫ x, f x * g x ∂productVolume d) := by
  have h1 := hasSum_sq_cube (f := fun x => f x + g x) (hf.add hg)
  have h2 := hasSum_sq_cube (f := fun x => f x - g x) (hf.sub hg)
  have h := (h1.sub h2).div_const 4
  convert h using 1
  · funext m
    rw [cf_add m hf hg, cf_sub m hf hg]; ring
  · rw [← integral_sub (f := fun x => (f x + g x) * (f x + g x))
      (g := fun x => (f x - g x) * (f x - g x)) (integrable_productVolume ((hf.add hg).mul (hf.add hg)))
      (integrable_productVolume ((hf.sub hg).mul (hf.sub hg))), ← integral_div]
    congr 1; funext x; ring

end DFT.Continuum.Line.GroundState.Sine
