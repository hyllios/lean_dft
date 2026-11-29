/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Local hydrodynamic coordinates for a one-particle wavefunction

## Main results

* `polarLine_current` identifies the current on each coordinate line.
* `polar_schrodinger_iff` gives the two real equations on the positive-amplitude chart.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Filter Topology
open scoped ComplexConjugate

/-- Restriction of the polar wavefunction to a time or spatial coordinate line. -/
noncomputable def polarLine (r θ : ℝ → ℝ) (x : ℝ) : ℂ :=
  r x * exp (θ x * I)

/-- Spatial or temporal derivative of a wavefunction in local polar coordinates. -/
theorem polarLine_hasDerivAt {r θ : ℝ → ℝ} {x a p : ℝ}
    (hr : HasDerivAt r a x) (hθ : HasDerivAt θ p x) :
    HasDerivAt (polarLine r θ) (⟨a, r x * p⟩ * exp (θ x * I)) x := by
  convert hr.ofReal_comp.mul (hθ.ofReal_comp.mul_const I).cexp using 1
  · rfl
  change _ = (a : ℂ) * exp (θ x * I) + r x * (exp (θ x * I) * (p * I))
  apply Complex.ext <;> simp [mul_re, mul_im] <;> ring

/-- Second spatial derivative on a local chart around the point. -/
private theorem polarLine_second_germ {r θ a p : ℝ → ℝ} {x b q : ℝ}
    (hr : ∀ᶠ y in 𝓝 x, HasDerivAt r (a y) y) (hθ : ∀ᶠ y in 𝓝 x, HasDerivAt θ (p y) y)
    (ha : HasDerivAt a b x) (hp : HasDerivAt p q x) :
    deriv (deriv (polarLine r θ)) x =
      ⟨b - r x * (p x) ^ 2, 2 * a x * p x + r x * q⟩ * exp (θ x * I) := by
  have hpair : HasDerivAt (fun y => (⟨a y, r y * p y⟩ : ℂ))
      (⟨b, a x * p x + r x * q⟩ : ℂ) x := by
    convert ha.ofReal_comp.add ((hr.self_of_nhds.mul hp).ofReal_comp.mul_const I) using 1
    · funext y
      apply Complex.ext <;> simp [mul_re, mul_im]
    · apply Complex.ext <;> simp [mul_re, mul_im]
  have he : deriv (polarLine r θ) =ᶠ[𝓝 x] fun y => ⟨a y, r y * p y⟩ * exp (θ y * I) :=
    (hr.and hθ).mono fun _ h => (polarLine_hasDerivAt h.1 h.2).deriv
  rw [he.deriv_eq]
  refine (hpair.mul (hθ.self_of_nhds.ofReal_comp.mul_const I).cexp).deriv.trans ?_
  apply Complex.ext <;> simp [mul_re, mul_im] <;> ring

/-- Second spatial derivative along a coordinate line. -/
theorem polarLine_second {r θ a p : ℝ → ℝ} {x b q : ℝ}
    (hr : ∀ y, HasDerivAt r (a y) y) (hθ : ∀ y, HasDerivAt θ (p y) y)
    (ha : HasDerivAt a b x) (hp : HasDerivAt p q x) :
    deriv (deriv (polarLine r θ)) x =
      ⟨b - r x * (p x) ^ 2, 2 * a x * p x + r x * q⟩ * exp (θ x * I) :=
  polarLine_second_germ (Eventually.of_forall hr) (Eventually.of_forall hθ) ha hp

/-- The physical current component is twice the density times the phase derivative. -/
theorem polarLine_current {r θ : ℝ → ℝ} {x a p : ℝ}
    (hr : HasDerivAt r a x) (hθ : HasDerivAt θ p x) :
    2 * (conj (polarLine r θ x) * deriv (polarLine r θ) x).im = 2 * (r x) ^ 2 * p := by
  rw [(polarLine_hasDerivAt hr hθ).deriv, polarLine, map_mul, conj_ofReal]
  let z := exp (θ x * I)
  change 2 * ((r x : ℂ) * conj z * (⟨a, r x * p⟩ * z)).im = _
  rw [show (r x : ℂ) * conj z * (⟨a, r x * p⟩ * z) =
      (r x : ℂ) * ⟨a, r x * p⟩ * (conj z * z) by ring, conj_mul']
  simp [z, norm_exp_ofReal_mul_I, mul_im]
  ring

/-- With amplitude `r>0`, divide the Schrödinger equation by its unit phase
and split its imaginary and real parts. The abbreviations in the statement
are the divergence of the density-weighted phase gradient, the squared phase
gradient and the amplitude Laplacian, respectively. The jets in the complex
equation are computed by `polarLine_hasDerivAt` and `polarLine_second`. -/
theorem polar_schrodinger_iff {D : ℕ} {r : ℝ} (hr : 0 < r) (θ rt θt V : ℝ)
    (a p b q : Fin D → ℝ) :
    let z := exp (θ * I)
    let d := ∑ j, (2 * r * a j * p j + r ^ 2 * q j)
    let k := ∑ j, (p j) ^ 2
    let l := ∑ j, b j
    I * ((⟨rt, r * θt⟩ : ℂ) * z) =
        -(∑ j, ((⟨b j - r * (p j) ^ 2, 2 * a j * p j + r * q j⟩ : ℂ) * z)) +
          ((V - 2 * d : ℝ) : ℂ) * (r * z) ↔
      2 * r * rt + 2 * d = 0 ∧ θt + k - 2 * d + V - l / r = 0 := by
  classical
  dsimp only
  let d := ∑ j, (2 * r * a j * p j + r ^ 2 * q j)
  let k := ∑ j, (p j) ^ 2
  let l := ∑ j, b j
  let e := ∑ j, (2 * a j * p j + r * q j)
  have hd : d = r * e := by
    dsimp [d, e]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hjet : (∑ j, (⟨b j - r * (p j) ^ 2, 2 * a j * p j + r * q j⟩ : ℂ)) =
      ⟨l - r * k, e⟩ := by
    apply Complex.ext <;> simp [l, k, e, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, ← neg_mul, ← add_mul,
    mul_left_inj' (exp_ne_zero _), hjet, Complex.ext_iff]
  change _ ↔ 2 * r * rt + 2 * d = 0 ∧ θt + k - 2 * d + V - l / r = 0
  change (I * (⟨rt, r * θt⟩ : ℂ)).re = (- (⟨l - r * k, e⟩ : ℂ) + ((V-2*d:ℝ):ℂ)*r).re ∧
    (I * (⟨rt, r * θt⟩ : ℂ)).im = (- (⟨l-r*k,e⟩:ℂ) + ((V-2*d:ℝ):ℂ)*r).im ↔ _
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, neg_re, neg_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero, zero_sub]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · rw [hd, h₂]; ring
    · field_simp
      linarith
  · rintro ⟨h₁, h₂⟩
    field_simp at h₂
    constructor
    · linarith
    · rw [hd] at h₁
      exact (mul_left_cancel₀ hr.ne' (by linarith : r * rt = r * -e))

/-- Divergence summand of the physical current, obtained by differentiating its
component along the corresponding spatial coordinate. -/
private theorem polarLine_current_deriv_germ {r θ a p : ℝ → ℝ} {x q : ℝ}
    (hr : ∀ᶠ y in 𝓝 x, HasDerivAt r (a y) y) (hθ : ∀ᶠ y in 𝓝 x, HasDerivAt θ (p y) y)
    (hp : HasDerivAt p q x) :
    deriv (fun y => 2 * (conj (polarLine r θ y) * deriv (polarLine r θ) y).im) x =
      2 * (2 * r x * a x * p x + r x ^ 2 * q) := by
  have he : (fun y => 2 * (conj (polarLine r θ y) * deriv (polarLine r θ) y).im) =ᶠ[𝓝 x]
      fun y => 2 * r y ^ 2 * p y := (hr.and hθ).mono fun _ h => polarLine_current h.1 h.2
  rw [he.deriv_eq]
  convert (((hr.self_of_nhds.pow 2).const_mul 2).mul hp).deriv using 1
  simp only [Pi.pow_apply]
  ring

/-- Divergence summand of the physical current, obtained by differentiating its
component along the corresponding spatial coordinate. -/
theorem polarLine_current_deriv {r θ a p : ℝ → ℝ} {x q : ℝ}
    (hr : ∀ y, HasDerivAt r (a y) y) (hθ : ∀ y, HasDerivAt θ (p y) y)
    (hp : HasDerivAt p q x) :
    deriv (fun y => 2 * (conj (polarLine r θ y) * deriv (polarLine r θ) y).im) x =
      2 * (2 * r x * a x * p x + r x ^ 2 * q) :=
  polarLine_current_deriv_germ (Eventually.of_forall hr) (Eventually.of_forall hθ) hp

/-- Pointwise equivalence for the actual time and coordinate restrictions of a
polar wavefunction. Each line is centered at the same point. Only the first
derivative along the time line and the two indicated derivatives along the
spatial lines are used. Only the germs of the amplitude and phase are needed. -/
theorem polarLine_model_iff_germ {D : ℕ} {R Θ : ℝ → ℝ} {rt pt : ℝ}
    (hR : HasDerivAt R rt 0) (hΘ : HasDerivAt Θ pt 0) (hpos : 0 < R 0)
    (r θ a p : Fin D → ℝ → ℝ) (b q : Fin D → ℝ) (V : ℝ)
    (hr₀ : ∀ j, r j 0 = R 0) (hθ₀ : ∀ j, θ j 0 = Θ 0)
    (hr : ∀ j, ∀ᶠ y in 𝓝 0, HasDerivAt (r j) (a j y) y)
    (hθ : ∀ j, ∀ᶠ y in 𝓝 0, HasDerivAt (θ j) (p j y) y)
    (ha : ∀ j, HasDerivAt (a j) (b j) 0) (hp : ∀ j, HasDerivAt (p j) (q j) 0) :
    let divCurrent := ∑ j, deriv (fun y =>
      2 * (conj (polarLine (r j) (θ j) y) * deriv (polarLine (r j) (θ j)) y).im) 0
    let divFlux := ∑ j, deriv (fun y => r j y ^ 2 * p j y) 0
    I * deriv (polarLine R Θ) 0 = -(∑ j, deriv (deriv (polarLine (r j) (θ j))) 0) +
        ((V - divCurrent : ℝ) : ℂ) * polarLine R Θ 0 ↔
      deriv (fun y => R y ^ 2) 0 + 2 * divFlux = 0 ∧
        pt + (∑ j, p j 0 ^ 2) - 2 * divFlux + V - (∑ j, b j) / R 0 = 0 := by
  have hd j : deriv (fun y => r j y ^ 2 * p j y) 0 =
      2 * R 0 * a j 0 * p j 0 + R 0 ^ 2 * q j := by
    convert (((hr j).self_of_nhds.pow 2).mul (hp j)).deriv using 1
    simp only [Pi.pow_apply]
    rw [hr₀]
    ring
  have hρ : deriv (fun y => R y ^ 2) 0 = 2 * R 0 * rt := by
    convert (hR.pow 2).deriv using 1
    ring
  dsimp only
  simp_rw [fun j => polarLine_current_deriv_germ (hr j) (hθ j) (hp j), hd,
    fun j => polarLine_second_germ (hr j) (hθ j) (ha j) (hp j), hr₀, hθ₀]
  rw [← Finset.mul_sum, (polarLine_hasDerivAt hR hΘ).deriv, hρ, polarLine]
  exact polar_schrodinger_iff hpos (Θ 0) rt pt V (fun j => a j 0) (fun j => p j 0) b q

/-- Pointwise equivalence for the actual time and coordinate restrictions of a
polar wavefunction. Each line is centered at the same point. Only the first
derivative along the time line and the two indicated derivatives along the
spatial lines are used. This local calculation applies on torus charts. -/
theorem polarLine_model_iff {D : ℕ} {R Θ : ℝ → ℝ} {rt pt : ℝ}
    (hR : HasDerivAt R rt 0) (hΘ : HasDerivAt Θ pt 0) (hpos : 0 < R 0)
    (r θ a p : Fin D → ℝ → ℝ) (b q : Fin D → ℝ) (V : ℝ)
    (hr₀ : ∀ j, r j 0 = R 0) (hθ₀ : ∀ j, θ j 0 = Θ 0)
    (hr : ∀ j y, HasDerivAt (r j) (a j y) y) (hθ : ∀ j y, HasDerivAt (θ j) (p j y) y)
    (ha : ∀ j, HasDerivAt (a j) (b j) 0) (hp : ∀ j, HasDerivAt (p j) (q j) 0) :
    let divCurrent := ∑ j, deriv (fun y =>
      2 * (conj (polarLine (r j) (θ j) y) * deriv (polarLine (r j) (θ j)) y).im) 0
    let divFlux := ∑ j, deriv (fun y => r j y ^ 2 * p j y) 0
    I * deriv (polarLine R Θ) 0 = -(∑ j, deriv (deriv (polarLine (r j) (θ j))) 0) +
        ((V - divCurrent : ℝ) : ℂ) * polarLine R Θ 0 ↔
      deriv (fun y => R y ^ 2) 0 + 2 * divFlux = 0 ∧
        pt + (∑ j, p j 0 ^ 2) - 2 * divFlux + V - (∑ j, b j) / R 0 = 0 :=
  polarLine_model_iff_germ hR hΘ hpos r θ a p b q V hr₀ hθ₀
    (fun j => Eventually.of_forall (hr j)) (fun j => Eventually.of_forall (hθ j)) ha hp

end DFT.Continuum.Torus.TDDFT
