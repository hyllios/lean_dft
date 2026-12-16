/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.SquareCooling.Ground

/-!
# Real and complex ground densities at the square crossing

At the positive endpoint the ground energy is 3/2. Represent a complex vector by
its real and imaginary parts, which solve the same real eigenvalue equation.

## Main results

* `endpoint_span` solves the equation, including the zero vector.
* `endpoint_circle` and `endpoint_disk` characterize the two density sets.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix DFT.Lattice.HK

/-- The ground energy equation at the crossing, without normalization. -/
def AtCrossing (x : Fin 6 → ℝ) : Prop :=
  mat (3/4) *ᵥ x = (3/2 : ℝ) • x

/-- Coefficients in the two orthonormal ground modes, in configuration order. -/
def combination (a b : ℝ) : Fin 6 → ℝ :=
  ![b/5, 2*(a+b)/5, a/5, 4*a/5, 2*(a-b)/5, -4*b/5]

theorem endpoint_span (x : Fin 6 → ℝ) :
    AtCrossing x ↔ ∃ a b, x = combination a b := by
  unfold AtCrossing
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h5 := congrFun h 5
    norm_num [mat, field, hamN, H0sq, occ4, mulVec, dotProduct, Fin.sum_univ_succ]
      at h0 h1 h2 h3 h5
    refine ⟨5*x 2, 5*x 0, ?_⟩
    funext i
    fin_cases i <;> norm_num [combination] <;> linarith
  · rintro ⟨a,b,rfl⟩
    funext i
    fin_cases i <;>
      norm_num [mat, field, hamN, H0sq, occ4, mulVec, dotProduct, Fin.sum_univ_succ,
        combination] <;> ring

/-- The second population and the real part of the coherence determine all four sites. -/
def crossingDensity (p q : ℝ) : Fin 4 → ℝ :=
  ![1/5 + 8*q/25, (4-3*p)/5 - 8*q/25, 4/5 + 8*q/25, (1+3*p)/5 - 8*q/25]

theorem crossing_injective {p q r s : ℝ} (h : crossingDensity p q = crossingDensity r s) :
    p = r ∧ q = s := by
  have he := congrFun h 0
  have hf := congrFun h 1
  norm_num [crossingDensity] at he hf
  constructor <;> linarith

private lemma norm_combination (a b : ℝ) :
    combination a b ⬝ᵥ combination a b = a^2 + b^2 := by
  simp [combination, dotProduct, Fin.sum_univ_succ]
  ring

theorem crossing_density (a b c d : ℝ) (hn : a^2 + b^2 + (c^2 + d^2) = 1) :
    dens occ4 (combination a b) + dens occ4 (combination c d) =
      crossingDensity (b^2 + d^2) (a*b + c*d) := by
  funext i
  fin_cases i <;> norm_num [dens, occ4, combination, crossingDensity, Fin.sum_univ_succ] <;>
    linarith

private lemma density_real (a b : ℝ) (hn : a^2 + b^2 = 1) :
    dens occ4 (combination a b) = crossingDensity (b^2) (a*b) := by
  have hz : dens occ4 (combination 0 0) = 0 := by
    funext i
    norm_num [dens, show combination 0 0 = 0 by ext j; fin_cases j <;> norm_num [combination]]
  simpa [hz] using crossing_density a b 0 0 (by simpa using hn)

private lemma factor_disk {p q : ℝ} (h : q^2 ≤ p*(1-p)) :
    ∃ a b c : ℝ, a^2 + b^2 + c^2 = 1 ∧ b^2 = p ∧ a*b = q ∧ (q^2 = p*(1-p) → c = 0) := by
  by_cases hp : p = 0
  · subst p
    have hq : q = 0 := by nlinarith
    exact ⟨1,0,0,by norm_num [hq]⟩
  have hp' : 0 < p := by
    have : 0 ≤ p := by nlinarith [sq_nonneg p, sq_nonneg q]
    exact lt_of_le_of_ne this (Ne.symm hp)
  let a := q / √p
  have hb := Real.sq_sqrt hp'.le
  have hab : a * √p = q := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp').ne'
  have hid : a^2 * p = q^2 := by rw [← hb, ← mul_pow, hab]
  have hr : 0 ≤ 1 - p - a^2 := by
    apply nonneg_of_mul_nonneg_right _ hp'
    nlinarith
  refine ⟨a,√p,√(1 - p - a^2), ?_, hb, hab, ?_⟩
  · rw [Real.sq_sqrt hr]; linarith
  · intro he
    have hz : (1 - p - a^2)*p = 0 := by nlinarith
    rw [(mul_eq_zero.mp hz).resolve_right hp, Real.sqrt_zero]

theorem endpoint_circle (ρ : Fin 4 → ℝ) :
    (∃ x, AtCrossing x ∧ x ⬝ᵥ x = 1 ∧ dens occ4 x = ρ) ↔
      ∃ p q, q^2 = p*(1-p) ∧ crossingDensity p q = ρ := by
  constructor
  · rintro ⟨x,hx,hn,rfl⟩
    obtain ⟨a,b,rfl⟩ := (endpoint_span x).mp hx
    rw [norm_combination] at hn
    refine ⟨b^2,a*b,?_,(density_real a b hn).symm⟩
    rw [mul_pow, show 1 - b^2 = a^2 by linarith, mul_comm]
  · rintro ⟨p,q,h,rfl⟩
    obtain ⟨a,b,c,hn,rfl,rfl,hc⟩ := factor_disk h.le
    rw [hc h] at hn
    have he : a^2 + b^2 = 1 := by simpa using hn
    exact ⟨combination a b, (endpoint_span _).mpr ⟨a,b,rfl⟩,
      (norm_combination a b).trans he, density_real a b he⟩

theorem endpoint_disk (ρ : Fin 4 → ℝ) :
    (∃ x y, AtCrossing x ∧ AtCrossing y ∧ x ⬝ᵥ x + y ⬝ᵥ y = 1 ∧
      dens occ4 x + dens occ4 y = ρ) ↔
      ∃ p q, q^2 ≤ p*(1-p) ∧ crossingDensity p q = ρ := by
  constructor
  · rintro ⟨x,y,hx,hy,hn,rfl⟩
    obtain ⟨a,b,rfl⟩ := (endpoint_span x).mp hx
    obtain ⟨c,d,rfl⟩ := (endpoint_span y).mp hy
    rw [norm_combination, norm_combination] at hn
    refine ⟨b^2+d^2,a*b+c*d,?_,(crossing_density a b c d hn).symm⟩
    rw [show 1 - (b^2 + d^2) = a^2 + c^2 by linarith]
    nlinarith [sq_nonneg (a*d-b*c)]
  · rintro ⟨p,q,h,rfl⟩
    obtain ⟨a,b,c,hn,rfl,rfl,_⟩ := factor_disk h
    refine ⟨combination a b,combination c 0,(endpoint_span _).mpr ⟨a,b,rfl⟩,
      (endpoint_span _).mpr ⟨c,0,rfl⟩, ?_, ?_⟩
    · simpa [norm_combination] using hn
    · simpa using crossing_density a b c 0 (by simpa using hn)

end
end DFT.Lattice.Bridge.SquareCooling
