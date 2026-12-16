/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Geometry

/-!
# Sharp singlet interaction cost

Both roots of the scalar quadratic correspond to real
wavefunctions. The smaller root minimizes the interaction.
At the centre use the covalent state directly.

## Main results

* `pure_domain` characterizes all real one-body matrices of pure singlets.
* `pure_search` gives the minimum over complex singlets.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def point (p x z : ℝ) : State :=
  ⟨↑(√p),↑(x/(2*√p)),↑(z/(2*√p))⟩

def centre : State := ⟨0,1,0⟩

def minimizer (x z : ℝ) := if R x z = 0 then centre else point (low x z) x z

variable {p x z : ℝ}

lemma point_P (hp : 0 < p) (x z : ℝ) : (point p x z).P = p := by
  simp only [point,State.P,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt hp.le]

lemma point_W (hp : 0 < p) (x z : ℝ) : (point p x z).W = z^2/(4*p) := by
  simp only [point,State.W,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
    sq_sqrt hp.le]
  norm_num

lemma point_fits (hp : 0 < p) (he : 4 * p * (1 - p) = R x z) :
    (point p x z).fits x z := by
  have hn := sqrt_pos.mpr hp
  refine ⟨?_,?_,?_,?_⟩
  · rw [State.unit,State.mass,point_P hp,point_W hp]
    simp only [point,State.V,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
      sq_sqrt hp.le]
    unfold R at he
    field_simp
    linarith
  · simp only [point,State.X,innerR,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
  · simp only [point,State.Y,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_im,mul_zero]
  · simp only [point,State.Z,innerR,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp

lemma at_root (hp : 0 < R x z) (hr : R x z ≤ 1) :
    pureCost x z = low x z+z^2/(4*low x z) := by
  have hl := positive_root hp hr
  have he := point_fits hl (root_identity hr)
  have hh := State.pure_identity he.1 he.2.2.1
  rw [he.2.1,he.2.2.2,State.cost,point_P hl,point_W hl] at hh
  rw [pureCost,div_eq_iff hp.ne',mul_comm _ (R x z)]
  exact hh.symm

theorem attained (hr : R x z ≤ 1) :
    (minimizer x z).fits x z ∧ (minimizer x z).cost = pureCost x z := by
  rcases (R_pos x z).eq_or_lt with he|he
  · have hx : x = 0 := by unfold R at he; nlinarith [sq_nonneg z]
    have hz : z = 0 := by unfold R at he; nlinarith [sq_nonneg x]
    subst x z
    norm_num [minimizer,R,centre,pureCost,State.fits,State.unit,State.mass,State.cost,
      State.X,State.Y,State.Z,State.P,State.V,State.W,innerR]
  have hl := positive_root he hr
  rw [minimizer,ite_eq_right he.ne']
  exact ⟨point_fits hl (root_identity hr),by
    rw [State.cost,point_P hl,point_W hl,at_root he hr]⟩

theorem pure_domain : (∃ s : State, s.fits x z) ↔ R x z ≤ 1 := by
  constructor
  · rintro ⟨s,h,rfl,_,rfl⟩
    exact State.disk h
  exact fun hr => ⟨_,(attained hr).1⟩

theorem pure_search (hr : R x z ≤ 1) :
    IsLeast {d : ℝ | ∃ s : State, s.fits x z ∧ s.cost = d} (pureCost x z) := by
  refine ⟨⟨_,attained hr⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact State.pure_bound hs

end

end DFT.Lattice.Bridge.Natural
