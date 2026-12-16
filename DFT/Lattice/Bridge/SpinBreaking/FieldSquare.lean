/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldRoot
import DFT.Lattice.Bridge.SpinBreaking.Bound

/-!
# Sum of squares for the staggered Hubbard dimer

Use all six complex two-electron amplitudes. Both doublon
amplitudes couple to the covalent singlet. The staggered field
also couples its neutral triplet partner.

## Main results

* `field_square` gives the energy excess as a sum of squares.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

namespace Sector

def moment (s : Sector) := ‖s.c‖^2-‖s.d‖^2
def biased (s : Sector) (t U h : ℝ) := s.energy t U - h*s.moment

def ionError (s : Sector) (a : ℝ) :=
  ‖s.a-(a : ℂ)/2*(s.c+s.d)‖^2 + ‖s.b-(a : ℂ)/2*(s.c+s.d)‖^2

def spinError (s : Sector) (b : ℝ) :=
  ‖(s.c-s.d)-(b : ℂ)*(s.c+s.d)‖^2/2 + ‖s.p‖^2 + ‖s.q‖^2

lemma ion_expand (s : Sector) (a : ℝ) :
    s.ionError a = s.ionic - a*s.bond + a^2/2*‖s.c+s.d‖^2 := by
  simp [ionError,ionic,bond,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

lemma spin_expand (s : Sector) (b : ℝ) :
    s.spinError b = s.neutral - b*s.moment + (b^2-1)/2*‖s.c+s.d‖^2 := by
  simp [spinError,neutral,moment,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  ring

end Sector

variable {t U : ℝ}

lemma ratios (ht : 0 < t) (hu : 0 < U) (h : ℝ) :
    let x := binding t U h
    let a := ionicRatio t U h
    let b := tripletRatio t U h
    (U+x)*a = 2*t ∧ x*b = h ∧ (U+x)*a^2 + x*(b^2-1) = 0 := by
  intro x a b
  have hp := binding_pos ht hu h
  have he := (field_spec ht hu h).2
  unfold rhs at he
  dsimp only [x,a,b,ionicRatio,tripletRatio]
  refine ⟨mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ hp.ne',?_⟩
  field_simp
  field_simp at he
  linarith

theorem field_square (ht : 0 < t) (hu : 0 < U) (h : ℝ) {s : Sector} (hs : s.unit) :
    s.biased t U h + binding t U h =
      (U+binding t U h)*s.ionError (ionicRatio t U h) +
        binding t U h*s.spinError (tripletRatio t U h) := by
  obtain ⟨ha,hb,hc⟩ := ratios ht hu h
  rw [Sector.biased,Sector.energy_formula,Sector.ion_expand,Sector.spin_expand]
  unfold Sector.unit at hs
  linear_combination s.bond*ha+s.moment*hb-‖s.c+s.d‖^2/2*hc-binding t U h*hs

end

end DFT.Lattice.Bridge.SpinBreaking
