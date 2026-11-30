/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.PositionMain

/-!
# Prescribing a physical current on the unit ring

Position-space formulation of the local inverse problem in temporal gauge. All time
derivatives are taken within the closed time interval. Equality of fields in space is
equality in the torus Lebesgue space. The target density is specified by its initial value
and the continuity equation. Statement pending approval, as in the companion blueprint.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open MeasureTheory UnitAddTorus ForMathlib Set
open scoped ComplexOrder

/-- One-particle fields, on a ring of circumference one. -/
noncomputable abbrev Field := TorusL2 (Fin 1)

/-- Many-body states in the position representation. -/
noncomputable abbrev State (N : ℕ) := TorusL2 (Fin N × Fin 1)

/-- A temporal-gauge vector potential has one real component with a continuous
first time derivative in the spatial Sobolev space of order one. -/
def Admissible (A : ℝ → Field) (T : ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ᵐ x ∂torusMeasure (Fin 1), (A t x).im = 0) ∧
  ContHs 1 (fun t => mFourierCoeff (A t)) T ∧
  ∃ B : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (B t)) T ∧
    HasDerivHs 1 (fun t => mFourierCoeff (A t)) (fun t => mFourierCoeff (B t)) T

variable {N : ℕ} [NeZero N]

/-- Input hypotheses for the prescribed-current problem. The weak derivative binds the
density rate to the current at all times, including the initial instant. -/
structure Data (fermionic : Bool) (ψ₀ : State N) (J n n' n'' : ℝ → Field)
    (T c : ℝ) : Prop where
  T_pos : 0 < T
  symm : ∀ σ : Equiv.Perm (Fin N),
    Lp.compMeasurePreserving (fun y : UnitAddTorus (Fin N × Fin 1) => y ∘ particlePerm σ)
      (measurePreserving_comp_equiv (particlePerm σ)) ψ₀ =
      (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) • ψ₀
  mem_H2 : MemWs 2 ψ₀
  mem_H12 : MemH12Pos ψ₀
  normalized : ‖ψ₀‖ = 1
  real_current : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂torusMeasure (Fin 1), (J t x).im = 0
  current_cont : ContHs 3 (fun t => mFourierCoeff (J t)) T
  current_deriv : ∃ J' : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (J' t)) T ∧
    HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (J' t)) T
  density_reg : InD (fun t => mFourierCoeff (n t)) (fun t => mFourierCoeff (n' t))
    (fun t => mFourierCoeff (n'' t)) T
  init_density : ∀ᵐ x ∂torusMeasure (Fin 1), n 0 x = (densityFn ψ₀ x : ℂ)
  continuity_eq : ∀ t ∈ Icc 0 T, HasWeakDerivMulti (Pi.single 0 1) (J t) (-n' t)
  c_pos : 0 < c
  positivity : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂torusMeasure (Fin 1), (c : ℂ) ≤ n t x

/-- Strong evolution by the minimal-coupling Hamiltonian in temporal gauge.
The cross terms in the kinetic operator are i A' and 2 i A ∂. -/
def StrongSolution (w : UnitAddTorus (Fin 1) → ℂ) (A : ℝ → Field)
    (ψ₀ : State N) (T : ℝ) (ψ : ℝ → State N) : Prop :=
  ContHsN 2 (fun t => toWf (ψ t)) T ∧ ψ 0 = ψ₀ ∧
  ∃ ψ' : ℝ → State N, (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (ψ' t) (Icc 0 T) t) ∧
    ContinuousOn ψ' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      ∃ (dA : Field) (dψ ddψ : Fin N → State N),
        HasWeakDerivMulti (Pi.single 0 1) (A t) dA ∧
        (∀ r, HasWeakDerivMulti (Pi.single (r, 0) 1) (ψ t) (dψ r)) ∧
        (∀ r, HasWeakDerivMulti (Pi.single (r, 0) 2) (ψ t) (ddψ r)) ∧
        ∀ᵐ y ∂torusMeasure (Fin N × Fin 1), Complex.I * ψ' t y =
          (∑ r, (-ddψ r y + 2 * Complex.I * A t (proj r y) * dψ r y +
            (Complex.I * dA (proj r y) + A t (proj r y) ^ 2) * ψ t y)) + pairPotFn w y * ψ t y

/-- The measured current includes the diamagnetic contribution at each position. -/
def HasCurrent (ψ : State N) (A J : Field) : Prop :=
  ∃ g : State N, HasWeakDerivMulti (Pi.single (0, 0) 1) ψ g ∧
    ∀ᵐ x ∂torusMeasure (Fin 1),
      J x = (currentFn ψ (fun _ => ⇑g) 0 x : ℂ) - 2 * (densityFn ψ x : ℂ) * A x

/-- Representation with only the current prescribed. Competing fields in the uniqueness
clause have no separate obligation to reproduce the target density. -/
def Represents (w : UnitAddTorus (Fin 1) → ℂ) (A J : ℝ → Field)
    (ψ₀ : State N) (T : ℝ) (ψ : ℝ → State N) : Prop :=
  StrongSolution w A ψ₀ T ψ ∧ ∀ t ∈ Icc 0 T, HasCurrent (ψ t) (A t) (J t)

/-- When the state and the physical current are fixed, division by the density gives the
vector potential wherever that density is nonzero. In particular this determines the initial
field without imposing a compatibility condition with a preselected field. -/
theorem HasCurrent.field_eq {ψ : State N} {A J : Field} (h : HasCurrent ψ A J)
    (g : State N) (hg : HasWeakDerivMulti (Pi.single (0, 0) 1) ψ g)
    (hn : ∀ᵐ x ∂torusMeasure (Fin 1), densityFn ψ x ≠ 0) :
    ∀ᵐ x ∂torusMeasure (Fin 1), A x =
      ((currentFn ψ (fun _ => ⇑g) 0 x : ℂ) - J x) / (2 * (densityFn ψ x : ℂ)) := by
  obtain ⟨g', hg', hj⟩ := h
  have heq := hg'.unique hg
  subst g'
  filter_upwards [hj, hn] with x hx hnx
  apply (eq_div_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hnx))).mpr
  rw [hx]
  ring

/-- Any two realizations starting from the prescribed data have the same field at time zero.
This uses the initial state only and is independent of later uniqueness of the dynamics. -/
theorem initial_field_unique {w : UnitAddTorus (Fin 1) → ℂ} {ψ₀ : State N}
    {J n n' n'' A B : ℝ → Field} {T S c : ℝ} {fermionic : Bool} {ψ φ : ℝ → State N}
    (hd : Data fermionic ψ₀ J n n' n'' T c) (hS : 0 ≤ S)
    (ha : Represents w A J ψ₀ S ψ) (hb : Represents w B J ψ₀ S φ) : A 0 = B 0 := by
  have ht : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hA := ha.2 0 ht
  have hB := hb.2 0 ht
  rw [ha.1.2.1] at hA
  rw [hb.1.2.1] at hB
  have hn : ∀ᵐ x ∂torusMeasure (Fin 1), densityFn ψ₀ x ≠ 0 := by
    filter_upwards [hd.init_density, hd.positivity 0 ⟨le_rfl, hd.T_pos.le⟩] with x hx hpos
    rw [hx] at hpos
    exact ne_of_gt (lt_of_lt_of_le hd.c_pos (show c ≤ densityFn ψ₀ x from hpos.1))
  obtain ⟨g, hg, _⟩ := hB
  apply Lp.ext
  filter_upwards [hA.field_eq g hg hn, (show HasCurrent ψ₀ (B 0) (J 0) from
    hb.1.2.1 ▸ hb.2 0 ht).field_eq g hg hn] with x hx hy
  exact hx.trans hy.symm

/-- On the ring a weak spatial derivative and the spatial average determine the field.
For each nonzero Fourier mode the single momentum component is nonzero. -/
theorem eq_of_derivative_and_mean {f g d : Field}
    (hf : HasWeakDerivMulti (Pi.single 0 1) f d)
    (hg : HasWeakDerivMulti (Pi.single 0 1) g d)
    (hm : (∫ x, f x ∂torusMeasure (Fin 1)) = ∫ x, g x ∂torusMeasure (Fin 1)) : f = g := by
  apply eq_of_mFourierCoeff_eq
  intro k
  by_cases hk : k = 0
  · subst k
    simpa only [mFourierCoeff_zero_eq_integral] using hm
  · have hk0 : k 0 ≠ 0 := by
      intro h
      apply hk
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hk0)
    have h₁ := (hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp hf) k
    have h₂ := (hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp hg) k
    exact mul_left_cancel₀ hc (h₁.symm.trans h₂)

/-- Conclusion for a single set of data. Potentials are compared on the existence interval. -/
def InverseProblem (w : UnitAddTorus (Fin 1) → ℂ) (ψ₀ : State N)
    (J n : ℝ → Field) (T : ℝ) : Prop :=
  ∃ S ∈ Ioc 0 T, ∃ (A : ℝ → Field) (ψ : ℝ → State N),
    Admissible A S ∧ Represents w A J ψ₀ S ψ ∧
    (∀ t ∈ Icc 0 S, ∀ᵐ x ∂torusMeasure (Fin 1), (densityFn (ψ t) x : ℂ) = n t x) ∧
    ∀ (B : ℝ → Field) (φ : ℝ → State N), Admissible B S → Represents w B J ψ₀ S φ →
      ∀ t ∈ Icc 0 S, B t = A t

/-- Local representability of a prescribed physical current in temporal gauge. -/
def PrescribedCurrentTheorem : Prop :=
  ∀ (M : ℕ) [NeZero M] (fermionic : Bool) (w : UnitAddTorus (Fin 1) → ℂ)
    (ψ₀ : State M) (J n n' n'' : ℝ → Field) (T c : ℝ),
    PosVee w → Data fermionic ψ₀ J n n' n'' T c → InverseProblem w ψ₀ J n T

end DFT.Continuum.Torus.TDDFT.RingCurrent
