/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Force
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.Current

/-!
# Local momentum balance on the ring

The paramagnetic current is a one-body marginal of the state and its first weak
derivative. On every nonconstant mode, the scalar force balance yields the first-order
current equation with the density gradient, stress and applied scalar force resolved.
-/

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set ForMathlib UnitAddTorus

variable {N : ℕ} [NeZero N]

/-- Paramagnetic current in Fourier coefficients, including the circulating mode. -/
noncomputable def paramagnetic (ψ : Wf N 1) : Fn 1 := fun k =>
  -I * (rhoBil ψ (derivCoeff ψ 0) k - rhoBil (derivCoeff ψ 0) ψ k)

/-- The coefficient formula equals the Fourier transform of the physical marginal
with the weak spatial derivative inserted. -/
theorem paramagnetic_position {ψ : Wf N 1} (hψ : MemL2N ψ) (g : Fin 1 → State N)
    (hg : ∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) (wfToL2 ψ hψ) (g a)) (k : Mom 1) :
    mFourierCoeff (fun x => (currentFn (wfToL2 ψ hψ) (fun b => g b) 0 x : ℂ)) k =
      paramagnetic ψ k := by
  rw [mFourierCoeff_currentFn_eq hψ g 0 (derivCoeff ψ 0)
    (mFourierCoeff_of_hasWeakDerivMulti_zero hψ (hg 0))]
  simp only [paramagnetic, rhoBil, pairS, update_zero_add]
  ring

/-- The current marginal has two square-integrable derivatives under the mixed
regularity hypothesis used at time zero and after the regularity upgrade. -/
theorem paramagnetic_memHs {ψ : Wf N 1} (hψ : MemH12 ψ) : MemHs 2 (paramagnetic ψ) := by
  have hd : Summable (fun p => totWeight 2 p * ‖derivCoeff ψ 0 p‖ ^ 2) := by
    apply (summable_totWeight_two_kSq hψ).congr
    intro p
    congr 1
    rw [mul_pow, Real.sq_sqrt (kSq_nonneg (p 0))]
    simp [derivCoeff, kSq, mul_pow, sq_abs, Complex.norm_intCast, Real.norm_eq_abs]
  obtain ⟨_, _, hm⟩ := rhoBil_bound (N := N) (D := 1) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h := ((hm _ _ (summable_totWeight_two hψ) hd).1).sub
    (hm _ _ hd (summable_totWeight_two hψ)).1
  simpa only [MemHs, paramagnetic, norm_mul, norm_neg, norm_I, one_mul, Pi.sub_apply] using h

/-- In one dimension the divergence of the current is its sole spatial derivative. -/
theorem derivative_paramagnetic {ψ : Wf N 1} (hψ : MemHsN 2 ψ) (k : Mom 1) :
    derivativeSymbol k * paramagnetic ψ k = divCurrent ψ k := by
  have ws := (memHsN_iff_memWs 2 _ hψ.memL2N).mp hψ
  have hx (a : Fin 1) := ws (Pi.single (0, a) 1) (by simp)
  choose g hg using hx
  rw [divCurrent_eq_sum hψ g hg, Fin.sum_univ_one, paramagnetic_position _ g hg]
  rfl

/-- Fourier convolution for the force density n times the spatial derivative of V. -/
noncomputable def appliedForce (n V : Fn 1) : Fn 1 := fun k =>
  ∑' l, n (k - l) * (derivativeSymbol l * V l)

theorem derivative_appliedForce (n V : Fn 1) (k : Mom 1) :
    derivativeSymbol k * appliedForce n V k = -kAct n V k := by
  rw [appliedForce, ← tsum_mul_left, kAct, ← tsum_neg]
  apply tsum_congr
  intro l
  simp only [derivativeSymbol, kDot, Fin.sum_univ_one]
  push_cast
  ring_nf
  simp [I_sq]

/-- Four ring derivatives give the Fourier symbol of the bilaplacian. -/
theorem symbol_fourth (k : Mom 1) : derivativeSymbol k ^ 4 = ((kSq k ^ 2 : ℝ) : ℂ) := by
  simp only [derivativeSymbol, kSq, Fin.sum_univ_one]
  push_cast
  ring_nf
  simp [mul_assoc]

/-- Scalar evolution implies local current balance on each nonconstant mode. The
spatial average requires an independent momentum identity. -/
theorem scalar_current_balance_nonzero {w : Fn 1} (hw : VeeAssumption w)
    {W : ℝ → Fn 1} {ψ₀ : Wf N 1} {T : ℝ} {fermionic : Bool} (h0 : IsSymm fermionic ψ₀)
    (hW : ∀ t ∈ Icc 0 T, IsReal (W t) ∧ MemHs 0 (W t)) {ψ : ℝ → Wf N 1}
    (hψ : IsSolution w W ψ₀ T ψ) (k : Mom 1) (hk : k ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => paramagnetic (ψ u) k)
      (derivativeSymbol k ^ 3 * density (ψ t) k - internalForce w (ψ t) k -
        2 * appliedForce (density (ψ t)) (W t) k) (Icc 0 T) t := by
  have hz : derivativeSymbol k ≠ 0 := by
    have h := derivative_primitive (fun _ => 1) k
    simp only [hk, ↓reduceIte] at h
    exact fun e => by simp [e] at h
  have h := (force_balance_eq (by decide) hw h0 hW hψ k t ht).div_const (-derivativeSymbol k)
  have he u (hu : u ∈ Icc 0 T) :
      paramagnetic (ψ u) k = -divCurrent (ψ u) k / -derivativeSymbol k := by
    rw [← derivative_paramagnetic (hψ.1.1 u hu)]
    field_simp
  apply (h.congr he (he t ht)).congr_deriv
  apply (div_eq_iff (neg_ne_zero.mpr hz)).mpr
  rw [bilap, ← symbol_fourth, ← derivative_internalForce w (ψ t) k]
  linear_combination 2 * (derivative_appliedForce (density (ψ t)) (W t) k).symm

end DFT.Continuum.Torus.TimeDependent.Current.Ring
