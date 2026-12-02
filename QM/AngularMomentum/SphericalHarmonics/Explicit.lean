/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.Legendre
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import QM.AngularMomentum.SphericalHarmonics.Orthogonality

/-!
# Explicit spherical harmonics `Y_{l,m}` (Condon–Shortley phase)

Stage C of spherical harmonics (A4++). We define the spherical-coordinate point
`sphPoint θ φ = (sin θ cos φ, sin θ sin φ, cos θ) ∈ S²` and the explicit orthonormal solid
harmonic polynomials `Ylm l m : Poly3` via the `su(2)` lowering ladder from `(x + i y)^l` with the
Condon–Shortley phase `(-1)^l`:
`Ylm l m = ((-1)^l / (2^l l!)) √((2l + 1)/(4π) · (l + m)!/(l - m)!) · L₋^{l - m} (x + i y)^l`
for `|m| ≤ l`, and `0` for `|m| > l`.

We prove:
1. `Ylm l m ∈ harmonic l`, `Lz`, `Lp`, `Lm` ladder actions with strictly positive real matrix
   elements;
2. `Ylm_spherical`: exact agreement with NIST DLMF §14.30 Eq. (14.30.1) in terms of Rodrigues'
   associated Legendre function `ForMathlib.assocLegendre l m (cos θ)`;
3. `Ylm_orthonormal`: exact `L²(S², σ)` orthonormality (NIST DLMF §14.30 Eq. (14.30.8)), derived
   from the single highest-weight sphere integral `ForMathlib.integral_pow_xy_toSphere` and
   ladder adjointness `sphere_inner_Lm_eq_Lp`.

## Main definitions

* `QM.AngularMomentum.SphericalHarmonics.sphPoint`: spherical coordinates `(θ, φ) ↦ S2`.
* `QM.AngularMomentum.SphericalHarmonics.Ylm`: explicit solid harmonic polynomial `Y_l^m : Poly3`.

## Main results

* `sphPoint_apply_zero`, `sphPoint_apply_one`, `sphPoint_apply_two`.
* `Ylm_mem_harmonic`, `Ylm_of_lt`, `Lz_Ylm`, `Lp_Ylm`, `Lm_Ylm`.
* `Ylm_spherical`: spherical-coordinate formula (NIST DLMF 14.30.1).
* `Ylm_orthonormal`: `L²(S², σ)` orthonormality (NIST DLMF 14.30.8).
-/

namespace QM.AngularMomentum.SphericalHarmonics

open MeasureTheory MvPolynomial Complex

/-! ### Spherical coordinates on `S2` -/

/-- The unit sphere point `(sin θ cos φ, sin θ sin φ, cos θ) ∈ S2`. -/
noncomputable def sphPoint (θ φ : ℝ) : S2 :=
  ⟨⟨![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]⟩, by
    rw [mem_sphere_zero_iff_norm]
    set v : Space 3 := ⟨![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]⟩
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← Space.basis.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Space.basis_repr_apply, Real.norm_eq_abs, sq_abs]
      change (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 +
        (Real.cos θ) ^ 2 = 1
      have h1 : (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 =
          Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      rw [h1, Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg v]⟩

lemma sphPoint_apply_zero (θ φ : ℝ) : (sphPoint θ φ).1 0 = Real.sin θ * Real.cos φ := rfl
lemma sphPoint_apply_one (θ φ : ℝ) : (sphPoint θ φ).1 1 = Real.sin θ * Real.sin φ := rfl
lemma sphPoint_apply_two (θ φ : ℝ) : (sphPoint θ φ).1 2 = Real.cos θ := rfl

/-! ### Definition of `Ylm` and algebraic ladder relations -/

/-- Real normalisation prefactor of `L₋^{l - m} (x + iy)^l` in `Ylm l m`. -/
private noncomputable def YlmCoeff (l : ℕ) (m : ℤ) : ℝ :=
  (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ)) *
    Real.sqrt (((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
      ((Nat.factorial (l + m).toNat : ℝ) / (Nat.factorial (l - m).toNat : ℝ)))

/-- The explicit solid harmonic polynomial `Y_l^m(x, y, z)` (Condon–Shortley phase convention),
equal to `0` when `|m| > l`. -/
noncomputable def Ylm (l : ℕ) (m : ℤ) : Poly3 :=
  if |m| ≤ (l : ℤ) then
    ((YlmCoeff l m : ℝ) : ℂ) • ((Lm : Module.End ℂ Poly3) ^ (l - m).toNat) (xiy ^ l)
  else 0

private lemma Lm_pow_mem_harmonic (l k : ℕ) :
    ((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l) ∈ harmonic l := by
  induction k with
  | zero => simpa using hw_mem_harmonic l
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (L_mem_harmonic ih).2.1

private lemma LmH_pow_coe (l k : ℕ) (p : harmonic l) :
    (((LmH l ^ k) p : harmonic l) : Poly3) = ((Lm : Module.End ℂ Poly3) ^ k) (p : Poly3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, LmH_apply, ih]
    rfl

/-- The lowering ladder from `(x + iy)^l` stops after `2l` steps: `L₋^{2l+1} (x + iy)^l = 0`. -/
private lemma Lm_pow_two_mul_add_one_hw (l : ℕ) :
    ((Lm : Module.End ℂ Poly3) ^ (2 * l + 1)) (xiy ^ l) = 0 := by
  have h := isSU2_LH l
  obtain ⟨N, hN, hN1⟩ := h.exists_ladder_stop (LzH_hwH l) (hwH_ne_zero l)
  have h2 := h.two_m_eq (LpH_hwH l) (LzH_hwH l) hN hN1
  obtain rfl : N = 2 * l := by exact_mod_cast h2.symm
  have hcoe := congrArg Subtype.val hN1
  simpa only [IsSU2.ladder, LmH_pow_coe, hwH, Submodule.coe_zero] using hcoe

/-- `Ylm l m` is a harmonic homogeneous polynomial of degree `l`. -/
theorem Ylm_mem_harmonic (l : ℕ) (m : ℤ) : Ylm l m ∈ harmonic l := by
  unfold Ylm
  split_ifs
  · exact Submodule.smul_mem _ _ (Lm_pow_mem_harmonic l _)
  · exact Submodule.zero_mem _

/-- `Ylm l m = 0` outside `|m| ≤ l`. -/
theorem Ylm_of_lt (l : ℕ) (m : ℤ) (hm : l < m.natAbs) : Ylm l m = 0 := by
  unfold Ylm
  have hnot : ¬ |m| ≤ (l : ℤ) := by
    have h1 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
    omega
  rw [ite_eq_right hnot]

/-- `L_z Y_l^m = m Y_l^m`. -/
theorem Lz_Ylm (l : ℕ) (m : ℤ) : Lz (Ylm l m) = (m : ℂ) • Ylm l m := by
  unfold Ylm
  split_ifs with hm
  · rw [Derivation.map_smul]
    have hsz := isSU2_L.Sz_ladder (Lz_hw l) (l - m).toNat
    simp only [IsSU2.ladder] at hsz
    change ((YlmCoeff l m : ℝ) : ℂ) •
      (Lz : Module.End ℂ Poly3) (((Lm : Module.End ℂ Poly3) ^ (l - m).toNat) (xiy ^ l)) = _
    rw [hsz, smul_comm]
    congr 2
    have h1 : (((l - m).toNat : ℤ)) = (l : ℤ) - m := by
      have := abs_le.mp hm
      omega
    have h2 : (((l - m).toNat : ℕ) : ℂ) = (l : ℂ) - (m : ℂ) := by
      exact_mod_cast h1
    rw [h2]; ring
  · simp

/-- `L₋ Y_l^m = √((l + m)(l - m + 1)) Y_l^{m-1}` for `|m| ≤ l`. -/
theorem Lm_Ylm (l : ℕ) (m : ℤ) (hm : |m| ≤ (l : ℤ)) :
    Lm (Ylm l m) =
      (Real.sqrt (((l : ℝ) + m) * ((l : ℝ) - m + 1)) : ℂ) • Ylm l (m - 1) := by
  have habs := abs_le.mp hm
  rcases eq_or_lt_of_le habs.1 with hbot | hgt
  · -- Bottom of the ladder: `m = -l`, both sides vanish.
    have hm_eq : m = -(l : ℤ) := hbot.symm
    subst hm_eq
    have hsqrt : Real.sqrt (((l : ℝ) + (-(l : ℤ) : ℤ)) * ((l : ℝ) - (-(l : ℤ) : ℤ) + 1)) = 0 := by
      push_cast; simp
    rw [hsqrt, Complex.ofReal_zero, zero_smul]
    unfold Ylm
    rw [ite_eq_left hm, Derivation.map_smul]
    have hk : ((l : ℤ) - -(l : ℤ)).toNat = 2 * l := by omega
    rw [hk]
    have hstep : Lm (((Lm : Module.End ℂ Poly3) ^ (2 * l)) (xiy ^ l)) =
        ((Lm : Module.End ℂ Poly3) ^ (2 * l + 1)) (xiy ^ l) := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [hstep, Lm_pow_two_mul_add_one_hw l, smul_zero]
  · -- Interior of the ladder: `-l < m ≤ l`, so `|m - 1| ≤ l`.
    have hm1 : |m - 1| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    unfold Ylm
    rw [ite_eq_left hm, ite_eq_left hm1, Derivation.map_smul, smul_smul]
    have hk : (l - (m - 1)).toNat = (l - m).toNat + 1 := by omega
    rw [hk, pow_succ', mul_apply_eq_comp]
    change ((YlmCoeff l m : ℝ) : ℂ) • Lm (((Lm : Module.End ℂ Poly3) ^ (l - m).toNat) (xiy ^ l)) =
      _ • Lm (((Lm : Module.End ℂ Poly3) ^ (l - m).toNat) (xiy ^ l))
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    -- Prove the positive real scalar identity `YlmCoeff l m = √((l+m)(l-m+1)) * YlmCoeff l (m-1)`.
    unfold YlmCoeff
    have hlm_pos : (0 : ℝ) < (l : ℝ) + m := by exact_mod_cast (show (0 : ℤ) < l + m by omega)
    have hlmp_pos : (0 : ℝ) < (l : ℝ) - m + 1 := by
      exact_mod_cast (show (0 : ℤ) < l - m + 1 by omega)
    have hfac1 : (Nat.factorial (l + m).toNat : ℝ) =
        ((l : ℝ) + m) * (Nat.factorial (l + (m - 1)).toNat : ℝ) := by
      have h1 : (l + m).toNat = (l + (m - 1)).toNat + 1 := by omega
      rw [h1, Nat.factorial_succ]
      have h2 : (((l + (m - 1)).toNat + 1 : ℕ) : ℝ) = (l : ℝ) + m := by
        exact_mod_cast (show (((l + (m - 1)).toNat + 1 : ℕ) : ℤ) = l + m by omega)
      push_cast
      rw [← h2]; push_cast; ring
    have hfac2 : (Nat.factorial (l - (m - 1)).toNat : ℝ) =
        ((l : ℝ) - m + 1) * (Nat.factorial (l - m).toNat : ℝ) := by
      rw [hk, Nat.factorial_succ]
      have h2 : (((l - m).toNat + 1 : ℕ) : ℝ) = (l : ℝ) - m + 1 := by
        exact_mod_cast (show (((l - m).toNat + 1 : ℕ) : ℤ) = l - m + 1 by omega)
      push_cast
      rw [← h2]; push_cast; ring
    have hratio :
        (2 * (l : ℝ) + 1) / (4 * Real.pi) *
          ((Nat.factorial (l + m).toNat : ℝ) / (Nat.factorial (l - m).toNat : ℝ)) =
        (((l : ℝ) + m) * ((l : ℝ) - m + 1)) *
          ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
            ((Nat.factorial (l + (m - 1)).toNat : ℝ) /
              (Nat.factorial (l - (m - 1)).toNat : ℝ))) := by
      rw [hfac1, hfac2]
      have hne1 : (Nat.factorial (l - m).toNat : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (l : ℝ) - m + 1 ≠ 0 := hlmp_pos.ne'
      field_simp
    rw [hratio, Real.sqrt_mul (mul_nonneg hlm_pos.le hlmp_pos.le)]
    ring

/-- `L₊ Y_l^m = √((l - m)(l + m + 1)) Y_l^{m+1}` for `|m| ≤ l`. -/
theorem Lp_Ylm (l : ℕ) (m : ℤ) (hm : |m| ≤ (l : ℤ)) :
    Lp (Ylm l m) =
      (Real.sqrt (((l : ℝ) - m) * ((l : ℝ) + m + 1)) : ℂ) • Ylm l (m + 1) := by
  have habs := abs_le.mp hm
  rcases eq_or_lt_of_le habs.2 with htop | hlt
  · -- Top of the ladder: `m = l`, both sides vanish.
    subst htop
    have hsqrt : Real.sqrt (((l : ℝ) - (l : ℤ)) * ((l : ℝ) + (l : ℤ) + 1)) = 0 := by
      push_cast; simp
    rw [hsqrt, Complex.ofReal_zero, zero_smul]
    unfold Ylm
    rw [ite_eq_left hm, Derivation.map_smul, sub_self, Int.toNat_zero, pow_zero, one_apply_eq_self,
      Lp_hw, smul_zero]
  · -- Interior of the ladder: `-l ≤ m < l`, so `|m + 1| ≤ l`.
    have hm1 : |m + 1| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    unfold Ylm
    rw [ite_eq_left hm, ite_eq_left hm1, Derivation.map_smul, smul_smul]
    have hk : (l - m).toNat = (l - (m + 1)).toNat + 1 := by omega
    rw [hk]
    have hsp := isSU2_L.Sp_ladder_succ (Lp_hw l) (Lz_hw l) (l - (m + 1)).toNat
    simp only [IsSU2.ladder] at hsp
    change ((YlmCoeff l m : ℝ) : ℂ) •
      (Lp : Module.End ℂ Poly3)
        (((Lm : Module.End ℂ Poly3) ^ ((l - (m + 1)).toNat + 1)) (xiy ^ l)) = _
    rw [hsp, smul_smul]
    congr 1
    have hlm_pos : (0 : ℝ) < (l : ℝ) - m := by exact_mod_cast (show (0 : ℤ) < l - m by omega)
    have hlmp_pos : (0 : ℝ) < (l : ℝ) + m + 1 := by
      exact_mod_cast (show (0 : ℤ) < l + m + 1 by omega)
    have hprod :
        ((((l - (m + 1)).toNat : ℂ) + 1) * (2 * (l : ℂ) - ((l - (m + 1)).toNat : ℂ))) =
        ((((l : ℝ) - m) * ((l : ℝ) + m + 1) : ℝ) : ℂ) := by
      have h1 : (((l - (m + 1)).toNat : ℕ) : ℤ) = l - m - 1 := by omega
      have h2 : (((l - (m + 1)).toNat : ℕ) : ℂ) = (l : ℂ) - m - 1 := by exact_mod_cast h1
      rw [h2]; push_cast; ring
    rw [hprod, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    unfold YlmCoeff
    have hfac1 : (Nat.factorial (l + (m + 1)).toNat : ℝ) =
        ((l : ℝ) + m + 1) * (Nat.factorial (l + m).toNat : ℝ) := by
      have h1 : (l + (m + 1)).toNat = (l + m).toNat + 1 := by omega
      rw [h1, Nat.factorial_succ]
      have h2 : (((l + m).toNat + 1 : ℕ) : ℝ) = (l : ℝ) + m + 1 := by
        exact_mod_cast (show (((l + m).toNat + 1 : ℕ) : ℤ) = l + m + 1 by omega)
      push_cast; rw [← h2]; push_cast; ring
    have hfac2 : (Nat.factorial (l - m).toNat : ℝ) =
        ((l : ℝ) - m) * (Nat.factorial (l - (m + 1)).toNat : ℝ) := by
      rw [hk, Nat.factorial_succ]
      have h2 : (((l - (m + 1)).toNat + 1 : ℕ) : ℝ) = (l : ℝ) - m := by
        exact_mod_cast (show (((l - (m + 1)).toNat + 1 : ℕ) : ℤ) = l - m by omega)
      push_cast; rw [← h2]; push_cast; ring
    have hratio :
        (2 * (l : ℝ) + 1) / (4 * Real.pi) *
          ((Nat.factorial (l + (m + 1)).toNat : ℝ) /
            (Nat.factorial (l - (m + 1)).toNat : ℝ)) =
        (((l : ℝ) - m) * ((l : ℝ) + m + 1)) *
          ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
            ((Nat.factorial (l + m).toNat : ℝ) / (Nat.factorial (l - m).toNat : ℝ))) := by
      rw [hfac1, hfac2]
      have hne1 : (Nat.factorial (l - (m + 1)).toNat : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (l : ℝ) - m ≠ 0 := hlm_pos.ne'
      field_simp
    have hnn : 0 ≤ ((l : ℝ) - m) * ((l : ℝ) + m + 1) := mul_nonneg hlm_pos.le hlmp_pos.le
    rw [hratio, Real.sqrt_mul hnn]
    have hsq : Real.sqrt (((l : ℝ) - m) * ((l : ℝ) + m + 1)) *
        Real.sqrt (((l : ℝ) - m) * ((l : ℝ) + m + 1)) =
        ((l : ℝ) - m) * ((l : ℝ) + m + 1) := Real.mul_self_sqrt hnn
    calc (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ)) *
          Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
            ((Nat.factorial (l + m).toNat : ℝ) / (Nat.factorial (l - m).toNat : ℝ))) *
          (((l : ℝ) - m) * ((l : ℝ) + m + 1))
        = (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ)) *
          Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
            ((Nat.factorial (l + m).toNat : ℝ) / (Nat.factorial (l - m).toNat : ℝ))) *
          (Real.sqrt (((l : ℝ) - m) * ((l : ℝ) + m + 1)) *
            Real.sqrt (((l : ℝ) - m) * ((l : ℝ) + m + 1))) := by rw [hsq]
      _ = _ := by ring

/-! ### Spherical-coordinate action of `Lm` and proof of `Ylm_spherical` -/

/-- Evaluation of a polynomial at `sphPoint θ φ`. -/
private noncomputable def sphEval (p : Poly3) (θ φ : ℝ) : ℂ :=
  sphRestrict p (sphPoint θ φ)

private lemma sphEval_C (c : ℂ) (θ φ : ℝ) : sphEval (C c) θ φ = c := by
  simp [sphEval, sphRestrict_apply]

private lemma sphEval_add (p q : Poly3) (θ φ : ℝ) :
    sphEval (p + q) θ φ = sphEval p θ φ + sphEval q θ φ := by
  simp [sphEval, sphRestrict_apply]

private lemma sphEval_mul (p q : Poly3) (θ φ : ℝ) :
    sphEval (p * q) θ φ = sphEval p θ φ * sphEval q θ φ := by
  simp [sphEval, sphRestrict_apply]

private lemma sphEval_X0 (θ φ : ℝ) :
    sphEval (X 0) θ φ = ((Real.sin θ * Real.cos φ : ℝ) : ℂ) := by
  simp [sphEval, sphRestrict_apply, sphPoint_apply_zero]

private lemma sphEval_X1 (θ φ : ℝ) :
    sphEval (X 1) θ φ = ((Real.sin θ * Real.sin φ : ℝ) : ℂ) := by
  simp [sphEval, sphRestrict_apply, sphPoint_apply_one]

private lemma sphEval_X2 (θ φ : ℝ) :
    sphEval (X 2) θ φ = ((Real.cos θ : ℝ) : ℂ) := by
  simp [sphEval, sphRestrict_apply, sphPoint_apply_two]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  h.ofReal_comp

/-- Differential action of `L₋` in spherical coordinates `(θ, φ)` for `sin θ ≠ 0`:
`L₋ = e^{-i φ} (-∂_θ + i cot θ ∂_φ)`. -/
private lemma hasDerivAt_sphEval_Lm (p : Poly3) (θ φ : ℝ) (hsin : Real.sin θ ≠ 0) :
    ∃ dθ dφ : ℂ,
      HasDerivAt (fun t => sphEval p t φ) dθ θ ∧
      HasDerivAt (fun ψ => sphEval p θ ψ) dφ φ ∧
      sphEval (Lm p) θ φ =
        Complex.exp (-Complex.I * (φ : ℂ)) *
          (-dθ + Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * dφ) := by
  have hX : ∀ k : Fin 3,
      ∃ dθ dφ : ℂ,
        HasDerivAt (fun t => sphEval (X k) t φ) dθ θ ∧
        HasDerivAt (fun ψ => sphEval (X k) θ ψ) dφ φ ∧
        sphEval (Lm (X k)) θ φ =
          Complex.exp (-Complex.I * (φ : ℂ)) *
            (-dθ + Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * dφ) := by
    intro k
    have hexp_neg : Complex.exp (-Complex.I * (φ : ℂ)) =
        (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
      have h := Complex.exp_mul_I (-(φ : ℂ))
      rw [show -(φ : ℂ) * Complex.I = -Complex.I * (φ : ℂ) by ring] at h
      rw [h, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hexp_cancel : Complex.exp (-Complex.I * (φ : ℂ)) *
        ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) = 1 := by
      rw [hexp_neg]
      have hsc : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq φ
      linear_combination hsc - (Real.sin φ : ℂ) ^ 2 * Complex.I_sq
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
    fin_cases k
    · change ∃ dθ dφ : ℂ,
          HasDerivAt (fun t => sphEval (X 0) t φ) dθ θ ∧
          HasDerivAt (fun ψ => sphEval (X 0) θ ψ) dφ φ ∧
          sphEval (Lm (X 0)) θ φ =
            Complex.exp (-Complex.I * (φ : ℂ)) *
              (-dθ + Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * dφ)
      refine ⟨((Real.cos θ * Real.cos φ : ℝ) : ℂ),
          ((-(Real.sin θ * Real.sin φ) : ℝ) : ℂ), ?_, ?_, ?_⟩
      · simpa only [sphEval_X0] using
          hasDerivAt_ofReal_comp ((Real.hasDerivAt_sin θ).mul_const (Real.cos φ))
      · have h := (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
        simpa only [sphEval_X0, mul_neg] using hasDerivAt_ofReal_comp h
      · have hLm : Lm (X 0) = -X 2 := by simpa using Lm_X 0
        rw [hLm]
        simp only [sphEval, map_neg, ContinuousMap.neg_apply, sphRestrict_apply, eval_X,
          sphPoint_apply_two, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
        have h1 : -((Real.cos θ : ℂ) * (Real.cos φ : ℂ)) +
            Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
              -((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
            -(Real.cos θ : ℂ) * ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by
          field_simp; ring
        rw [h1]
        linear_combination (Real.cos θ : ℂ) * hexp_cancel
    · change ∃ dθ dφ : ℂ,
          HasDerivAt (fun t => sphEval (X 1) t φ) dθ θ ∧
          HasDerivAt (fun ψ => sphEval (X 1) θ ψ) dφ φ ∧
          sphEval (Lm (X 1)) θ φ =
            Complex.exp (-Complex.I * (φ : ℂ)) *
              (-dθ + Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * dφ)
      refine ⟨((Real.cos θ * Real.sin φ : ℝ) : ℂ),
          ((Real.sin θ * Real.cos φ : ℝ) : ℂ), ?_, ?_, ?_⟩
      · simpa only [sphEval_X1] using
          hasDerivAt_ofReal_comp ((Real.hasDerivAt_sin θ).mul_const (Real.sin φ))
      · simpa only [sphEval_X1] using
          hasDerivAt_ofReal_comp ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ))
      · have hLm : Lm (X 1) = I • X 2 := by simpa using Lm_X 1
        rw [hLm]
        simp only [sphEval, map_smul, ContinuousMap.smul_apply, smul_eq_mul, sphRestrict_apply,
          eval_X, sphPoint_apply_two, Complex.ofReal_mul, Complex.ofReal_div]
        have h1 : -((Real.cos θ : ℂ) * (Real.sin φ : ℂ)) +
            Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
              ((Real.sin θ : ℂ) * (Real.cos φ : ℂ)) =
            Complex.I * (Real.cos θ : ℂ) *
              ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by
          field_simp
          linear_combination -(Real.cos θ : ℂ) * (Real.sin φ : ℂ) * Complex.I_sq
        rw [h1]
        linear_combination -Complex.I * (Real.cos θ : ℂ) * hexp_cancel
    · change ∃ dθ dφ : ℂ,
          HasDerivAt (fun t => sphEval (X 2) t φ) dθ θ ∧
          HasDerivAt (fun ψ => sphEval (X 2) θ ψ) dφ φ ∧
          sphEval (Lm (X 2)) θ φ =
            Complex.exp (-Complex.I * (φ : ℂ)) *
              (-dθ + Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * dφ)
      refine ⟨((-Real.sin θ : ℝ) : ℂ), 0, ?_, ?_, ?_⟩
      · simpa only [sphEval_X2] using hasDerivAt_ofReal_comp (Real.hasDerivAt_cos θ)
      · simpa only [sphEval_X2] using hasDerivAt_const φ ((Real.cos θ : ℝ) : ℂ)
      · have hLm : Lm (X 2) = X 0 - I • X 1 := by simpa using Lm_X 2
        rw [hLm]
        simp only [sphEval, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          smul_eq_mul, sphRestrict_apply, eval_X, sphPoint_apply_zero, sphPoint_apply_one,
          hexp_neg]
        push_cast
        ring
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simpa only [sphEval_C] using hasDerivAt_const θ c
    · simpa only [sphEval_C] using hasDerivAt_const φ c
    · simp [sphEval]
  | add p q hp hq =>
    obtain ⟨dθp, dφp, hθp, hφp, hLmp⟩ := hp
    obtain ⟨dθq, dφq, hθq, hφq, hLmq⟩ := hq
    refine ⟨dθp + dθq, dφp + dφq, ?_, ?_, ?_⟩
    · simp only [sphEval_add]; exact hθp.add hθq
    · simp only [sphEval_add]; exact hφp.add hφq
    · rw [map_add, sphEval_add, hLmp, hLmq]
      ring
  | mul_X p k hp =>
    obtain ⟨dθp, dφp, hθp, hφp, hLmp⟩ := hp
    obtain ⟨dθk, dφk, hθk, hφk, hLmk⟩ := hX k
    refine ⟨dθp * sphEval (X k) θ φ + sphEval p θ φ * dθk,
        dφp * sphEval (X k) θ φ + sphEval p θ φ * dφk, ?_, ?_, ?_⟩
    · simp only [sphEval_mul]; exact hθp.mul hθk
    · simp only [sphEval_mul]; exact hφp.mul hφk
    · rw [Derivation.leibniz, sphEval_add, smul_eq_mul, smul_eq_mul, sphEval_mul, sphEval_mul,
        hLmp, hLmk]
      ring

/-- Exact formula for `(L₋^k (x + iy)^l)(θ, φ)` on `θ ∈ (0, π)`. -/
private lemma sphEval_Lm_pow_hw (l k : ℕ) (θ φ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    sphEval (((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l)) θ φ =
      (((Real.sin θ) ^ ((k : ℤ) - (l : ℤ)) *
        (Polynomial.derivative^[k] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l)).eval
          (Real.cos θ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
  induction k generalizing θ φ with
  | zero =>
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    have hxiy : sphEval xiy θ φ =
        (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [xiy]
      simp only [sphEval, map_add, map_mul, ContinuousMap.add_apply, sphRestrict_apply,
        eval_X, eval_C]
      rw [sphPoint_apply_zero, sphPoint_apply_one]
      have h := Complex.exp_mul_I (φ : ℂ)
      rw [mul_comm (φ : ℂ) Complex.I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
      rw [h]
      simp only [Complex.ofReal_mul]
      ring
    simp only [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq, Nat.cast_zero,
      zero_sub, sub_zero]
    change sphEval (xiy ^ l) θ φ = _
    have hpow : sphEval (xiy ^ l) θ φ = (sphEval xiy θ φ) ^ l := by
      simp [sphEval, sphRestrict_pow]
    rw [hpow, hxiy, mul_pow, ← Complex.exp_nat_mul]
    have hcos : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l).eval (Real.cos θ) =
        (Real.sin θ) ^ (2 * l) := by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        pow_mul]
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
    rw [hcos]
    have hreal : (Real.sin θ) ^ (-(l : ℤ)) * (Real.sin θ) ^ (2 * l) = (Real.sin θ) ^ l := by
      rw [zpow_neg, zpow_natCast, show 2 * l = l + l by omega, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero l hsin_ne), one_mul]
    rw [hreal]
    push_cast
    congr 2
    ring
  | succ k ih =>
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    set pk : Polynomial ℝ := Polynomial.derivative^[k] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l)
    set m : ℤ := (l : ℤ) - (k : ℤ)
    obtain ⟨dθ, dφ, hθ, hφ, hLm⟩ :=
      hasDerivAt_sphEval_Lm (((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l)) θ φ hsin_ne
    -- Compute the `θ`- and `φ`-derivatives of the inductive RHS at `(θ, φ)`.
    let gθ : ℝ → ℂ := fun t =>
      (((Real.sin t) ^ (-m) * pk.eval (Real.cos t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
    let gφ : ℝ → ℂ := fun ψ =>
      (((Real.sin θ) ^ (-m) * pk.eval (Real.cos θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ))
    have heqθ :
        (fun t => sphEval (((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l)) t φ) =ᶠ[nhds θ] gθ := by
      filter_upwards [Ioo_mem_nhds hθ0 hθπ] with t ht
      have h1 := ih t φ ht.1 ht.2
      simpa only [gθ, m, pk, neg_sub] using h1
    have heqφ : (fun ψ => sphEval (((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l)) θ ψ) = gφ := by
      funext ψ
      have h1 := ih θ ψ hθ0 hθπ
      simpa only [gφ, m, pk, neg_sub] using h1
    -- `θ`-derivative of `gθ`:
    have hd_sinpow : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (-m))
        (((-m : ℤ) : ℝ) * (Real.sin θ) ^ (-m - 1) * Real.cos θ) θ := by
      have hcomp := (hasDerivAt_zpow (-m) (Real.sin θ) (Or.inl hsin_ne)).comp θ
        (Real.hasDerivAt_sin θ)
      have hmul : (((-m : ℤ) : ℝ) * Real.sin θ ^ (-m - 1)) * Real.cos θ =
          ((-m : ℤ) : ℝ) * Real.sin θ ^ (-m - 1) * Real.cos θ := rfl
      exact hcomp
    have hd_pk : HasDerivAt (fun t : ℝ => pk.eval (Real.cos t))
        (pk.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
      (pk.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hd_real : HasDerivAt (fun t : ℝ => (Real.sin t) ^ (-m) * pk.eval (Real.cos t))
        ((((-m : ℤ) : ℝ) * (Real.sin θ) ^ (-m - 1) * Real.cos θ) * pk.eval (Real.cos θ) +
          (Real.sin θ) ^ (-m) * (pk.derivative.eval (Real.cos θ) * (-Real.sin θ))) θ :=
      hd_sinpow.mul hd_pk
    have hd_gθ : HasDerivAt gθ
        ((((((-m : ℤ) : ℝ) * (Real.sin θ) ^ (-m - 1) * Real.cos θ) * pk.eval (Real.cos θ) +
          (Real.sin θ) ^ (-m) * (pk.derivative.eval (Real.cos θ) * (-Real.sin θ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) θ :=
      (hasDerivAt_ofReal_comp hd_real).mul_const _
    -- `φ`-derivative of `gφ`:
    have hd_exp : HasDerivAt (fun ψ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (ψ : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ))) φ := by
      have hlin : HasDerivAt (fun ψ : ℝ => Complex.I * (m : ℂ) * (ψ : ℂ))
          (Complex.I * (m : ℂ)) φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (m : ℂ))
      exact hlin.cexp
    have hd_gφ : HasDerivAt gφ
        ((((Real.sin θ) ^ (-m) * pk.eval (Real.cos θ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ)))) φ :=
      hd_exp.const_mul _
    have hdθ_eq : dθ =
        ((((((-m : ℤ) : ℝ) * (Real.sin θ) ^ (-m - 1) * Real.cos θ) * pk.eval (Real.cos θ) +
          (Real.sin θ) ^ (-m) * (pk.derivative.eval (Real.cos θ) * (-Real.sin θ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) :=
      (hθ.congr_of_eventuallyEq heqθ.symm).unique hd_gθ
    have hdφ_eq : dφ =
        ((((Real.sin θ) ^ (-m) * pk.eval (Real.cos θ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ)))) := by
      rw [heqφ] at hφ
      exact hφ.unique hd_gφ
    -- Plug into `hLm` and watch the `±m` terms cancel.
    rw [pow_succ', mul_apply_eq_comp]
    change sphEval (Lm (((Lm : Module.End ℂ Poly3) ^ k) (xiy ^ l))) θ φ = _
    rw [hLm, hdθ_eq, hdφ_eq]
    have hz1 : (Real.sin θ) ^ (-m - 1) * Real.sin θ = (Real.sin θ) ^ (-m) := by
      rw [← zpow_add_one₀ hsin_ne, sub_add_cancel]
    have hz2 : (Real.sin θ) ^ (-m) * Real.sin θ = (Real.sin θ) ^ (((k + 1 : ℕ) : ℤ) - (l : ℤ)) := by
      rw [← zpow_add_one₀ hsin_ne]
      congr 1
      simp only [m]; push_cast; ring
    have hexp_shift : Complex.exp (-Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * (((l : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [m]; push_cast; ring
    have hpk_succ : (Polynomial.derivative^[k + 1] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l)) =
        pk.derivative := Function.iterate_succ_apply' _ _ _
    rw [hpk_succ]
    have hsinC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin_ne
    have hz1C : ((Real.sin θ) ^ (-m - 1) : ℂ) * (Real.sin θ : ℂ) = ((Real.sin θ) ^ (-m) : ℂ) := by
      exact_mod_cast hz1
    have hz2C : ((Real.sin θ) ^ (-m) : ℂ) * (Real.sin θ : ℂ) =
        ((Real.sin θ) ^ (((k + 1 : ℕ) : ℤ) - (l : ℤ)) : ℂ) := by
      exact_mod_cast hz2
    have hcancel :
        -((((( -m : ℤ) : ℝ) * (Real.sin θ) ^ (-m - 1) * Real.cos θ) * pk.eval (Real.cos θ) +
            (Real.sin θ) ^ (-m) * (pk.derivative.eval (Real.cos θ) * (-Real.sin θ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) +
        Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) *
          ((((Real.sin θ) ^ (-m) * pk.eval (Real.cos θ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ)))) =
        ((((Real.sin θ) ^ (((k + 1 : ℕ) : ℤ) - (l : ℤ)) *
          pk.derivative.eval (Real.cos θ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_zpow, Complex.ofReal_intCast, Int.cast_neg]
      rw [← hz2C]
      have hdiv : ((Real.sin θ) ^ (-m) : ℂ) / (Real.sin θ : ℂ) = ((Real.sin θ) ^ (-m - 1) : ℂ) := by
        rw [div_eq_iff hsinC, hz1C]
      set pv : ℂ := ((pk.eval (Real.cos θ) : ℝ) : ℂ)
      set pdv : ℂ := ((pk.derivative.eval (Real.cos θ) : ℝ) : ℂ)
      calc -((-(m : ℂ) * ((Real.sin θ) ^ (-m - 1) : ℂ) * (Real.cos θ : ℂ) * pv +
              ((Real.sin θ) ^ (-m) : ℂ) * (pdv * -(Real.sin θ : ℂ)))) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) +
          Complex.I * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
            (((Real.sin θ) ^ (-m) : ℂ) * pv *
              (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ))))
          = (((m : ℂ) * ((Real.sin θ) ^ (-m - 1) : ℂ) * (Real.cos θ : ℂ) * pv) +
              (Complex.I * Complex.I) * (m : ℂ) *
                (((Real.sin θ) ^ (-m) : ℂ) / (Real.sin θ : ℂ)) * (Real.cos θ : ℂ) * pv +
              ((Real.sin θ) ^ (-m) : ℂ) * (Real.sin θ : ℂ) * pdv) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by ring
        _ = ((Real.sin θ) ^ (-m) : ℂ) * (Real.sin θ : ℂ) * pdv *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
          rw [hdiv, Complex.I_mul_I]; ring
    rw [← neg_mul]
    calc Complex.exp (-Complex.I * (φ : ℂ)) * _
        = Complex.exp (-Complex.I * (φ : ℂ)) *
          (((((Real.sin θ) ^ (((k + 1 : ℕ) : ℤ) - (l : ℤ)) *
            pk.derivative.eval (Real.cos θ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by rw [hcancel]
      _ = ((((Real.sin θ) ^ (((k + 1 : ℕ) : ℤ) - (l : ℤ)) *
            pk.derivative.eval (Real.cos θ) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by ring
      _ = _ := by rw [hexp_shift]

/-- `D^k ((1 - X²)^l) = (-1)^l · D^k ((X² - 1)^l)`. -/
private lemma iterate_derivative_one_sub_sq_pow (l k : ℕ) :
    Polynomial.derivative^[k] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l) =
      Polynomial.C ((-1 : ℝ) ^ l) *
        Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l) := by
  have h0 : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ l =
      Polynomial.C ((-1 : ℝ) ^ l) * (Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l := by
    rw [show (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      Polynomial.C (-1 : ℝ) * (Polynomial.X ^ 2 - 1) by simp, mul_pow, ← map_pow]
  rw [h0]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Polynomial.derivative_C_mul]

/-- **Spherical-coordinate formula for `Ylm`** (NIST DLMF §14.30 Eq. (14.30.1)):
on `0 ≤ θ ≤ π`, `Y_l^m(θ, φ) = √(((2l + 1)/(4π)) · ((l - m)!/(l + m)!)) P_l^m(cos θ) e^{i m φ}`. -/
theorem Ylm_spherical (l : ℕ) (m : ℤ) (hm : |m| ≤ (l : ℤ)) (θ φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    sphRestrict (Ylm l m) (sphPoint θ φ) =
      ((Real.sqrt
          (((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
            ((Nat.factorial (l - m).toNat : ℝ) / (Nat.factorial (l + m).toNat : ℝ))) *
          ForMathlib.assocLegendre l m (Real.cos θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  -- Both sides are continuous in `θ : ℝ`; prove equality on `(0, π)` and extend by continuity.
  let lhs : ℝ → ℂ := fun t => sphRestrict (Ylm l m) (sphPoint t φ)
  let rhs : ℝ → ℂ := fun t =>
    ((Real.sqrt
        (((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
          ((Nat.factorial (l - m).toNat : ℝ) / (Nat.factorial (l + m).toNat : ℝ))) *
        ForMathlib.assocLegendre l m (Real.cos t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  have hcont_lhs : Continuous lhs := by
    refine (sphRestrict (Ylm l m)).continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    -- `sphPoint · φ` is continuous into `Space 3` (check via `Space.basis.repr`).
    rw [← Space.basis.repr.toHomeomorph.comp_continuous_iff]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun t : ℝ => Real.sin t * Real.cos φ; fun_prop
    · change Continuous fun t : ℝ => Real.sin t * Real.sin φ; fun_prop
    · change Continuous fun t : ℝ => Real.cos t; fun_prop
  have hcont_leg : Continuous (fun t : ℝ => ForMathlib.assocLegendre l m (Real.cos t)) := by
    unfold ForMathlib.assocLegendre
    split_ifs <;> fun_prop
  have hcont_rhs : Continuous rhs := by
    refine (Complex.continuous_ofReal.comp (continuous_const.mul hcont_leg)).mul continuous_const
  have hIoo : Set.EqOn lhs rhs (Set.Ioo 0 Real.pi) := by
    intro t ht
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hsin_ne : Real.sin t ≠ 0 := hsin_pos.ne'
    have hsqrt_sin : Real.sqrt (1 - Real.cos t ^ 2) = Real.sin t := by
      rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
        Real.sqrt_sq hsin_pos.le]
    have habs := abs_le.mp hm
    have hkm : ((l - m).toNat : ℤ) - (l : ℤ) = -m := by omega
    have hlm_eq : ((l : ℤ) - ((l - m).toNat : ℤ)) = m := by omega
    simp only [lhs, rhs]
    unfold Ylm
    rw [ite_eq_left hm, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    change ((YlmCoeff l m : ℝ) : ℂ) *
        sphEval (((Lm : Module.End ℂ Poly3) ^ (l - m).toNat) (xiy ^ l)) t φ = _
    rw [sphEval_Lm_pow_hw l (l - m).toNat t φ ht.1 ht.2, hkm, hlm_eq,
      iterate_derivative_one_sub_sq_pow, Polynomial.eval_mul, Polynomial.eval_C]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    -- Pure real identity between `YlmCoeff l m * (sin t)^(-m) * (-1)^l * D^{l-m}((X²-1)^l)(cos t)`
    -- and `√((2l+1)/(4π) * (l-m)!/(l+m)!) * assocLegendre l m (cos t)`.
    unfold YlmCoeff
    have hsign_cancel : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
      rw [← mul_pow]; norm_num
    set c_pi : ℝ := (2 * (l : ℝ) + 1) / (4 * Real.pi)
    have hc_pi_nn : 0 ≤ c_pi := by positivity
    have hfac_p_pos : (0 : ℝ) < (Nat.factorial (l + m).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_m_pos : (0 : ℝ) < (Nat.factorial (l - m).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l * (Nat.factorial l : ℝ) := by positivity
    rcases le_or_gt (0 : ℤ) m with hm_nn | hm_neg
    · -- Case `0 ≤ m ≤ l`: write `m = (j : ℤ)` with `j ≤ l` and apply `rodrigues_poly_identity`.
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm_nn
      have hj : j ≤ l := by omega
      rw [ForMathlib.assocLegendre_eq_polyDeriv l j hj (Real.cos t), hsqrt_sin]
      have hlj1 : (l - (j : ℤ)).toNat = l - j := by omega
      have hlj2 : (l + (j : ℤ)).toNat = l + j := by omega
      rw [hlj1, hlj2]
      have hrod := congrArg (Polynomial.eval (Real.cos t))
        (ForMathlib.rodrigues_poly_identity l j hj)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] at hrod
      have hcos_sin : Real.cos t ^ 2 - 1 = -(Real.sin t ^ 2) := by
        linarith [Real.sin_sq_add_cos_sq t]
      rw [hcos_sin, neg_eq_neg_one_mul, mul_pow] at hrod
      have hsin_pow : (Real.sin t) ^ (-(j : ℤ)) * ((Real.sin t ^ 2) ^ j) = (Real.sin t) ^ j := by
        rw [zpow_neg, zpow_natCast, ← pow_mul, show 2 * j = j + j by omega, pow_add,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hsin_ne), one_mul]
      have hfac_ratio :
          Real.sqrt (c_pi * ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) =
          Real.sqrt (c_pi * ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) *
            ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ)) := by
        have hpos1 : (0 : ℝ) < (Nat.factorial (l + j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hpos2 : (0 : ℝ) < (Nat.factorial (l - j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hdiv_pos : (0 : ℝ) < (Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ) :=
          div_pos hpos1 hpos2
        conv_rhs => rw [← Real.sqrt_sq hdiv_pos.le, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      rw [hfac_ratio]
      calc (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ)) *
            (Real.sqrt (c_pi * ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) *
              ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) *
            ((Real.sin t) ^ (-(j : ℤ)) *
              ((-1 : ℝ) ^ l *
                (Polynomial.derivative^[l - j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                  (Real.cos t)))
          = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) *
            (Real.sqrt (c_pi * ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) /
              ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
            (Real.sin t) ^ (-(j : ℤ)) *
            (((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ)) *
              (Polynomial.derivative^[l - j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                (Real.cos t)) := by ring
        _ = (Real.sqrt (c_pi * ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) /
              ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) *
            ((Real.sin t) ^ (-(j : ℤ)) * (Real.sin t ^ 2) ^ j) *
            ((-1 : ℝ) ^ j *
              (Polynomial.derivative^[l + j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                (Real.cos t)) := by rw [hsign_cancel, one_mul, hrod]; ring
        _ = _ := by rw [hsin_pow]; ring
    · -- Case `-l ≤ m < 0`: write `m = -(j : ℤ)` with `0 < j ≤ l`.
      obtain ⟨j, hj_eq⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -m by omega)
      have hm_eq : m = -(j : ℤ) := by omega
      subst hm_eq
      have hj : j ≤ l := by omega
      rw [ForMathlib.assocLegendre_neg l j hj (Real.cos t),
        ForMathlib.assocLegendre_eq_polyDeriv l j hj (Real.cos t), hsqrt_sin]
      have hlj1 : (l - -(j : ℤ)).toNat = l + j := by omega
      have hlj2 : (l + -(j : ℤ)).toNat = l - j := by omega
      rw [hlj1, hlj2]
      have hsign_j : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      have hzpow_j : (Real.sin t) ^ (- -(j : ℤ)) = (Real.sin t) ^ j := by
        rw [neg_neg, zpow_natCast]
      rw [hzpow_j]
      have hfac_ratio :
          Real.sqrt (c_pi * ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) =
          Real.sqrt (c_pi * ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) *
            ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ)) := by
        have hpos1 : (0 : ℝ) < (Nat.factorial (l - j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hpos2 : (0 : ℝ) < (Nat.factorial (l + j) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hdiv_pos : (0 : ℝ) < (Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ) :=
          div_pos hpos1 hpos2
        conv_rhs => rw [← Real.sqrt_sq hdiv_pos.le, ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
      rw [hfac_ratio]
      calc (-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ)) *
            (Real.sqrt (c_pi * ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) *
              ((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ))) *
            ((Real.sin t) ^ j *
              ((-1 : ℝ) ^ l *
                (Polynomial.derivative^[l + j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                  (Real.cos t)))
          = ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) *
            (Real.sqrt (c_pi * ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) *
              (((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ)) *
                ((1 / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) * (Real.sin t) ^ j *
                  (Polynomial.derivative^[l + j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                    (Real.cos t)))) := by ring
        _ = Real.sqrt (c_pi * ((Nat.factorial (l + j) : ℝ) / (Nat.factorial (l - j) : ℝ))) *
            (((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              (((Nat.factorial (l - j) : ℝ) / (Nat.factorial (l + j) : ℝ)) *
                ((1 / ((2 : ℝ) ^ l * (Nat.factorial l : ℝ))) * (Real.sin t) ^ j *
                  (Polynomial.derivative^[l + j] ((Polynomial.X ^ 2 - 1 : Polynomial ℝ) ^ l)).eval
                    (Real.cos t)))) := by rw [hsign_cancel, hsign_j]; ring
        _ = _ := by ring
  have hcl : Set.EqOn lhs rhs (closure (Set.Ioo 0 Real.pi)) :=
    hIoo.closure hcont_lhs hcont_rhs
  rw [closure_Ioo Real.pi_pos.ne] at hcl
  exact hcl ⟨hθ0, hθπ⟩

/-! ### `L²(S², σ)` orthonormality of `Ylm` -/

/-- Highest-weight `L²(S², σ)` norm: `∫_{S²} |Y_l^l|² dσ = 1`. -/
private lemma Ylm_norm_sq_top (l : ℕ) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l (l : ℤ)) ω) *
      sphRestrict (Ylm l (l : ℤ)) ω ∂σ = 1 := by
  have hml : |(l : ℤ)| ≤ (l : ℤ) := by simp
  unfold Ylm
  rw [ite_eq_left hml]
  simp only [sub_self, Int.toNat_zero, pow_zero, one_apply_eq_self, map_smul,
    ContinuousMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hint : ∀ ω : S2,
      ((YlmCoeff l l : ℝ) : ℂ) * starRingEnd ℂ (sphRestrict (xiy ^ l) ω) *
        (((YlmCoeff l l : ℝ) : ℂ) * sphRestrict (xiy ^ l) ω) =
      (((YlmCoeff l l) ^ 2 : ℝ) : ℂ) *
        (((((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l : ℝ) : ℂ)) := by
    intro ω
    have hx : sphRestrict (xiy ^ l) ω = ((ω.1 0 : ℂ) + I * (ω.1 1 : ℂ)) ^ l := by
      simp [sphRestrict_apply, xiy]
    rw [hx, map_pow, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    have hsq : ((ω.1 0 : ℂ) + -I * (ω.1 1 : ℂ)) * ((ω.1 0 : ℂ) + I * (ω.1 1 : ℂ)) =
        (((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination -(ω.1 1 : ℂ) ^ 2 * Complex.I_sq
    calc ((YlmCoeff l l : ℝ) : ℂ) * ((ω.1 0 : ℂ) + -I * (ω.1 1 : ℂ)) ^ l *
          (((YlmCoeff l l : ℝ) : ℂ) * ((ω.1 0 : ℂ) + I * (ω.1 1 : ℂ)) ^ l)
        = (((YlmCoeff l l : ℝ) : ℂ) ^ 2) *
          (((ω.1 0 : ℂ) + -I * (ω.1 1 : ℂ)) * ((ω.1 0 : ℂ) + I * (ω.1 1 : ℂ))) ^ l := by
          rw [mul_pow]; ring
      _ = _ := by rw [hsq]; push_cast; rfl
  simp_rw [hint, integral_const_mul]
  have hcont_xy : Continuous (fun ω : S2 => ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l) := by
    have h0 : Continuous (fun ω : S2 => ω.1 0) := by
      have : (fun ω : S2 => ω.1 0) = fun ω => Space.basis.repr ω.1 0 :=
        funext fun ω => (Space.basis_repr_apply ω.1 0).symm
      rw [this]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        Space.basis.repr.continuous).comp continuous_subtype_val
    have h1 : Continuous (fun ω : S2 => ω.1 1) := by
      have : (fun ω : S2 => ω.1 1) = fun ω => Space.basis.repr ω.1 1 :=
        funext fun ω => (Space.basis_repr_apply ω.1 1).symm
      rw [this]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp
        Space.basis.repr.continuous).comp continuous_subtype_val
    fun_prop
  have hint_xy : Integrable (fun ω : S2 => ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l) σ := by
    have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space 3) 1)
    exact hcont_xy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hofReal : ∫ ω : S2, ((((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l : ℝ) : ℂ) ∂σ =
      ((∫ ω : S2, ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l ∂σ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_xy
  rw [hofReal]
  have htrans : ∫ ω : S2, ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l ∂σ =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    have h := integral_toSphere_space_eq_euclidean
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((ω.1 0 : ℝ) ^ 2 + (ω.1 1 : ℝ) ^ 2) ^ l)
    simpa only [Space.basis_repr_apply] using h
  rw [htrans, ForMathlib.integral_pow_xy_toSphere l, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_one]
  congr 1
  unfold YlmCoeff
  have h1 : ((l : ℤ) + (l : ℤ)).toNat = 2 * l := by omega
  have h2 : ((l : ℤ) - (l : ℤ)).toNat = 0 := by omega
  rw [h1, h2, Nat.factorial_zero, Nat.cast_one, div_one, mul_pow, div_pow,
    show ((-1 : ℝ) ^ l) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    mul_pow, ← pow_mul, Real.sq_sqrt (by positivity)]
  have hfac : (Nat.factorial (2 * l + 1) : ℝ) =
      (2 * (l : ℝ) + 1) * (Nat.factorial (2 * l) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h4 : (4 : ℝ) ^ l = (2 : ℝ) ^ (2 * l) := by
    rw [pow_mul]; norm_num
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h2l : (2 : ℝ) ^ (2 * l) ≠ 0 := by positivity
  have hlf : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h2lf : (Nat.factorial (2 * l) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac, h4]
  have hmul2 : l * 2 = 2 * l := Nat.mul_comm l 2
  rw [hmul2]
  field_simp

/-- Norm invariance along the lowering ladder: `∫_{S²} |Y_l^m|² dσ = 1` for all `|m| ≤ l`. -/
private lemma Ylm_norm_sq (l : ℕ) (m : ℤ) (hm : |m| ≤ (l : ℤ)) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l m) ω) *
      sphRestrict (Ylm l m) ω ∂σ = 1 := by
  have habs := abs_le.mp hm
  have hstep : ∀ k : ℕ, k ≤ 2 * l →
      ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l ((l : ℤ) - k)) ω) *
        sphRestrict (Ylm l ((l : ℤ) - k)) ω ∂σ = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using Ylm_norm_sq_top l
    | succ k ih =>
      intro hk
      set m' : ℤ := (l : ℤ) - k
      have hm' : |m'| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hm1 : |m' - 1| ≤ (l : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hsub : (l : ℤ) - ((k + 1 : ℕ) : ℤ) = m' - 1 := by simp only [m']; push_cast; ring
      rw [hsub]
      set c : ℝ := ((l : ℝ) + m') * ((l : ℝ) - m' + 1)
      have hc_pos : 0 < c := by
        have h1 : (0 : ℝ) < (l : ℝ) + m' := by
          exact_mod_cast (show (0 : ℤ) < l + m' by simp only [m']; omega)
        have h2 : (0 : ℝ) < (l : ℝ) - m' + 1 := by
          exact_mod_cast (show (0 : ℤ) < l - m' + 1 by simp only [m']; omega)
        exact mul_pos h1 h2
      have hLm := Lm_Ylm l m' hm'
      have hLp := Lp_Ylm l (m' - 1) hm1
      have hadd : m' - 1 + 1 = m' := sub_add_cancel m' 1
      have hc_eq : ((l : ℝ) - ((m' - 1 : ℤ) : ℝ)) * ((l : ℝ) + ((m' - 1 : ℤ) : ℝ) + 1) = c := by
        simp only [c]; push_cast; ring
      rw [hadd, hc_eq] at hLp
      have hadj := sphere_inner_Lm_eq_Lp (Ylm_mem_harmonic l m')
        (L_mem_harmonic (Ylm_mem_harmonic l m')).2.1
      -- LHS of `hadj`: `c * ∫ |Ylm l (m' - 1)|² dσ`.
      have hL : ∫ ω : S2, starRingEnd ℂ (sphRestrict (Lm (Ylm l m')) ω) *
            sphRestrict (Lm (Ylm l m')) ω ∂σ =
          (c : ℂ) * ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l (m' - 1)) ω) *
            sphRestrict (Ylm l (m' - 1)) ω ∂σ := by
        rw [hLm]
        change ∫ ω : S2, starRingEnd ℂ (sphRestrict ((Real.sqrt c : ℂ) • Ylm l (m' - 1)) ω) *
            sphRestrict ((Real.sqrt c : ℂ) • Ylm l (m' - 1)) ω ∂σ = _
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
        have hpt : ∀ ω : S2,
            (Real.sqrt c : ℂ) * starRingEnd ℂ (sphRestrict (Ylm l (m' - 1)) ω) *
              ((Real.sqrt c : ℂ) * sphRestrict (Ylm l (m' - 1)) ω) =
            (c : ℂ) * (starRingEnd ℂ (sphRestrict (Ylm l (m' - 1)) ω) *
              sphRestrict (Ylm l (m' - 1)) ω) := fun ω => by
          have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt hc_pos.le
          calc (Real.sqrt c : ℂ) * starRingEnd ℂ (sphRestrict (Ylm l (m' - 1)) ω) *
                ((Real.sqrt c : ℂ) * sphRestrict (Ylm l (m' - 1)) ω)
              = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) *
                (starRingEnd ℂ (sphRestrict (Ylm l (m' - 1)) ω) *
                  sphRestrict (Ylm l (m' - 1)) ω) := by ring
            _ = _ := by rw [hsq]
        simp_rw [hpt, integral_const_mul]
      -- RHS of `hadj`: `c * ∫ |Ylm l m'|² dσ = c`.
      have hR : ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l m') ω) *
            sphRestrict (Lp (Lm (Ylm l m'))) ω ∂σ = (c : ℂ) := by
        rw [hLm]
        change ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l m') ω) *
            sphRestrict (Lp ((Real.sqrt c : ℂ) • Ylm l (m' - 1))) ω ∂σ = _
        rw [Derivation.map_smul, hLp, smul_smul]
        have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt hc_pos.le
        rw [hsq]
        simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
        have hpt : ∀ ω : S2,
            starRingEnd ℂ (sphRestrict (Ylm l m') ω) * ((c : ℂ) * sphRestrict (Ylm l m') ω) =
            (c : ℂ) * (starRingEnd ℂ (sphRestrict (Ylm l m') ω) *
              sphRestrict (Ylm l m') ω) := fun _ => by ring
        simp_rw [hpt, integral_const_mul]
        rw [ih (by omega), mul_one]
      rw [hL, hR] at hadj
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      exact mul_left_cancel₀ hcC (hadj.trans (mul_one (c : ℂ)).symm)
  have h1 : (l : ℤ) - ((l - m).toNat : ℤ) = m := by omega
  simpa only [h1] using hstep (l - m).toNat (by omega)

/-- **`L²(S², σ)` orthonormality of spherical harmonics** (NIST DLMF §14.30 Eq. (14.30.8)):
`∫_{S²} conj(Y_l^m) Y_{l'}^{m'} dσ = δ_{l, l'} δ_{m, m'}` for `|m| ≤ l`, `|m'| ≤ l'`. -/
theorem Ylm_orthonormal {l l' : ℕ} {m m' : ℤ} (hm : |m| ≤ (l : ℤ)) (hm' : |m'| ≤ (l' : ℤ)) :
    ∫ ω : S2, starRingEnd ℂ (sphRestrict (Ylm l m) ω) * sphRestrict (Ylm l' m') ω ∂σ =
      if l = l' ∧ m = m' then 1 else 0 := by
  by_cases hll' : l = l'
  · subst hll'
    by_cases hmm' : m = m'
    · subst hmm'
      simp only [and_self, ↓reduceIte]
      exact Ylm_norm_sq l m hm
    · simp only [hmm', and_false, ↓reduceIte]
      exact Lz_eigen_sphere_orthogonal hmm' (Ylm_mem_harmonic l m) (Ylm_mem_harmonic l m')
        (Lz_Ylm l m) (Lz_Ylm l m')
  · simp only [hll', false_and, ↓reduceIte]
    exact harmonic_sphere_orthogonal hll' (Ylm_mem_harmonic l m) (Ylm_mem_harmonic l' m')

end QM.AngularMomentum.SphericalHarmonics
