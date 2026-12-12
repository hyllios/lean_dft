/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bogoliubov

/-!
# Inhomogeneous rotations of a quantum Heisenberg magnet

## Main results

* The rotation cost is controlled by a weighted graph Dirichlet form and a field term.
* A finite-volume magnetization estimate for arbitrary real rotation profiles.
-/

namespace QM.ManyBody.MerminWagner
open QM.Finite Matrix Finset Complex
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {V d : Type*} [Fintype V] [Fintype d] [DecidableEq d]


/-- Spin matrices in common units. The relations used are the rotations around
the y-axis and commutation of components on distinct sites. -/
structure Spins (V d : Type*) [Fintype d] [DecidableEq d] (s : ℝ) where
  X : V → Matrix d d ℂ
  Y : V → Matrix d d ℂ
  Z : V → Matrix d d ℂ
  hx : ∀ i, (X i).IsHermitian
  hy : ∀ i, (Y i).IsHermitian
  hz : ∀ i, (Z i).IsHermitian
  xx : ∀ i j, Commute (X i) (X j)
  yy : ∀ i j, Commute (Y i) (Y j)
  zz : ∀ i j, Commute (Z i) (Z j)
  yx : ∀ i, ⁅Y i, X i⁆ = (-I) • Z i
  yz : ∀ i, ⁅Y i, Z i⁆ = I • X i
  otherX : ∀ i j, i ≠ j → Commute (Y i) (X j)
  otherZ : ∀ i j, i ≠ j → Commute (Y i) (Z j)
  nx : ∀ i, ‖X i‖ ≤ s
  nz : ∀ i, ‖Z i‖ ≤ s

variable {s : ℝ} (S : Spins V d s) (J : V → V → ℝ) (h : ℝ) (f : V → ℝ)

def bond (x y : V) := S.X x * S.X y + S.Y x * S.Y y + S.Z x * S.Z y

/-- Oriented weights count each exchange once. The external field is along z. -/
def magnet := -(∑ x, ∑ y, (J x y : ℂ) • bond S x y) - (h : ℂ) • ∑ x, S.Z x

def rotation := ∑ x, (f x : ℂ) • S.Y x

omit [DecidableEq d] in
lemma herm_mul {A B : Matrix d d ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Commute A B) : (A * B).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, ha.eq, hb.eq, hc.eq]

omit [DecidableEq d] [Fintype d] in
lemma herm_sum {A : V → Matrix d d ℂ} (ha : ∀ x, (A x).IsHermitian) :
    (∑ x, A x).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun x _ => (ha x).eq

theorem magnet_hermitian : (magnet S J h).IsHermitian := by
  have hb (x y) : (bond S x y).IsHermitian :=
    ((herm_mul (S.hx x) (S.hx y) (S.xx x y)).add
      (herm_mul (S.hy x) (S.hy y) (S.yy x y))).add
        (herm_mul (S.hz x) (S.hz y) (S.zz x y))
  exact (herm_sum fun x => herm_sum fun y => (hb x y).smul
    (show IsSelfAdjoint (J x y : ℂ) by simp [IsSelfAdjoint])).neg.sub
    ((herm_sum S.hz).smul (by simp [IsSelfAdjoint]))

theorem rotation_hermitian : (rotation S f).IsHermitian :=
  herm_sum fun x => (S.hy x).smul (by simp [IsSelfAdjoint])

def ad (A : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun B := ⁅A,B⁆
  map_add' B C := by simp only [Ring.lie_def]; noncomm_ring
  map_smul' c B := by simp [Ring.lie_def, smul_sub]

lemma leibniz (A B C : Matrix d d ℂ) :
    ad A (B * C) = ad A B * C + B * ad A C := by
  simp only [ad, LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def]
  noncomm_ring

private lemma ad_sum (A : Matrix d d ℂ) :
    ad (rotation S f) A = ∑ x, (f x : ℂ) • ⁅S.Y x, A⁆ := by
  change ⁅rotation S f,A⁆ = _
  simp only [rotation, Ring.lie_def, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, sum_sub_distrib]

lemma ad_x (x : V) :
    ad (rotation S f) (S.X x) = (-(I * (f x : ℂ))) • S.Z x := by
  classical
  rw [ad_sum, sum_eq_single x, S.yx, smul_smul, mul_neg, mul_comm]
  · intro y _ hy
    simp [Ring.lie_def, (S.otherX y x hy).eq]
  · simp

lemma ad_z (x : V) :
    ad (rotation S f) (S.Z x) = (I * (f x : ℂ)) • S.X x := by
  classical
  rw [ad_sum, sum_eq_single x, S.yz, smul_smul, mul_comm]
  · intro y _ hy
    simp [Ring.lie_def, (S.otherZ y x hy).eq]
  · simp

lemma ad_y (x : V) : ad (rotation S f) (S.Y x) = 0 := by
  rw [ad_sum]
  exact sum_eq_zero fun y _ => by simp [Ring.lie_def, (S.yy y x).eq]
private lemma ad_bond (x y : V) :
    ad (rotation S f) (bond S x y) = (I * (↑(f x) - ↑(f y))) •
      (S.X x * S.Z y - S.Z x * S.X y) := by
  simp only [bond, map_add, leibniz, ad_x, ad_y, ad_z, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.smul_mul, Matrix.mul_smul]
  module

private lemma ad_cross (x y : V) :
    ad (rotation S f) (S.X x * S.Z y - S.Z x * S.X y) =
      (-(I * (↑(f x) - ↑(f y)))) • (S.X x * S.X y + S.Z x * S.Z y) := by
  simp only [map_sub, leibniz, ad_x, ad_z, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma ad_twice (x y : V) :
    ad (rotation S f) (ad (rotation S f) (bond S x y)) =
      (↑((f x - f y)^2) : ℂ) • (S.X x * S.X y + S.Z x * S.Z y) := by
  rw [ad_bond, map_smul, ad_cross, smul_smul, mul_neg, ← sq, mul_pow, I_sq]
  simp

lemma ad_field (x : V) :
    ad (rotation S f) (ad (rotation S f) (S.Z x)) = (↑(f x ^ 2) : ℂ) • S.Z x := by
  rw [ad_z, map_smul, ad_x, smul_smul, mul_neg, ← sq, mul_pow, I_sq]
  simp

theorem double_commutator :
    ⁅rotation S f, ⁅magnet S J h, rotation S f⁆⁆ =
      (∑ x, ∑ y, (J x y : ℂ) • (↑((f x - f y)^2) : ℂ) •
        (S.X x * S.X y + S.Z x * S.Z y)) +
        (h : ℂ) • ∑ x, (↑(f x ^ 2) : ℂ) • S.Z x := by
  have he : ⁅magnet S J h, rotation S f⁆ = -ad (rotation S f) (magnet S J h) := by
    change ⁅_,_⁆ = -⁅rotation S f, magnet S J h⁆
    rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [he]
  change ad (rotation S f) _ = _
  simp only [magnet, map_neg, map_sub, map_sum, map_smul, ad_twice, ad_field]
  abel

def dirichlet := ∑ x, ∑ y, |J x y| * (f x - f y)^2

lemma mul_self_bound {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ s) (hy : b ≤ s) : a * b ≤ s * s :=
  mul_le_mul hx hy hb (ha.trans hx)

theorem cost_bound :
    ‖⁅rotation S f, ⁅magnet S J h, rotation S f⁆⁆‖ ≤
      dirichlet J f * (s*s + s*s) + |h| * ((∑ x, f x ^ 2) * s) := by
  rw [double_commutator]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simp only [dirichlet, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
    rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (f x - f y)), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (abs_nonneg _)
    apply (norm_add_le _ _).trans
    exact add_le_add ((norm_mul_le _ _).trans (mul_self_bound (norm_nonneg _) (norm_nonneg _) (S.nx x) (S.nx y)))
      ((norm_mul_le _ _).trans (mul_self_bound (norm_nonneg _) (norm_nonneg _) (S.nz x) (S.nz y)))
  · rw [norm_smul, norm_real, Real.norm_eq_abs, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (S.nz x) (sq_nonneg _)
/-- Magnitude of the site magnetization in the applied field. -/
def moment (β : ℝ) (o : V) := ‖QM.Finite.expect (gibbs (magnet S J h) β) (S.Z o)‖

/-- A rotation bound for a general Hamiltonian with a prescribed cost estimate. -/
theorem rotation_estimate [Nonempty d] {β B : ℝ} {K : Matrix d d ℂ}
    (ha : K.IsHermitian) (hβ : 0 < β) (o : V)
    (hc : ‖⁅rotation S f, ⁅K, rotation S f⁆⁆‖ ≤ B) :
    (f o)^2 * ‖QM.Finite.expect (gibbs K β) (S.Z o)‖ ^ 2 ≤ B * (β * (s*s)) := by
  let G := gibbs K β
  have hb := thermal_bogoliubov ha (rotation_hermitian S f) (S.hx o) hβ
  have he : ⁅rotation S f, S.X o⁆ = (-(I * (f o : ℂ))) • S.Z o := ad_x S f o
  have hn : ‖QM.Finite.expect G ⁅rotation S f, S.X o⁆‖ ^ 2 =
      (f o)^2 * ‖QM.Finite.expect G (S.Z o)‖ ^ 2 := by
    rw [he, QM.Finite.expect, Matrix.mul_smul, trace_smul, norm_smul, norm_neg, norm_mul, norm_I,
      one_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  rw [← hn]
  refine hb.trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul β, abs_of_pos hβ]
  refine mul_le_mul ((Complex.abs_re_le_norm _).trans
    ((norm_expect_gibbs_le ha β _).trans hc)) ?_ (by positivity)
    ((norm_nonneg _).trans hc)
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_expect_gibbs_le ha β _).trans ((norm_mul_le _ _).trans
      (mul_self_bound (norm_nonneg _) (norm_nonneg _) (S.nx o) (S.nx o))))) hβ.le

/-- Finite-volume bound for any profile, including nonuniform and signed exchange. -/
theorem rotation_bound [Nonempty d] {β : ℝ} (hβ : 0 < β) (o : V) :
    (f o)^2 * moment S J h β o ^ 2 ≤
      (dirichlet J f * (s*s + s*s) + |h| * ((∑ x, f x ^ 2) * s)) * (β * (s*s)) := by
  exact rotation_estimate S f (magnet_hermitian S J h) hβ o (cost_bound S J h f)

end
end QM.ManyBody.MerminWagner
