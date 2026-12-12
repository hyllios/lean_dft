/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.MerminWagner
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weak exchange anisotropy in the quantum XXZ model

## Main results

* A volume-independent bound on longitudinal magnetization with simultaneous
  exchange anisotropy and applied field.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.MerminWagner QM.Finite Matrix Finset Complex Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section

variable {V d : Type*} [Fintype V] [Fintype d] [DecidableEq d] {s : ℝ}
  (S : Spins V d s) (J : V → V → ℝ) (Δ h : ℝ) (f : V → ℝ)

/-- The longitudinal coupling is (1 + Δ) times the transverse coupling. -/
def hamiltonian := magnet S J h -
  (Δ : ℂ) • ∑ x, ∑ y, (J x y : ℂ) • (S.Z x * S.Z y)

theorem hermitian : (hamiltonian S J Δ h).IsHermitian := by
  apply (magnet_hermitian S J h).sub
  refine IsHermitian.smul (herm_sum fun x => herm_sum fun y => ?_) ?_
  · exact (herm_mul (S.hz x) (S.hz y) (S.zz x y)).smul
      (show IsSelfAdjoint (J x y : ℂ) by simp [IsSelfAdjoint])
  · simp [IsSelfAdjoint]

lemma longitudinal (x y : V) :
    ad (rotation S f) (ad (rotation S f) (S.Z x * S.Z y)) =
      (↑(f x ^ 2 + f y ^ 2) : ℂ) • (S.Z x * S.Z y) -
      (↑(2 * f x * f y) : ℂ) • (S.X x * S.X y) := by
  rw [leibniz, map_add, leibniz, leibniz, ad_field, ad_field, ad_z, ad_z]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ofReal_add, ofReal_pow,
    ofReal_mul, ofReal_ofNat]
  rw [show I * (f y : ℂ) * (I * f x) = -(f y * (f x : ℂ)) by
    rw [mul_mul_mul_comm,I_mul_I,neg_one_mul]]
  module

private lemma longitudinal_bound (x y : V) :
    ‖ad (rotation S f) (ad (rotation S f) (S.Z x * S.Z y))‖ ≤
      (f x ^ 2 + f y ^ 2) * (2 * (s*s)) := by
  rw [longitudinal]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ f x ^ 2 + f y ^ 2)]
  have he : |2 * f x * f y| ≤ f x ^ 2 + f y ^ 2 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (f x + f y)], by linarith [sq_nonneg (f x - f y)]⟩
  have hx := (norm_mul_le _ _).trans (mul_self_bound (norm_nonneg _) (norm_nonneg _)
    (S.nx x) (S.nx y))
  have hz := (norm_mul_le _ _).trans (mul_self_bound (norm_nonneg _) (norm_nonneg _)
    (S.nz x) (S.nz y))
  refine (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
    (mul_le_mul he hx (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

variable {p : V → Site} {L : ℕ} {u : ℝ} {J : V → V → ℝ}

def strength (L : ℕ) (u : ℝ) := (2*(L : ℝ)+1)^2 * u

/-- Upper bound on the symmetry-breaking cost in field units. -/
def scale (L : ℕ) (u s Δ h : ℝ) := |h| + 4 * |Δ| * strength L u * s

private lemma weighted (loc : Local p J L u) :
    ∑ x, ∑ y, |J x y| * (f x ^ 2 + f y ^ 2) ≤
      2 * strength L u * ∑ x, f x ^ 2 := by
  have hr {K : V → V → ℝ} (hk : Local p K L u) :
      ∑ x, ∑ y, |K x y| * f x ^ 2 ≤ strength L u * ∑ x, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row_bound hk x) (sq_nonneg _)
  simp only [mul_add, sum_add_distrib]
  rw [mul_assoc, two_mul, sum_comm (f := fun x y => |J x y| * f y ^ 2)]
  exact add_le_add (hr loc) (hr (K := fun x y => J y x)
    ⟨loc.injective, fun x y => loc.bound y x,
      fun x y hxy => by rw [radius_symm]; exact loc.range_le y x hxy⟩)

theorem cost (loc : Local p J L u) :
    ‖⁅rotation S f, ⁅hamiltonian S J Δ h, rotation S f⁆⁆‖ ≤
      dirichlet J f * (s*s + s*s) + |scale L u s Δ h| * ((∑ x, f x ^ 2) * s) := by
  let R := rotation S f
  let A := ∑ x, ∑ y, (J x y : ℂ) • (S.Z x * S.Z y)
  have he : ⁅R, ⁅hamiltonian S J Δ h, R⁆⁆ =
      ⁅R, ⁅magnet S J h, R⁆⁆ + (Δ : ℂ) • ad R (ad R A) := by
    change ad R ⁅magnet S J h - (Δ : ℂ) • A, R⁆ = ad R ⁅magnet S J h, R⁆ + _
    rw [show ⁅magnet S J h - (Δ : ℂ) • A, R⁆ =
      ⁅magnet S J h, R⁆ + (Δ : ℂ) • ad R A by
        change _ = _ + _ • ⁅R,A⁆
        simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, smul_sub]
        abel, map_add, map_smul]
  have ha : ‖ad R (ad R A)‖ ≤
      (2 * strength L u * ∑ x, f x ^ 2) * (2 * (s*s)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (weighted f loc) (by rw [← sq]; positivity))
    simp only [A, map_sum, map_smul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
    rw [norm_smul, norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (longitudinal_bound S f x y) (abs_nonneg _)
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_real, Real.norm_eq_abs]
  refine (add_le_add (cost_bound S J h f) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))).trans ?_
  cases isEmpty_or_nonempty V with
  | inl hv => simp
  | inr hv =>
    obtain ⟨o⟩ := hv
    have hs := (norm_nonneg _).trans (S.nz o)
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_abs_self (scale L u s Δ h)) (by positivity)))
    unfold scale
    exact le_of_eq (by ring)

variable {β : ℝ} [Nonempty d]

omit [Nonempty d] in
def localMoment (S : Spins V d s) (J : V → V → ℝ) (Δ h β : ℝ) (o : V) :=
  ‖QM.Finite.expect (gibbs (hamiltonian S J Δ h) β) (S.Z o)‖

theorem finite_bound (loc : Local p J L u) (hb : 0 < β) (o : V) (N : ℕ) :
    H N ^ 2 * localMoment S J Δ h β o ^ 2 ≤
      exchangeCost L u s β * H N + |scale L u s Δ h| * fieldCost N s β := by
  apply profile_bound o loc hb ((norm_nonneg _).trans (S.nz o))
  intro g
  exact rotation_estimate S g (hermitian S J Δ h) hb o (cost S Δ h g loc)

private lemma harmonic_cutoff (t : ℝ) :
    t ≤ H ⌊Real.exp t⌋₊ ∧ H ⌊Real.exp t⌋₊ ≤ Real.exp t := by
  constructor
  · have hh := log_le_harmonic_floor (Real.exp t) (Real.exp_pos _).le
    rw [Real.log_exp] at hh
    simpa [H, harmonic, one_div] using hh
  · refine le_trans ?_ (Nat.floor_le (Real.exp_pos t).le)
    unfold H
    exact (sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ =>
      div_le_self (by norm_num) (by simp)).trans_eq (by simp)

private lemma cutoff_cost {q t : ℝ} (ht : 0 < t) (hq : |q| ≤ Real.exp (-3*t)) :
    |q| * (2*(⌊Real.exp t⌋₊ : ℝ)+1)^2 * H ⌊Real.exp t⌋₊ ≤ 9 := by
  have he := Real.one_le_exp ht.le
  have hn := Nat.floor_le (Real.exp_pos t).le
  have hh := harmonic_cutoff t
  calc
    _ ≤ Real.exp (-3*t) * (3 * Real.exp t)^2 * Real.exp t := by
      have := ht.le.trans hh.1
      gcongr
      · linarith
      · exact hh.2
    _ = 9 := by
      have h3 : Real.exp (-3*t) * Real.exp t ^ 3 = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      linear_combination 9 * h3

/-- The radius floor(exp t) balances the two symmetry-breaking terms against
the logarithmically growing harmonic normalization. -/
theorem exponential_scale (loc : Local p J L u) (hb : 0 < β) (o : V)
    {t : ℝ} (ht : 0 < t) (hq : |scale L u s Δ h| ≤ Real.exp (-3*t)) :
    t * localMoment S J Δ h β o ^ 2 ≤ exchangeCost L u s β + 9 * s * (β * (s*s)) := by
  let N := ⌊Real.exp t⌋₊
  have hn : t ≤ H N := (harmonic_cutoff t).1
  have hs := (norm_nonneg _).trans (S.nz o)
  have hc := mul_le_mul_of_nonneg_right (cutoff_cost ht hq)
    (show 0 ≤ H N * s * (β * (s*s)) from
      mul_nonneg (mul_nonneg (ht.le.trans hn) hs) (by positivity))
  have hf := finite_bound S Δ h loc hb o N
  unfold fieldCost at hf
  change |scale L u s Δ h| * (2*(N : ℝ)+1)^2 * H N * _ ≤ _ at hc
  apply le_trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (ht.trans_le hn)
  linear_combination hf + hc

/-- In particular, the squared moment decays at least as the inverse logarithm
of the reciprocal symmetry-breaking scale, uniformly in volume. -/
theorem logarithmic (loc : Local p J L u) (hb : 0 < β) (o : V)
    (hq : 0 < scale L u s Δ h) (hu : scale L u s Δ h < 1) :
    localMoment S J Δ h β o ^ 2 ≤
      3 * (exchangeCost L u s β + 9 * s * (β * (s*s))) / (-Real.log (scale L u s Δ h)) := by
  have hn := Real.log_neg hq hu
  have ht := exponential_scale S Δ h loc hb o
    (show 0 < -Real.log (scale L u s Δ h) / 3 by linarith)
    (by rw [abs_of_pos hq, show -3 * (-Real.log (scale L u s Δ h) / 3) =
          Real.log (scale L u s Δ h) by ring, Real.exp_log hq])
  apply (le_div_iff₀ (by linarith : 0 < -Real.log (scale L u s Δ h))).mpr
  linarith

/-- Simultaneous zero-field and isotropic limit. The site, volume, spin
representation and couplings may all vary along the approach. -/
theorem uniform_local (L : ℕ) (u s : ℝ) {δ : ℝ} (hb : 0 < β) (hd : 0 < δ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0),
      ∀ {V d : Type*} [Fintype V] [Fintype d] [DecidableEq d] [Nonempty d]
        (S : Spins V d s) (p : V → Site) (J : V → V → ℝ),
        Local p J L u → ∀ o : V, localMoment S J z.1 z.2 β o < δ := by
  have ht : Tendsto (fun z : ℝ × ℝ => scale L u s z.1 z.2) (𝓝 (0,0)) (𝓝 0) := by
    simpa [scale] using (show ContinuousAt (fun z : ℝ × ℝ =>
      scale L u s z.1 z.2) (0,0) by unfold scale; fun_prop).tendsto
  filter_upwards [ht.eventually (small_field L u s β hd)] with z hz
  obtain ⟨N,_,hN⟩ := hz
  intro V d _ _ _ _ S p J loc o
  have hm := lt_of_mul_lt_mul_left
    ((finite_bound S z.1 z.2 loc hb o N).trans_lt hN) (sq_nonneg _)
  by_contra! hge
  exact hm.not_ge (pow_le_pow_left₀ hd.le hge 2)

section Thermodynamic

variable {sites states : ℕ → Type*}
    [∀ k, Fintype (sites k)] [∀ k, Fintype (states k)] [∀ k, DecidableEq (states k)]
    [∀ k, Nonempty (states k)]
    (sp : ∀ k, Spins (sites k) (states k) s)
    (pos : ∀ k, sites k → Site) (coupling : ∀ k, sites k → sites k → ℝ)
    (o : ∀ k, sites k)

/-- Upper spontaneous moment squared. Take the thermodynamic upper limit
before removing the longitudinal field from above. -/
def spontaneousSq (β Δ : ℝ) :=
  limsup (fun h => limsup (fun k => localMoment (sp k) (coupling k) Δ h β (o k) ^ 2)
    atTop) (𝓝[>] (0 : ℝ))

private lemma upper {α : Type*} {l : Filter α} [l.NeBot] {a : α → ℝ} {b : ℝ}
    (h : ∀ᶠ i in l, 0 ≤ a i ∧ a i ≤ b) :
    0 ≤ limsup a l ∧ limsup a l ≤ b := by
  have hh := h.mono fun _ hi => hi.2
  constructor
  · apply le_limsup_of_le (isBoundedUnder_of_eventually_le hh)
    intro c hc
    obtain ⟨i,hi,hci⟩ := (h.and hc).exists
    exact hi.1.trans hci
  · exact limsup_le_of_le (isBoundedUnder_of_eventually_ge
      (h.mono fun _ hi => hi.1)).isCoboundedUnder_le hh

theorem spontaneous_bound (loc : ∀ k, Local (pos k) (coupling k) L u)
    (hb : 0 < β) (hq : 0 < scale L u s Δ 0) (hu : scale L u s Δ 0 < 1) :
    spontaneousSq sp coupling o β Δ ≤
      3 * (exchangeCost L u s β + 9 * s * (β * (s*s))) / (-Real.log (scale L u s Δ 0)) := by
  let q := fun h => scale L u s Δ h
  let B := fun h => 3 * (exchangeCost L u s β + 9 * s * (β * (s*s))) / (-Real.log (q h))
  have hq' : ContinuousAt q 0 := by unfold q scale; fun_prop
  have hc : ContinuousAt B 0 := by
    have hn : q 0 ≠ 0 := hq.ne'
    have hm : -Real.log (q 0) ≠ 0 := neg_ne_zero.mpr (Real.log_neg hq hu).ne
    unfold B
    fun_prop
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hbig
  have he : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < q h ∧ q h < 1 ∧ B h < b :=
    (hq'.eventually (lt_mem_nhds hq)).and
      ((hq'.eventually (gt_mem_nhds hu)).and (hc.eventually (gt_mem_nhds hbig)))
  unfold spontaneousSq
  refine (upper ?_).2
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with h hh
  apply upper
  exact Eventually.of_forall fun k => ⟨sq_nonneg _,
    (logarithmic (sp k) Δ h (loc k) hb (o k) hh.1 hh.2.1).trans hh.2.2.le⟩

/-- The upper spontaneous moment vanishes as the exchange becomes isotropic,
even when the exchange or the spin bound is zero. -/
theorem isotropic_limit (loc : ∀ k, Local (pos k) (coupling k) L u) (hb : 0 < β) :
    Tendsto (spontaneousSq sp coupling o β) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < Real.sqrt (ε/2) := by positivity
  obtain ⟨U,hU,W,hW,hsub⟩ := mem_prod_iff.mp
    (show _ ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ) by
      rw [← nhds_prod_eq]
      exact uniform_local L u s hb hd)
  filter_upwards [hU] with a ha
  have hh : 0 ≤ spontaneousSq sp coupling o β a ∧ spontaneousSq sp coupling o β a ≤ ε/2 := by
    apply upper
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW] with b hb'
    apply upper
    apply Eventually.of_forall
    intro k
    have hm : localMoment (sp k) (coupling k) a b β (o k) < Real.sqrt (ε/2) :=
      hsub (show (a,b) ∈ U ×ˢ W from ⟨ha,hb'⟩) (sp k) (pos k) (coupling k) (loc k) (o k)
    exact ⟨sq_nonneg _, (Real.le_sqrt (norm_nonneg _) (by positivity)).mp hm.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hh.1]
  exact hh.2.trans_lt (half_lt_self hε)

end Thermodynamic

end
end QM.ManyBody.XXZ
