/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Wavefunction.SlaterCondon
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Brillouin's theorem

Let `Φ(u) = U(u)|s⟩` (`slaterState u s`) be the determinant of the orbitals `u e_k`, `k ∈ s`. If the
Hartree–Fock energy `t ↦ E_HF(Φ(u e^{tK}))` is stationary at `t = 0` for every anti-Hermitian `K`,
then `⟨Φ_i^a, H Φ⟩ = 0` for every occupied `i` and virtual `a`, with `Φ_i^a = U(u)|s \ {i} ∪ {a}⟩`
the singly substituted determinant in the rotated basis.

The proof is Thouless' argument. The creation string `c†(φ₁(t)) ⋯ c†(φ_N(t))|∅⟩` obeys a Leibniz
rule (`hasDerivAt_strV`), so `d/dt U(e^{tK})|s⟩ = dΓ(K)|s⟩` at `t = 0`. For
`K = E_ai - E_ia` and `K = i (E_ai + E_ia)` this is `±|s_i^a⟩` and `±i|s_i^a⟩`, and the two
derivatives give the real and imaginary parts of the matrix element. Combined with the
Slater–Condon single-substitution rule, Brillouin's theorem says that the Fock matrix has no
occupied–virtual block (`fockMatrix_eq_zero`).

## Main definitions

* `fockMatrix h V s`: the Fock matrix of `Φ_s`.

## Main results

* `hasDerivAt_strV`: derivative of a creation string along differentiable orbitals.
* `brillouin`: **Brillouin's theorem**.
* `fockMatrix_eq_zero`: the Fock matrix of a stationary determinant is block diagonal.
-/

namespace QM.ManyBody

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {M : ℕ}

/-! ### Sorted creation strings and the identity rotation -/

/-- The creation string of the sorted modes of `s` is `|s⟩`. -/
theorem slaterVec_orderEmbOfFin {n : ℕ} :
    ∀ (s : Finset (Fin M)) (h : s.card = n), slaterVec (s.orderEmbOfFin h) = Pi.single s 1 := by
  induction n with
  | zero =>
    intro s h
    rw [slaterVec_zero, card_eq_zero.1 h]
  | succ n ih =>
    intro s h
    set τ := s.orderEmbOfFin h
    have hmem : τ 0 ∈ s := orderEmbOfFin_mem s h 0
    have h' : (s.erase (τ 0)).card = n := by rw [card_erase_of_mem hmem, h]; rfl
    have htail : Fin.tail (⇑τ) = ⇑((s.erase (τ 0)).orderEmbOfFin h') := by
      rw [orderEmbOfFin_erase s h 0 h']
      funext k
      simp [Fin.tail, τ]
    have hb : below (τ 0) (s.erase (τ 0)) = 0 := by
      have := card_filter_lt_orderEmbOfFin s h 0
      rw [below, filter_erase, erase_eq_of_notMem (by simp)]
      exact this
    rw [slaterVec_succ, htail, ih, cre_mulVec_single, ite_eq_left (notMem_erase _ _),
      insert_erase hmem, jwSign, hb, pow_zero, one_smul]

lemma creV_single (j : Fin M) : creV (Pi.single j (1 : ℂ)) = cre j := by
  rw [creV, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma strV_single {N : ℕ} (τ : Fin N → Fin M) :
    strV (fun k => Pi.single (τ k) (1 : ℂ)) = slaterVec τ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [strV_succ, slaterVec_succ, creV_single, ← ih]
    rfl

lemma rotOrb_one (s : Finset (Fin M)) :
    rotOrb 1 s rfl = fun k => Pi.single (s.orderEmbOfFin rfl k) (1 : ℂ) := by
  funext k j
  simp [rotOrb, Matrix.one_apply, Pi.single_apply]

theorem modeRot_one_mulVec_single (s : Finset (Fin M)) :
    modeRot (1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ Pi.single s 1 = Pi.single s 1 := by
  rw [modeRot_mulVec_single _ s rfl, rotOrb_one, strV_single, slaterVec_orderEmbOfFin]


/-! ### Differentiating a creation string -/

lemma creV_mulVec_apply (φ : Fin M → ℂ) (v : Finset (Fin M) → ℂ) (x : Finset (Fin M)) :
    (creV φ *ᵥ v) x = ∑ y, (∑ j, φ j * cre j x y) * v y := by
  simp [creV, Matrix.mulVec, dotProduct, Matrix.sum_apply]

/-- **Derivative of a creation string** along a differentiable family of orbitals (Leibniz rule):
`d/dt c†(φ₀(t)) ⋯ c†(φ_{N-1}(t))|∅⟩ = Σ_k c†(φ₀) ⋯ c†(φ_k') ⋯ c†(φ_{N-1})|∅⟩`. -/
theorem hasDerivAt_strV {N : ℕ} {Φ : ℝ → Fin N → Fin M → ℂ} {Φ' : Fin N → Fin M → ℂ} {t₀ : ℝ}
    (hΦ : ∀ k j, HasDerivAt (fun t => Φ t k j) (Φ' k j) t₀) (x : Finset (Fin M)) :
    HasDerivAt (fun t => strV (Φ t) x) (∑ k, strV (Function.update (Φ t₀) k (Φ' k)) x) t₀ := by
  induction N generalizing x with
  | zero => simpa [strV_zero] using hasDerivAt_const t₀ ((vac : Finset (Fin M) → ℂ) x)
  | succ N ih =>
    have ih' := fun y => ih (Φ := fun t => Fin.tail (Φ t)) (Φ' := Fin.tail Φ')
      (fun k j => hΦ k.succ j) y
    have hd : HasDerivAt (fun t => ∑ y, (∑ j, Φ t 0 j * cre j x y) * strV (Fin.tail (Φ t)) y)
        (∑ y, ((∑ j, Φ' 0 j * cre j x y) * strV (Fin.tail (Φ t₀)) y +
          (∑ j, Φ t₀ 0 j * cre j x y) *
            ∑ k, strV (Function.update (Fin.tail (Φ t₀)) k (Fin.tail Φ' k)) y)) t₀ :=
      HasDerivAt.fun_sum fun y _ =>
        (HasDerivAt.fun_sum fun j _ => (hΦ 0 j).mul_const (cre j x y)).mul (ih' y)
    have hfun : (fun t => strV (Φ t) x) =
        fun t => ∑ y, (∑ j, Φ t 0 j * cre j x y) * strV (Fin.tail (Φ t)) y := by
      funext t
      rw [strV_succ, creV_mulVec_apply]
    rw [hfun]
    convert hd using 1
    rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
    congr 1
    · rw [strV_succ, Fin.tail_update_zero, creV_mulVec_apply, Function.update_self]
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [strV_succ, Fin.tail_update_succ, creV_mulVec_apply,
        Function.update_of_ne (Fin.succ_ne_zero k).symm]
      rfl


/-- A creation string is linear in each orbital. -/
lemma strV_update_sum {N : ℕ} (Φ : Fin N → Fin M → ℂ) (k : Fin N) (c : Fin M → ℂ)
    (e : Fin M → Fin M → ℂ) :
    strV (Function.update Φ k (∑ i, c i • e i)) = ∑ i, c i • strV (Function.update Φ k (e i)) := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [strV_succ, Fin.tail_update_zero, Function.update_self, creV_sum, creV_smul,
        Matrix.sum_mulVec, Matrix.smul_mulVec]
    · simp only [strV_succ, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
        ih, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- Leibniz rule at the identity rotation: `Σ_k (string with orbital k replaced by K e_{s_k}) =
dΓ(K) |s⟩`. -/
lemma oneBody_mulVec_single_eq_sum (K : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M)) :
    oneBody K *ᵥ Pi.single s 1 =
      ∑ k, strV (Function.update (rotOrb 1 s rfl) k (K.col (s.orderEmbOfFin rfl k))) := by
  rw [← slaterVec_orderEmbOfFin s rfl, oneBody_mulVec_slaterVec, rotOrb_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcol : K.col (s.orderEmbOfFin rfl k) =
      ∑ i, K i (s.orderEmbOfFin rfl k) • Pi.single i (1 : ℂ) := by
    funext j
    simp [Matrix.col, Finset.sum_apply, Pi.single_apply]
  rw [hcol, strV_update_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← strV_single]
  congr 2
  funext m
  by_cases hm : m = k
  · subst hm; simp
  · simp [Function.update_of_ne hm]

/-! ### Rotating along `e^{tK}` -/

lemma hasDerivAt_exp_entry (K : Matrix (Fin M) (Fin M) ℂ) (p q : Fin M) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • K) p q) (K p q) 0 := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) K ((0 : ℝ) : ℂ)).scomp (0 : ℝ)
    Complex.ofRealCLM.hasDerivAt
  let L : Matrix (Fin M) (Fin M) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  have h2 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  simpa [L, Function.comp_def] using h2

lemma hasDerivAt_modeRot_exp (K : Matrix (Fin M) (Fin M) ℂ) (s x : Finset (Fin M)) :
    HasDerivAt (fun t : ℝ => (modeRot (NormedSpace.exp ((t : ℂ) • K)) *ᵥ Pi.single s 1) x)
      ((oneBody K *ᵥ Pi.single s 1) x) 0 := by
  simp only [modeRot_mulVec_single _ s rfl]
  have h := hasDerivAt_strV (Φ := fun t : ℝ => rotOrb (NormedSpace.exp ((t : ℂ) • K)) s rfl)
    (Φ' := fun k => K.col (s.orderEmbOfFin rfl k)) (t₀ := 0)
    (fun k j => hasDerivAt_exp_entry K j _) x
  convert h using 1
  rw [oneBody_mulVec_single_eq_sum, Finset.sum_apply]
  simp

/-- The derivative of the quadratic form `⟨m(t), A m(t)⟩`. -/
lemma hasDerivAt_quadForm (A : FockOp M) {m : ℝ → Finset (Fin M) → ℂ}
    {m' : Finset (Fin M) → ℂ} {t₀ : ℝ} (hm : ∀ x, HasDerivAt (fun t => m t x) (m' x) t₀) :
    HasDerivAt (fun t => (A *ᵥ m t) ⬝ᵥ star (m t))
      ((A *ᵥ m') ⬝ᵥ star (m t₀) + (A *ᵥ m t₀) ⬝ᵥ star m') t₀ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ =>
    (HasDerivAt.fun_sum fun y _ => (hm y).const_mul (A x y)).mul (hm x).star

/-- `⟨U v, H U w⟩ = ⟨v, U† H U w⟩`. -/
lemma inner_toLp_rot (U H : FockOp M) (v w : Finset (Fin M) → ℂ) :
    inner ℂ (WithLp.toLp 2 (U *ᵥ v) : Fock M) (toFockCLM H (WithLp.toLp 2 (U *ᵥ w))) =
      ((Uᴴ * H * U) *ᵥ w) ⬝ᵥ star v := by
  change ((H *ᵥ (U *ᵥ w))) ⬝ᵥ star (U *ᵥ v) = _
  calc (H *ᵥ (U *ᵥ w)) ⬝ᵥ star (U *ᵥ v) = star (U *ᵥ v) ⬝ᵥ ((H * U) *ᵥ w) := by
        rw [dotProduct_comm, Matrix.mulVec_mulVec]
    _ = (star v ᵥ* Uᴴ) ⬝ᵥ ((H * U) *ᵥ w) := by rw [Matrix.star_mulVec]
    _ = star v ⬝ᵥ ((Uᴴ * H * U) *ᵥ w) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    _ = _ := dotProduct_comm _ _

lemma slaterState_mul_eq {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (W : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M)) :
    slaterState (u * W) s = WithLp.toLp 2 (modeRot u *ᵥ (modeRot W *ᵥ Pi.single s 1)) := by
  rw [show slaterState (u * W) s = WithLp.toLp 2 (slaterState (u * W) s).ofLp from rfl,
    slaterState_ofLp', modeRot_mul hu, ← Matrix.mulVec_mulVec]


/-! ### Brillouin's theorem -/

lemma oneBody_single (p q : Fin M) (c : ℂ) :
    oneBody (Matrix.single p q c) = c • (cre p * ann q) := by
  rw [oneBody, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hi]
  · simp

lemma oneBody_add' (h₁ h₂ : Matrix (Fin M) (Fin M) ℂ) :
    oneBody (h₁ + h₂) = oneBody h₁ + oneBody h₂ := by
  simp only [oneBody, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

lemma oneBody_smul' (c : ℂ) (h₁ : Matrix (Fin M) (Fin M) ℂ) :
    oneBody (c • h₁) = c • oneBody h₁ := by
  simp only [oneBody, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma oneBody_neg' (h₁ : Matrix (Fin M) (Fin M) ℂ) : oneBody (-h₁) = -oneBody h₁ := by
  simp only [oneBody, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- The derivative at `t = 0` of the energy along `t ↦ U(u e^{tK}) |s⟩`. -/
lemma hasDerivAt_energy_rot {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (H : FockOp M) (K : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M)) :
    HasDerivAt (fun t : ℝ => inner ℂ (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s)
        (toFockCLM H (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s)))
      ((((modeRot u)ᴴ * H * modeRot u) *ᵥ (oneBody K *ᵥ Pi.single s 1)) ⬝ᵥ
          star (Pi.single s 1) +
        (((modeRot u)ᴴ * H * modeRot u) *ᵥ Pi.single s 1) ⬝ᵥ
          star (oneBody K *ᵥ Pi.single s 1)) 0 := by
  have h := hasDerivAt_quadForm ((modeRot u)ᴴ * H * modeRot u)
    (m := fun t : ℝ => modeRot (NormedSpace.exp ((t : ℂ) • K)) *ᵥ Pi.single s 1)
    (hasDerivAt_modeRot_exp K s)
  simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
    modeRot_one_mulVec_single] at h
  convert h using 2 with t
  rw [slaterState_mul_eq hu, inner_toLp_rot]

lemma star_single_one (S : Finset (Fin M)) :
    star (Pi.single S (1 : ℂ) : Finset (Fin M) → ℂ) = Pi.single S 1 := by
  funext T
  by_cases h : T = S
  · subst h; simp
  · simp [h]

lemma dot_single_left (A : FockOp M) (c : ℂ) (S T : Finset (Fin M)) :
    (A *ᵥ (c • Pi.single T 1)) ⬝ᵥ star (Pi.single S 1) = c * A S T := by
  rw [Matrix.mulVec_smul, dotProduct_comm, star_single_one, single_dotProduct,
    one_mul, Pi.smul_apply, mulVec_single_apply, smul_eq_mul]

lemma dot_single_right (A : FockOp M) (c : ℂ) (S T : Finset (Fin M)) :
    (A *ᵥ Pi.single S 1) ⬝ᵥ star (c • Pi.single T 1) = star c * A T S := by
  rw [star_smul, star_single_one, dotProduct_smul, dotProduct_single, mul_one,
    mulVec_single_apply, smul_eq_mul]

lemma eq_zero_of_star_eq_of_re_eq_zero {w : ℂ} (h1 : star w = w) (h2 : w.re = 0) : w = 0 := by
  have him : w.im = 0 := by
    have := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  exact Complex.ext h2 him

/-- `e^{tK}` is unitary for anti-Hermitian `K`. -/
lemma exp_mem_unitaryGroup {K : Matrix (Fin M) (Fin M) ℂ}
    (hK : K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ)) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • K) ∈ unitaryGroup (Fin M) ℂ := by
  have hX : ((t : ℂ) • K)ᴴ = -((t : ℂ) • K) := by
    rw [conjTranspose_smul, ← star_eq_conjTranspose, skewAdjoint.mem_iff.1 hK,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hu := Matrix.isUnit_exp ((t : ℂ) • K)
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hX,
    Matrix.exp_neg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)

variable (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

/-- **Brillouin's theorem.** If the determinant `U(u)|s⟩` is a stationary point of the
Hartree–Fock energy under all unitary rotations `u ↦ u e^{tK}` (`K` anti-Hermitian), then every
singly substituted determinant `U(u)|s \ {i} ∪ {a}⟩` (`i` occupied, `a` virtual, in the rotated
basis) has zero Hamiltonian matrix element with it. -/
theorem brillouin {u : Matrix (Fin M) (Fin M) ℂ} (hu : u ∈ unitaryGroup (Fin M) ℂ)
    (hH : (ham h V).IsHermitian) {s : Finset (Fin M)}
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ => hfEnergy h V (rdm1 (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s)))
        0 = 0)
    {i a : Fin M} (hi : i ∈ s) (ha : a ∉ s) :
    inner ℂ (slaterState u (insert a (s.erase i))) (toFockCLM (ham h V) (slaterState u s)) = 0 := by
  set U := modeRot u
  set H' := Uᴴ * ham h V * U with hH'
  set T := insert a (s.erase i)
  have hH'h : H'.IsHermitian := by
    rw [hH']
    have := isHermitian_conjTranspose_mul_mul U hH
    simpa only [Matrix.mul_assoc] using this
  -- the matrix element in the rotated frame
  have hz : inner ℂ (slaterState u T) (toFockCLM (ham h V) (slaterState u s)) = H' T s := by
    have e : ∀ R, slaterState u R = WithLp.toLp 2 (U *ᵥ Pi.single R 1) := fun R => by
      rw [show slaterState u R = WithLp.toLp 2 (slaterState u R).ofLp from rfl, slaterState_ofLp']
    rw [e, e, inner_toLp_rot, ← hH', dotProduct_comm, star_single_one, single_dotProduct,
      one_mul, mulVec_single_apply]
  rw [hz]
  set z := H' T s
  have hzs : H' s T = star z := (hH'h.apply s T).symm
  -- the derivative along `K`
  have key : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ), ∀ c : ℂ,
      oneBody K *ᵥ Pi.single s 1 = c • Pi.single T 1 → c * star z + star c * z = 0 := by
    intro K hK c hc
    have hd := hasDerivAt_energy_rot hu (ham h V) K s
    rw [hc, dot_single_left, dot_single_right] at hd
    change HasDerivAt _ (c * H' s T + star c * H' T s) 0 at hd
    rw [hzs] at hd
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd)
    have hfun : (fun t : ℝ => hfEnergy h V
        (rdm1 (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s))) =
        Complex.reCLM ∘ fun t : ℝ => inner ℂ (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s)
          (toFockCLM (ham h V) (slaterState (u * NormedSpace.exp ((t : ℂ) • K)) s)) := by
      funext t
      have hW := exp_mem_unitaryGroup hK t
      rw [Function.comp_apply, Complex.reCLM_apply, ← energy_slater h V (Submonoid.mul_mem _ hu hW)]
    have h0 := hstat K hK
    rw [hfun, hre.deriv, Complex.reCLM_apply] at h0
    refine eq_zero_of_star_eq_of_re_eq_zero ?_ h0
    simp only [star_add, star_mul', star_star]
    rw [add_comm]
  -- `K₁ = E_{ai} - E_{ia}` and `K₂ = i (E_{ai} + E_{ia})`
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  have hann : (cre i * ann a) *ᵥ Pi.single s 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, ann_mulVec_single, ite_eq_right ha, Matrix.mulVec_zero]
  have hhop : (cre a * ann i) *ᵥ Pi.single s 1 = singleSign s i a • Pi.single T 1 := by
    rw [hop_mulVec_single, ite_eq_left ⟨hi, fun h => ha (mem_of_mem_erase h)⟩, singleSign]
  have h1 := key (Matrix.single a i 1 - Matrix.single i a 1) (by
      rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_single,
        conjTranspose_single, star_one]
      abel) (singleSign s i a) (by
      rw [sub_eq_add_neg, oneBody_add', oneBody_neg', oneBody_single, oneBody_single, one_smul,
        one_smul, Matrix.add_mulVec, Matrix.neg_mulVec, hann, neg_zero, add_zero, hhop])
  have h2 := key (Complex.I • (Matrix.single a i 1 + Matrix.single i a 1)) (by
      rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_add,
        conjTranspose_single, conjTranspose_single, star_one, Complex.star_def, Complex.conj_I,
        neg_smul, add_comm]) (Complex.I * singleSign s i a) (by
      rw [oneBody_smul', oneBody_add', oneBody_single, oneBody_single, one_smul, one_smul,
        Matrix.smul_mulVec, Matrix.add_mulVec, hann, add_zero, hhop, smul_smul])
  have hσ : star (singleSign s i a) = singleSign s i a := by
    rw [singleSign, star_mul', star_jwSign, star_jwSign]
  have hσ0 : singleSign s i a ≠ 0 := by
    intro e
    have := singleSign_mul_self s i a
    rw [e, zero_mul] at this
    exact zero_ne_one this
  rw [hσ] at h1
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  rw [star_mul', hσ, hI] at h2
  have e1 : star z + z = 0 := by
    have : singleSign s i a * (star z + z) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hσ0
  have e2 : star z - z = 0 := by
    have : (Complex.I * singleSign s i a) * (star z - z) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero Complex.I_ne_zero hσ0)
  linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e2


omit h V in
lemma slaterState_one (R : Finset (Fin M)) : slaterState 1 R = det R := by
  rw [show slaterState 1 R = WithLp.toLp 2 (slaterState 1 R).ofLp from rfl, slaterState_ofLp',
    modeRot_one_mulVec_single]
  rfl

/-- The Fock matrix of the determinant `Φ_s` (in its own orbital basis),
`F_pq = h_pq + ½ Σ_{j∈s} (V_{pj,qj} - V_{pj,jq} - V_{jp,qj} + V_{jp,jq})`. -/
noncomputable def fockMatrix (s : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  fun p q => h p q + 2⁻¹ * ∑ j ∈ s,
    (V (p, j) (q, j) - V (p, j) (j, q) - V (j, p) (q, j) + V (j, p) (j, q))

/-- **Brillouin's theorem, Fock-matrix form.** If `Φ_s` is a stationary point of the Hartree–Fock
energy under unitary rotations, its Fock matrix has no occupied–virtual block: `F_ai = 0` for `i`
occupied and `a` virtual. (A general `u` reduces to this case by rotating the integrals.) -/
theorem fockMatrix_eq_zero (hH : (ham h V).IsHermitian) {s : Finset (Fin M)}
    (hstat : ∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
      deriv (fun t : ℝ => hfEnergy h V (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) s)))
        0 = 0)
    {i a : Fin M} (hi : i ∈ s) (ha : a ∉ s) : fockMatrix h V s a i = 0 := by
  have hb := brillouin h V (one_mem _) hH (s := s) (by simpa only [one_mul] using hstat) hi ha
  rw [slaterState_one, slaterState_one, slaterCondon_single h V hi ha] at hb
  have hσ0 : singleSign s i a ≠ 0 := by
    intro e
    have := singleSign_mul_self s i a
    rw [e, zero_mul] at this
    exact zero_ne_one this
  exact (mul_eq_zero.1 hb).resolve_left hσ0

end QM.ManyBody
