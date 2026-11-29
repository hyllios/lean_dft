/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.SecondMoment

/-!
# The second moment for on-site interactions

For an on-site interaction `U Σ n_a n_{p(a)}` (modes paired by an involution `p` without fixed
points, e.g. the two spins of a site) and a state without coherence between partners (`γ_{a,p(a)} =
0`, e.g. a spin-diagonal one-body density matrix), the rest operator of D is `R_a = U (n̂_{p(a)} -
n_{p(a)}) c_a`, so the diagonal of the `1/z` coefficient of the self-energy involves only densities:
`(Σ₂)_aa = U² n_{p(a)} (1 - n_{p(a)})` (**U.7**). Since `Σ₂` is fixed by `G`, two such states with
the same Green's function have, orbital by orbital, `n' = n` or `n' = 1 - n`.

## Main results

* `comm_ann_twoBody_onsite`, `fockMat_onsite`, `restOp_onsite`.
* `sigma2_onsite_diag` (**U.7**): `(M₂ - M₁²)_aa = U² n (1 - n)`.
* `sigma2_eq_of_greenMat_eq`, `density_of_greenMat_eq_onsite`: the consequence for two eigenstates
  with the same Green's function.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody Filter Topology

variable {M : ℕ}

/-- The on-site interaction `U Σ_a n_a n_{p(a)} / 2 · 2`: `V_{(a,b),(a,b)} = U` when `b = p(a)`. -/
def onsiteV (U : ℝ) (p : Fin M → Fin M) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun x y => if x = y ∧ x.2 = p x.1 then (U : ℂ) else 0

section Onsite

variable (U : ℝ) {p : Fin M → Fin M} (hp : ∀ a, p (p a) = a) (hp' : ∀ a, p a ≠ a)

omit hp hp' in
/-- Collapsing a sum against the on-site interaction. -/
lemma sum_onsite {α : Type*} [AddCommMonoid α] [Module ℂ α]
    (F : Fin M → Fin M → Fin M → Fin M → α) :
    ∑ a, ∑ b, ∑ c, ∑ d, onsiteV U p (a, b) (c, d) • F a b c d =
      ∑ a, (U : ℂ) • F a (p a) a (p a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (p a)]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (p a)]
      · simp [onsiteV]
      · intro d _ hd; simp [onsiteV, Ne.symm hd]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [onsiteV, Ne.symm hc]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    simp only [onsiteV, Prod.mk.injEq]
    rw [ite_eq_right fun h => absurd h.2 hb, zero_smul]
  · simp

include hp hp' in
/-- `[c_a, V] = U n̂_{p(a)} c_a`. -/
lemma comm_ann_twoBody_onsite (a : Fin M) :
    ann a * twoBody (onsiteV U p) - twoBody (onsiteV U p) * ann a =
      (U : ℂ) • (cre (p a) * ann (p a) * ann a) := by
  rw [comm_ann_twoBody, sum_onsite]
  have h1 : ∑ i, (U : ℂ) • ((if a = i then cre (p i) * ann (p i) * ann i else 0) -
      (if a = p i then cre i * ann (p i) * ann i else 0)) =
      (U : ℂ) • (cre (p a) * ann (p a) * ann a - cre (p a) * ann a * ann (p a)) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    congr 2
    rw [Finset.sum_eq_single (p a)]
    · rw [hp, ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right fun h => hb (by rw [h, hp])]
    · simp
  rw [h1]
  have h2 : cre (p a) * ann a * ann (p a) = -(cre (p a) * ann (p a) * ann a) := by
    rw [mul_assoc, ann_mul_ann_eq, mul_neg, ← mul_assoc]
  rw [h2, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
  congr 1
  ring

include hp in
lemma sum_onsite_L1 (a b : Fin M) (f : Matrix (Fin M) (Fin M) ℂ) :
    ∑ i, ∑ k, onsiteV U p (i, a) (k, b) * f i k = if a = b then (U : ℂ) * f (p a) (p a) else 0 := by
  rw [Finset.sum_eq_single (p a)]
  · rw [Finset.sum_eq_single (p a)]
    · by_cases hab : a = b <;> simp [onsiteV, hab, hp]
    · intro k _ hk; simp [onsiteV, Ne.symm hk]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [onsiteV, Prod.mk.injEq]
    rw [ite_eq_right fun h => absurd (by rw [h.2, hp]) hi, zero_mul]
  · simp

include hp in
lemma sum_onsite_L2 (a b : Fin M) (f : Matrix (Fin M) (Fin M) ℂ) :
    ∑ i, ∑ k, onsiteV U p (a, i) (b, k) * f i k = if a = b then (U : ℂ) * f (p a) (p a) else 0 := by
  rw [Finset.sum_eq_single (p a)]
  · rw [Finset.sum_eq_single (p a)]
    · by_cases hab : a = b <;> simp [onsiteV, hab]
    · intro k _ hk; simp [onsiteV, Ne.symm hk]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [onsiteV, Prod.mk.injEq]
    rw [ite_eq_right fun h => absurd h.2 hi, zero_mul]
  · simp

include hp in
lemma sum_onsite_L3 (a b : Fin M) (f : Matrix (Fin M) (Fin M) ℂ) :
    ∑ i, ∑ k, onsiteV U p (i, a) (b, k) * f i k = if b = p a then (U : ℂ) * f (p a) a else 0 := by
  rw [Finset.sum_eq_single (p a)]
  · rw [Finset.sum_eq_single a]
    · by_cases hb : b = p a
      · subst hb; simp [onsiteV, hp]
      · simp [onsiteV, hb]
        intro h
        exact absurd h.symm hb
    · intro k _ hk; simp [onsiteV, Ne.symm hk]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [onsiteV, Prod.mk.injEq]
    rw [ite_eq_right fun h => absurd (by rw [h.2, hp]) hi, zero_mul]
  · simp

omit hp in
lemma sum_onsite_L4 (a b : Fin M) (f : Matrix (Fin M) (Fin M) ℂ) :
    ∑ i, ∑ k, onsiteV U p (a, i) (k, b) * f i k = if b = p a then (U : ℂ) * f (p a) a else 0 := by
  rw [Finset.sum_eq_single (p a)]
  · rw [Finset.sum_eq_single a]
    · by_cases hb : b = p a
      · subst hb; simp [onsiteV]
      · simp [onsiteV, hb]
        intro h
        exact absurd h.symm hb
    · intro k _ hk; simp [onsiteV, Ne.symm hk]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [onsiteV, Prod.mk.injEq]
    rw [ite_eq_right fun h => absurd h.2 hi, zero_mul]
  · simp

include hp hp' in
/-- Without coherence between partners, the Hartree–Fock self-energy is `U diag(n_{p(a)})`. -/
lemma fockMat_onsite {γ : Matrix (Fin M) (Fin M) ℂ} (hγ : ∀ a, γ a (p a) = 0) :
    fockMat 0 (onsiteV U p) γ = diagonal fun a => (U : ℂ) * γ (p a) (p a) := by
  ext a b
  simp only [fockMat, of_apply, Matrix.zero_apply, zero_add, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_onsite_L1 U hp, sum_onsite_L2 U hp,
    sum_onsite_L3 U hp, sum_onsite_L4 U, diagonal_apply]
  have h0 : γ (p a) a = 0 := by simpa [hp] using hγ (p a)
  by_cases hab : a = b
  · subst hab
    simp [hp' a, Ne.symm (hp' a)]
    ring
  · by_cases hb : b = p a <;> simp [hab, hb, h0, Ne.symm (hp' a)]

/-! ### Number-operator algebra -/

omit hp hp' in
lemma numOp_idem (q : Fin M) : cre q * ann q * (cre q * ann q) = cre q * ann q := by
  have hcc : cre q * cre q = (0 : FockOp M) := by
    have h := cre_mul_cre_add (M := M) q q
    have : (2 : ℂ) • (cre q * cre q) = 0 := by rw [two_smul]; exact h
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  calc cre q * ann q * (cre q * ann q) = cre q * (ann q * cre q) * ann q := by noncomm_ring
    _ = cre q * ann q - (cre q * cre q) * (ann q * ann q) := by
      rw [ann_mul_cre_eq, ite_eq_left rfl]; noncomm_ring
    _ = _ := by rw [hcc, zero_mul, sub_zero]

omit hp hp' in
lemma ann_comm_numOp {a q : Fin M} (h : q ≠ a) :
    ann a * (cre q * ann q) = cre q * ann q * ann a := by
  rw [← mul_assoc, ann_mul_cre_eq, ite_eq_right (Ne.symm h), zero_sub, neg_mul, mul_assoc,
    ann_mul_ann_eq, mul_neg, neg_neg, ← mul_assoc]

omit hp hp' in
lemma cre_comm_numOp {a q : Fin M} (h : q ≠ a) :
    cre a * (cre q * ann q) = cre q * ann q * cre a := by
  have e1 : cre a * cre q = -(cre q * cre a) := cre_mul_cre_eq a q
  have e2 : cre a * ann q = -(ann q * cre a) := by
    have := ann_mul_cre_eq q a
    rw [ite_eq_right h, zero_sub] at this
    rw [this, neg_neg]
  calc cre a * (cre q * ann q) = (cre a * cre q) * ann q := by noncomm_ring
    _ = -(cre q * (cre a * ann q)) := by rw [e1]; noncomm_ring
    _ = cre q * ann q * cre a := by rw [e2]; noncomm_ring

/-! ### U.7 -/

variable {h : Matrix (Fin M) (Fin M) ℂ}

include hp hp' in
/-- The rest operator of an on-site interaction: `R_a = U (n̂_{p(a)} - n_{p(a)}) c_a`. -/
lemma restOp_onsite {Ψ : Fock M} (hn : ‖Ψ‖ = 1) (hspin : ∀ a, rdm1 Ψ a (p a) = 0) (a : Fin M) :
    restOp (ham h (onsiteV U p)) Ψ a =
      (U : ℂ) • ((cre (p a) * ann (p a) - rdm1 Ψ (p a) (p a) • 1) * ann a) := by
  rw [restOp_ham hn, comm_ann_twoBody_onsite U hp hp', fockMat_onsite U hp hp' hspin]
  have : ∑ k, (diagonal fun b => (U : ℂ) * rdm1 Ψ (p b) (p b)) a k • ann k =
      ((U : ℂ) * rdm1 Ψ (p a) (p a)) • ann a := by
    rw [Finset.sum_eq_single a]
    · rw [diagonal_apply_eq]
    · intro b _ hb; rw [diagonal_apply_ne _ (Ne.symm hb), zero_smul]
    · simp
  rw [this]
  simp only [sub_mul, smul_mul_assoc, one_mul]
  module

include hp hp' in
/-- **U.7**: for an on-site interaction and an eigenstate without coherence between partners,
`(M₂ - M₁²)_aa = U² n_{p(a)} (1 - n_{p(a)})`: the diagonal of `Σ₂` involves only densities. -/
theorem sigma2_onsite_diag (hH : (ham h (onsiteV U p)).IsHermitian) {Ψ : Fock M} {E₀ : ℝ}
    (hΨ : toFockCLM (ham h (onsiteV U p)) Ψ = (E₀ : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hspin : ∀ a, rdm1 Ψ a (p a) = 0) (a : Fin M) :
    (moment2 (ham h (onsiteV U p)) Ψ -
        moment1 (ham h (onsiteV U p)) Ψ * moment1 (ham h (onsiteV U p)) Ψ) a a =
      (U : ℂ) ^ 2 * (rdm1 Ψ (p a) (p a) - rdm1 Ψ (p a) (p a) ^ 2) := by
  rw [moment2_sub_sq hH hΨ hn, of_apply, restOp_onsite U hp hp' hn hspin]
  set q := p a
  set n := rdm1 Ψ q q
  have hq : q ≠ a := hp' a
  have hnr : star n = n := by
    have := (rdm1_isHermitian Ψ).apply q q
    simpa using this
  set X : FockOp M := cre q * ann q - n • 1
  have hXs : star X = X := by
    simp only [X, star_sub, star_mul, star_smul, star_one, Green.star_ann, Green.star_cre, hnr]
  have hXc : ann a * X = X * ann a := by
    simp only [X, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      ann_comm_numOp hq]
  have hXd : cre a * X = X * cre a := by
    simp only [X, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      cre_comm_numOp hq]
  have hXX : X * X = (1 - 2 * n) • (cre q * ann q) + (n ^ 2) • 1 := by
    simp only [X, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      numOp_idem, smul_smul]
    rw [sub_smul, two_mul, add_smul]
    module
  have hacomm : acomm ((U : ℂ) • (X * ann a)) (star ((U : ℂ) • (X * ann a))) =
      ((U : ℂ) ^ 2) • (X * X) := by
    have hU : star (U : ℂ) = U := Complex.conj_ofReal U
    rw [star_smul, hU, star_mul, Green.star_ann, hXs, acomm_smul_left, acomm_smul_right, smul_smul,
      ← sq]
    congr 1
    have cA : Commute (ann a) X := hXc
    have cC : Commute (cre a) X := hXd
    have t1 : X * ann a * (cre a * X) = X * X * (ann a * cre a) := by
      rw [show X * ann a * (cre a * X) = X * ((ann a * cre a) * X) by noncomm_ring,
        (cA.mul_left cC).eq, ← mul_assoc]
    have t2 : cre a * X * (X * ann a) = X * X * (cre a * ann a) := by
      rw [show cre a * X * (X * ann a) = (cre a * (X * X)) * ann a by noncomm_ring,
        (cC.mul_right cC).eq, mul_assoc]
    rw [acomm, t1, t2, ← mul_add, ann_mul_cre_add, ite_eq_left rfl, mul_one]
  rw [hacomm, map_smul, hXX, map_add, map_smul, map_smul, expectL_cre_ann, expectL_one hn,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

end Onsite

/-! ### Consequences for two eigenstates with the same Green's function -/

section Same

variable {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

lemma moment2_eq_lehmann {h : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian)
    {Ψ : Fock M} {E₀ : ℝ} (hΨ : toFockCLM (ham h V) Ψ = (E₀ : ℂ) • Ψ) :
    ∑ k, ((lehmannPole hH E₀ k : ℝ) : ℂ) ^ 2 • lehmannWeight hH Ψ k = moment2 (ham h V) Ψ := by
  rw [sum_lehmannPole_sq_smul_weight_eq hH hΨ]
  ext i j
  simp only [moment2, of_apply, acomm, commAnn]

/-- With `V` fixed, two normalized eigenstates (of `h + V` and `h' + V`) with the same Green's
function have the same `Σ₂ = M₂ - M₁²`. -/
theorem sigma2_eq_of_greenMat_eq {h h' : Matrix (Fin M) (Fin M) ℂ} (hH : (ham h V).IsHermitian)
    (hH' : (ham h' V).IsHermitian) {Ψ Ψ' : Fock M} {E E' : ℝ}
    (hΨ : toFockCLM (ham h V) Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hΨ' : toFockCLM (ham h' V) Ψ' = (E' : ℂ) • Ψ') (hn' : ‖Ψ'‖ = 1)
    (hG : ∀ z : ℂ, 0 < z.im → greenMat (ham h V) Ψ z = greenMat (ham h' V) Ψ' z) :
    moment2 (ham h V) Ψ - moment1 (ham h V) Ψ * moment1 (ham h V) Ψ =
      moment2 (ham h' V) Ψ' - moment1 (ham h' V) Ψ' * moment1 (ham h' V) Ψ' := by
  have hF : fockMat h V (rdm1 Ψ) = fockMat h' V (rdm1 Ψ') :=
    (hasFirstMoment_greenMat hH hΨ hn).unique
      ((hasFirstMoment_greenMat hH' hΨ' hn').congr fun z hz => (hG z hz).symm)
  have l1 := tendsto_selfEnergy_second h V hH hΨ hn
  have l2 := tendsto_selfEnergy_second h' V hH' hΨ' hn'
  rw [moment2_eq_lehmann hH hΨ] at l1
  rw [moment2_eq_lehmann hH' hΨ'] at l2
  rw [moment1_ham hn, moment1_ham hn']
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [selfEnergy, selfEnergy, hG _ (by simpa using hη), hF]
  congr 1
  abel

/-- **U.7 (consequence)**: for an on-site interaction with `U ≠ 0`, two normalized eigenstates
without coherence between partners and with the same Green's function have, orbital by orbital, `n'
= n` or `n' = 1 - n`. -/
theorem density_of_greenMat_eq_onsite {U : ℝ} (hU : U ≠ 0) {p : Fin M → Fin M}
    (hp : ∀ a, p (p a) = a) (hp' : ∀ a, p a ≠ a) {h h' : Matrix (Fin M) (Fin M) ℂ}
    (hH : (ham h (onsiteV U p)).IsHermitian) (hH' : (ham h' (onsiteV U p)).IsHermitian)
    {Ψ Ψ' : Fock M} {E E' : ℝ}
    (hΨ : toFockCLM (ham h (onsiteV U p)) Ψ = (E : ℂ) • Ψ) (hn : ‖Ψ‖ = 1)
    (hΨ' : toFockCLM (ham h' (onsiteV U p)) Ψ' = (E' : ℂ) • Ψ') (hn' : ‖Ψ'‖ = 1)
    (hspin : ∀ a, rdm1 Ψ a (p a) = 0) (hspin' : ∀ a, rdm1 Ψ' a (p a) = 0)
    (hG : ∀ z : ℂ, 0 < z.im →
      greenMat (ham h (onsiteV U p)) Ψ z = greenMat (ham h' (onsiteV U p)) Ψ' z)
    (a : Fin M) :
    rdm1 Ψ' a a = rdm1 Ψ a a ∨ rdm1 Ψ' a a = 1 - rdm1 Ψ a a := by
  have hS := congrFun (congrFun (sigma2_eq_of_greenMat_eq hH hH' hΨ hn hΨ' hn' hG) (p a)) (p a)
  rw [sigma2_onsite_diag U hp hp' hH hΨ hn hspin, sigma2_onsite_diag U hp hp' hH' hΨ' hn' hspin',
    hp] at hS
  have hU2 : (U : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hU)
  have := mul_left_cancel₀ hU2 hS
  have hfac : (rdm1 Ψ' a a - rdm1 Ψ a a) * (1 - rdm1 Ψ' a a - rdm1 Ψ a a) = 0 := by
    linear_combination -this
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left; linear_combination h1
  · right; linear_combination -h1

end Same

end QM.Green
