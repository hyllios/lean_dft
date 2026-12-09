/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.Hubbard
import QM.ManyBody.ParticleHole

/-!
# Singly occupied states and Lieb's reference states

A configuration of the spin-1/2 Fock space is *singly occupied* when every site carries exactly
one electron: it is `spinConf u uᶜ`, with up spins on `u` and down spins on the complement. With
the sign `soSign u = (-1)^(Σ_{y ∈ u} y + |u|(|u| - 1)/2)` the total spin-flip operators act on these
configurations without Jordan–Wigner signs: if `soEmb g` has the coefficient `soSign u * g u` on
`spinConf u uᶜ`, then `S⁻ (soEmb g) = soEmb (lowerOp g)` and `S⁺ (soEmb g) = soEmb (raiseOp g)`,
where `lowerOp g u = Σ_{x ∉ u} g (u ∪ {x})` and `raiseOp g u = Σ_{x ∈ u} g (u \ {x})`.

On these states we build the reference states of Lieb's proof (E. H. Lieb, PRL 62, 1201 (1989)).
Pair each site `x` of a set `A` with a site `π x` outside `A` (`π` injective on `A`), and let `R` be
the remaining sites. The state `refVec A π k` has, up to the sign `(-1)^{|u \ A|}`, the coefficient
`1` on every configuration with exactly one up spin in each pair `{x, π x}` and exactly `k` down
spins in `R`. For `k = 0` it is a product of singlets on the pairs with all spins of `R` up, so
`S⁺` annihilates it; lowering it gives the other `refVec A π k`.

## Main definitions

* `QM.ManyBody.soSign`, `QM.ManyBody.soEmb`: the singly occupied states.
* `QM.ManyBody.lowerOp`, `QM.ManyBody.raiseOp`: the spin-flip operators on functions of the up set.
* `QM.ManyBody.refRest`, `QM.ManyBody.PairOk`, `QM.ManyBody.refVec`: Lieb's reference states.

## Main results

* `spinMinus_soEmb`, `spinPlus_soEmb`: `S⁻` and `S⁺` act without signs on singly occupied states.
* `soEmb_mem_upDnSector`: sector membership of singly occupied states.
* `lowerOp_refVec`, `raiseOp_refVec_zero`: `lowerOp (refVec k) = -(k + 1) • refVec (k + 1)` and
  `raiseOp (refVec 0) = 0`.
* `card_add_of_refVec_ne_zero`, `exists_refVec_ne_zero`: support of the reference states.
-/

namespace QM.ManyBody

open Matrix Finset

variable {M : ℕ}

/-! ### Jordan–Wigner signs on complementary sets -/

lemma jwSign_mul_jwSign_compl (x : Fin M) (u : Finset (Fin M)) :
    jwSign x u * jwSign x uᶜ = (-1) ^ (x : ℕ) := by
  rw [jwSign, jwSign, ← pow_add, below_add_below_compl]

/-- Removing mode `x` does not change the sign at `x`. -/
lemma jwSign_erase_self (x : Fin M) (s : Finset (Fin M)) : jwSign x (s.erase x) = jwSign x s := by
  unfold jwSign below
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

/-! ### Singly occupied states -/

/-- The sign `(-1)^(Σ_{y ∈ u} y + |u|(|u| - 1)/2)` of a singly occupied configuration. -/
def soSign (u : Finset (Fin M)) : ℂ := (-1) ^ ((∑ y ∈ u, (y : ℕ)) + u.card.choose 2)

lemma soSign_insert {x : Fin M} {u : Finset (Fin M)} (hx : x ∉ u) :
    soSign (insert x u) = (-1) ^ (u.card + (x : ℕ)) * soSign u := by
  unfold soSign
  rw [sum_insert hx, card_insert_of_notMem hx, Nat.choose_succ_succ', Nat.choose_one_right,
    ← pow_add]
  congr 1
  ring

lemma soSign_mul_self (u : Finset (Fin M)) : soSign u * soSign u = 1 := by
  rw [soSign, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- The singly occupied state with coefficient `soSign u * g u` on `spinConf u uᶜ`. -/
noncomputable def soEmb (g : Finset (Fin M) → ℂ) : Fock (M + M) :=
  WithLp.toLp 2 fun w => if dnPart w = (upPart w)ᶜ then soSign (upPart w) * g (upPart w) else 0

lemma soEmb_spinConf (g : Finset (Fin M) → ℂ) (u v : Finset (Fin M)) :
    soEmb g (spinConf u v) = if v = uᶜ then soSign u * g u else 0 := by
  simp [soEmb]

lemma soEmb_smul (c : ℂ) (g : Finset (Fin M) → ℂ) : soEmb (c • g) = c • soEmb g := by
  apply PiLp.ext; intro w
  simp only [soEmb, PiLp.smul_apply, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma soEmb_zero : soEmb (0 : Finset (Fin M) → ℂ) = 0 := by
  apply PiLp.ext; intro w
  simp [soEmb]

/-- `lowerOp g u = Σ_{x ∉ u} g (u ∪ {x})`: the action of `S⁻` on singly occupied states. -/
def lowerOp (g : Finset (Fin M) → ℂ) : Finset (Fin M) → ℂ := fun u => ∑ x ∈ uᶜ, g (insert x u)

/-- `raiseOp g u = Σ_{x ∈ u} g (u \ {x})`: the action of `S⁺` on singly occupied states. -/
def raiseOp (g : Finset (Fin M) → ℂ) : Finset (Fin M) → ℂ := fun u => ∑ x ∈ u, g (u.erase x)

private lemma sum_ite_mem_compl (u : Finset (Fin M)) (f : Fin M → ℂ) :
    ∑ x, (if x ∈ uᶜ then f x else 0) = ∑ x ∈ uᶜ, f x := by
  rw [Finset.sum_ite_mem, univ_inter]

private lemma sum_ite_mem (u : Finset (Fin M)) (f : Fin M → ℂ) :
    ∑ x, (if x ∈ u then f x else 0) = ∑ x ∈ u, f x := by
  rw [Finset.sum_ite_mem, univ_inter]

/-- **`S⁻` on singly occupied states.** -/
theorem spinMinus_soEmb (g : Finset (Fin M) → ℂ) :
    toFockCLM spinMinus (soEmb g) = soEmb (lowerOp g) := by
  apply PiLp.ext; intro w
  rw [← spinConf_parts w]
  generalize upPart w = u
  generalize dnPart w = v
  change (spinMinus *ᵥ (soEmb g).ofLp) (spinConf u v) = soEmb (lowerOp g) (spinConf u v)
  rw [spinMinus, Matrix.sum_mulVec, Finset.sum_apply, soEmb_spinConf]
  have hterm : ∀ x : Fin M, ((cre (dnM x) * ann (upM x)) *ᵥ (soEmb g).ofLp) (spinConf u v) =
      if v = uᶜ then (if x ∈ uᶜ then soSign u * g (insert x u) else 0) else 0 := by
    intro x
    rw [← Matrix.mulVec_mulVec, cre_mulVec]
    by_cases hxv : x ∈ v
    · rw [ite_eq_left ((dnM_mem_spinConf x u v).mpr hxv), spinConf_erase_dnM, ann_mulVec,
        jwSign_dnM]
      by_cases hxu : x ∈ u
      · rw [ite_eq_right (not_not.mpr ((upM_mem_spinConf x u (v.erase x)).mpr hxu)),
          ite_eq_right (fun h : x ∈ uᶜ => Finset.mem_compl.mp h hxu)]
        split_ifs <;> ring
      · rw [ite_eq_left (fun h => hxu ((upM_mem_spinConf x u (v.erase x)).mp h)),
          insert_upM_spinConf, jwSign_upM, ite_eq_left (Finset.mem_compl.mpr hxu)]
        change (-1) ^ u.card * jwSign x (v.erase x) *
          (jwSign x u * soEmb g (spinConf (insert x u) (v.erase x))) = _
        rw [soEmb_spinConf]
        by_cases hv : v = uᶜ
        · subst hv
          rw [ite_eq_left (by rw [Finset.compl_insert]), ite_eq_left rfl, jwSign_erase_self,
            soSign_insert hxu]
          have h2 : ((-1 : ℂ) ^ u.card * (-1) ^ (x : ℕ)) * (-1) ^ (u.card + (x : ℕ)) = 1 := by
            rw [← pow_add, ← pow_add, ← two_mul, pow_mul]; norm_num
          have hj := jwSign_mul_jwSign_compl x u
          linear_combination (soSign u * g (insert x u)) * h2 +
            ((-1) ^ u.card * (-1) ^ (u.card + (x : ℕ)) * soSign u * g (insert x u)) * hj
        · rw [ite_eq_right hv, ite_eq_right]
          · ring
          · intro he
            apply hv
            rw [← Finset.insert_erase hxv, he, Finset.compl_insert,
              Finset.insert_erase (Finset.mem_compl.mpr hxu)]
    · rw [ite_eq_right (fun h => hxv ((dnM_mem_spinConf x u v).mp h))]
      split_ifs with hv hxu
      · subst hv; exact absurd hxu hxv
      · rfl
      · rfl
  simp_rw [hterm]
  by_cases hv : v = uᶜ
  · simp only [hv, ite_true]
    rw [sum_ite_mem_compl, lowerOp, Finset.mul_sum]
  · simp [hv]

/-- **`S⁺` on singly occupied states.** -/
theorem spinPlus_soEmb (g : Finset (Fin M) → ℂ) :
    toFockCLM spinPlus (soEmb g) = soEmb (raiseOp g) := by
  apply PiLp.ext; intro w
  rw [← spinConf_parts w]
  generalize upPart w = u
  generalize dnPart w = v
  change (spinPlus *ᵥ (soEmb g).ofLp) (spinConf u v) = soEmb (raiseOp g) (spinConf u v)
  rw [spinPlus, Matrix.sum_mulVec, Finset.sum_apply, soEmb_spinConf]
  have hterm : ∀ x : Fin M, ((cre (upM x) * ann (dnM x)) *ᵥ (soEmb g).ofLp) (spinConf u v) =
      if v = uᶜ then (if x ∈ u then soSign u * g (u.erase x) else 0) else 0 := by
    intro x
    rw [← Matrix.mulVec_mulVec, cre_mulVec]
    by_cases hxu : x ∈ u
    · obtain ⟨u₀, hxu₀, rfl⟩ : ∃ u₀, x ∉ u₀ ∧ u = insert x u₀ :=
        ⟨u.erase x, Finset.notMem_erase x u, (Finset.insert_erase hxu).symm⟩
      rw [ite_eq_left ((upM_mem_spinConf x _ v).mpr hxu), spinConf_erase_upM, jwSign_upM,
        ann_mulVec, Finset.erase_insert hxu₀, ite_eq_left hxu]
      by_cases hxv : x ∈ v
      · rw [ite_eq_right (not_not.mpr ((dnM_mem_spinConf x u₀ v).mpr hxv))]
        split_ifs with hv
        · subst hv; exact absurd hxu (Finset.mem_compl.mp hxv)
        · ring
      · rw [ite_eq_left (fun h => hxv ((dnM_mem_spinConf x u₀ v).mp h)), insert_dnM_spinConf,
          jwSign_dnM]
        change jwSign x u₀ * ((-1) ^ u₀.card * jwSign x v *
          soEmb g (spinConf u₀ (insert x v))) = _
        rw [soEmb_spinConf]
        by_cases hv : v = (insert x u₀)ᶜ
        · rw [ite_eq_left (by rw [hv, Finset.compl_insert,
              Finset.insert_erase (Finset.mem_compl.mpr hxu₀)]), ite_eq_left hv, hv,
            Finset.compl_insert, jwSign_erase_self, soSign_insert hxu₀]
          have h3 : (-1 : ℂ) ^ (u₀.card + (x : ℕ)) = (-1) ^ u₀.card * (-1) ^ (x : ℕ) :=
            pow_add _ _ _
          have hj := jwSign_mul_jwSign_compl x u₀
          linear_combination ((-1 : ℂ) ^ u₀.card * soSign u₀ * g u₀) * hj - (soSign u₀ * g u₀) * h3
        · rw [ite_eq_right hv, ite_eq_right]
          · ring
          · intro he
            apply hv
            rw [Finset.compl_insert, ← he, Finset.erase_insert hxv]
    · rw [ite_eq_right (fun h => hxu ((upM_mem_spinConf x u v).mp h))]
      split_ifs <;> rfl
  simp_rw [hterm]
  by_cases hv : v = uᶜ
  · simp only [hv, ite_true]
    rw [sum_ite_mem, raiseOp, Finset.mul_sum]
  · simp [hv]

/-- A singly occupied state supported on up sets of size `a` lies in the sector `(a, M - a)`. -/
theorem soEmb_mem_upDnSector {g : Finset (Fin M) → ℂ} {a : ℕ}
    (hg : ∀ u, g u ≠ 0 → u.card = a) : soEmb g ∈ upDnSector M a (M - a) := by
  rw [mem_upDnSector_iff]
  intro w hw
  rw [← spinConf_parts w] at hw ⊢
  rw [soEmb_spinConf] at hw
  split_ifs at hw with h
  · have hc := hg _ (right_ne_zero_of_mul hw)
    simp only [upPart_spinConf, dnPart_spinConf, h, card_compl, Fintype.card_fin, hc, and_self]
  · exact absurd rfl hw

/-! ### Lieb's reference states -/

section Reference

variable (A : Finset (Fin M)) (π : Fin M → Fin M)

/-- The sites that are neither in `A` nor paired with a site of `A`. -/
def refRest : Finset (Fin M) := (A ∪ A.image π)ᶜ

/-- Each pair `{x, π x}`, `x ∈ A`, carries exactly one up spin. -/
def PairOk (u : Finset (Fin M)) : Prop := ∀ x ∈ A, (x ∈ u ↔ π x ∉ u)

open Classical in
/-- Lieb's reference state, as a function of the up set: `(-1)^{|u \ A|}` when every pair carries
one up spin and exactly `k` sites of `refRest A π` carry a down spin, `0` otherwise. -/
noncomputable def refVec (k : ℕ) (u : Finset (Fin M)) : ℂ :=
  if PairOk A π u ∧ (refRest A π \ u).card = k then (-1) ^ (u \ A).card else 0

variable {A π}

lemma refVec_of_cond {k : ℕ} {u : Finset (Fin M)} (h : PairOk A π u ∧ (refRest A π \ u).card = k) :
    refVec A π k u = (-1) ^ (u \ A).card := by
  classical
  simp only [refVec, ite_eq_left h]

lemma refVec_of_not_cond {k : ℕ} {u : Finset (Fin M)}
    (h : ¬ (PairOk A π u ∧ (refRest A π \ u).card = k)) : refVec A π k u = 0 := by
  classical
  simp only [refVec, ite_eq_right h]

lemma cond_of_refVec_ne_zero {k : ℕ} {u : Finset (Fin M)} (h : refVec A π k u ≠ 0) :
    PairOk A π u ∧ (refRest A π \ u).card = k := by
  by_contra hc; exact h (refVec_of_not_cond hc)

variable (hπA : ∀ x ∈ A, π x ∉ A) (hπinj : ∀ x ∈ A, ∀ y ∈ A, π x = π y → x = y)
include hπA hπinj

/-- A sum over all sites splits into the rest and the pairs. -/
lemma sum_univ_pairs {β : Type*} [AddCommMonoid β] (F : Fin M → β) :
    ∑ x, F x = ∑ x ∈ refRest A π, F x + ∑ y ∈ A, (F y + F (π y)) := by
  have hdisj : Disjoint A (A.image π) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    exact hπA y hy hx
  rw [← Finset.sum_compl_add_sum (A ∪ A.image π), refRest, Finset.sum_union hdisj,
    Finset.sum_image (fun x hx y hy h => hπinj x hx y hy h), Finset.sum_add_distrib]

omit hπA hπinj in
lemma mem_refRest_iff {x : Fin M} : x ∈ refRest A π ↔ x ∉ A ∧ ∀ y ∈ A, π y ≠ x := by
  simp [refRest]

omit hπA hπinj in
lemma not_mem_refRest_of_mem {y : Fin M} (hy : y ∈ A) : y ∉ refRest A π := by
  rw [mem_refRest_iff]; tauto

omit hπA hπinj in
lemma not_mem_refRest_image {y : Fin M} (hy : y ∈ A) : π y ∉ refRest A π := by
  rw [mem_refRest_iff]; exact fun h => h.2 y hy rfl

omit hπA hπinj in
/-- Changing `u` at one site `z` that is not in `A` and not paired leaves `PairOk` unchanged. -/
lemma pairOk_iff_of_rest {u u' : Finset (Fin M)} {z : Fin M} (hz : z ∈ refRest A π)
    (h : ∀ w, w ≠ z → (w ∈ u' ↔ w ∈ u)) : PairOk A π u' ↔ PairOk A π u := by
  rw [mem_refRest_iff] at hz
  have hA : ∀ x ∈ A, x ≠ z := fun x hx hxz => hz.1 (hxz ▸ hx)
  have hπ : ∀ x ∈ A, π x ≠ z := fun x hx => hz.2 x hx
  constructor
  · intro hp x hx
    rw [← h x (hA x hx), ← h (π x) (hπ x hx)]; exact hp x hx
  · intro hp x hx
    rw [h x (hA x hx), h (π x) (hπ x hx)]; exact hp x hx

/-- Changing `u` only on the pair of `y` leaves the other pair conditions unchanged. -/
lemma pairOk_iff_of_pair {u u' : Finset (Fin M)} {y : Fin M} (hy : y ∈ A)
    (h : ∀ w, w ≠ y → w ≠ π y → (w ∈ u' ↔ w ∈ u)) (hpair : y ∈ u' ↔ π y ∉ u') :
    PairOk A π u' ↔ ∀ x ∈ A, x ≠ y → (x ∈ u ↔ π x ∉ u) := by
  have hne1 : ∀ x ∈ A, x ≠ π y := fun x hx hxy => hπA y hy (hxy ▸ hx)
  have hne2 : ∀ x ∈ A, π x ≠ y := fun x hx hxy => hπA x hx (hxy.symm ▸ hy)
  have hne3 : ∀ x ∈ A, x ≠ y → π x ≠ π y := fun x hx hxy he => hxy (hπinj x hx y hy he)
  constructor
  · intro hp x hx hxy
    rw [← h x hxy (hne1 x hx), ← h (π x) (hne2 x hx) (hne3 x hx hxy)]; exact hp x hx
  · intro hp x hx
    by_cases hxy : x = y
    · subst hxy; exact hpair
    · rw [h x hxy (hne1 x hx), h (π x) (hne2 x hx) (hne3 x hx hxy)]; exact hp x hx hxy

omit hπA hπinj in
private lemma sdiff_card_insert_of_mem_A {u : Finset (Fin M)} {y : Fin M} (hy : y ∈ A) :
    (insert y u \ A).card = (u \ A).card := by
  rw [Finset.insert_sdiff_of_mem _ hy]

omit hπA hπinj in
private lemma sdiff_card_insert_of_not_mem_A {u : Finset (Fin M)} {z : Fin M} (hz : z ∉ A)
    (hzu : z ∉ u) : (insert z u \ A).card = (u \ A).card + 1 := by
  rw [Finset.insert_sdiff_of_notMem _ hz, Finset.card_insert_of_notMem]
  simp [hzu]

omit hπA hπinj in
private lemma refRest_sdiff_insert_of_not_mem {u : Finset (Fin M)} {z : Fin M}
    (hz : z ∉ refRest A π) : refRest A π \ insert z u = refRest A π \ u := by
  ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hw => hz (hw ▸ h1), h2⟩

omit hπA hπinj in
private lemma refRest_sdiff_erase_of_not_mem {u : Finset (Fin M)} {z : Fin M}
    (hz : z ∉ refRest A π) : refRest A π \ u.erase z = refRest A π \ u := by
  ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hw => h2 (fun hwz => hz (hwz ▸ h1)) hw⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ hw => h2 hw⟩

/-- The pair terms of `lowerOp (refVec k)` cancel. -/
private lemma pair_insert_cancel (k : ℕ) (u : Finset (Fin M)) {y : Fin M} (hy : y ∈ A) :
    (if y ∈ uᶜ then refVec A π k (insert y u) else 0) +
      (if π y ∈ uᶜ then refVec A π k (insert (π y) u) else 0) = 0 := by
  have hyπ : π y ∉ A := hπA y hy
  have hne : y ≠ π y := fun h => hyπ (h ▸ hy)
  simp only [Finset.mem_compl]
  by_cases h1 : y ∈ u <;> by_cases h2 : π y ∈ u
  · simp [h1, h2]
  · rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2, zero_add]
    refine refVec_of_not_cond fun hc => ?_
    have := hc.1 y hy
    simp only [Finset.mem_insert, true_or, not_true_eq_false, iff_false] at this
    exact this (Or.inr h1)
  · rw [ite_eq_left h1, ite_eq_right (not_not.mpr h2), add_zero]
    refine refVec_of_not_cond fun hc => ?_
    have := hc.1 y hy
    simp only [Finset.mem_insert, true_or, true_iff] at this
    exact this (Or.inr h2)
  · rw [ite_eq_left h1, ite_eq_left h2]
    have hQ1 := pairOk_iff_of_pair hπA hπinj (u := u) (u' := insert y u) hy
      (fun w hw _ => by simp [hw]) (by simp [hne.symm, h2])
    have hQ2 := pairOk_iff_of_pair hπA hπinj (u := u) (u' := insert (π y) u) hy
      (fun w _ hw => by simp [hw]) (by simp [hne, h1])
    have hR1 := refRest_sdiff_insert_of_not_mem (π := π) (u := u) (not_mem_refRest_of_mem hy)
    have hR2 := refRest_sdiff_insert_of_not_mem (π := π) (u := u) (not_mem_refRest_image hy)
    by_cases hc : (∀ x ∈ A, x ≠ y → (x ∈ u ↔ π x ∉ u)) ∧ (refRest A π \ u).card = k
    · rw [refVec_of_cond ⟨hQ1.mpr hc.1, hR1 ▸ hc.2⟩, refVec_of_cond ⟨hQ2.mpr hc.1, hR2 ▸ hc.2⟩,
        sdiff_card_insert_of_mem_A hy, sdiff_card_insert_of_not_mem_A hyπ h2, pow_succ]
      ring
    · rw [refVec_of_not_cond (by rw [hQ1, hR1]; exact hc),
        refVec_of_not_cond (by rw [hQ2, hR2]; exact hc), add_zero]

/-- **Lowering the reference states**: `lowerOp (refVec k) = -(k + 1) • refVec (k + 1)`. -/
theorem lowerOp_refVec (k : ℕ) :
    lowerOp (refVec A π k) = (-((k : ℂ) + 1)) • refVec A π (k + 1) := by
  funext u
  rw [lowerOp, ← sum_ite_mem_compl, sum_univ_pairs hπA hπinj,
    Finset.sum_eq_zero (fun y hy => pair_insert_cancel hπA hπinj k u hy), add_zero,
    Pi.smul_apply, smul_eq_mul]
  have hrest : ∀ x ∈ refRest A π, x ∉ u →
      (PairOk A π (insert x u) ↔ PairOk A π u) ∧
        (refRest A π \ insert x u).card + 1 = (refRest A π \ u).card ∧
        (insert x u \ A).card = (u \ A).card + 1 := by
    intro x hx hxu
    refine ⟨pairOk_iff_of_rest hx (fun w hw => by simp [hw]), ?_, ?_⟩
    · have : refRest A π \ insert x u = (refRest A π \ u).erase x := by
        ext w; simp [and_comm, and_assoc, not_or]
      rw [this, Finset.card_erase_add_one (by simp [hx, hxu])]
    · exact sdiff_card_insert_of_not_mem_A (mem_refRest_iff.mp hx).1 hxu
  by_cases hc : PairOk A π u ∧ (refRest A π \ u).card = k + 1
  · rw [refVec_of_cond hc]
    have hterm : ∀ x ∈ refRest A π, (if x ∈ uᶜ then refVec A π k (insert x u) else 0) =
        (if x ∈ u then 0 else 1) * (-(-1) ^ (u \ A).card) := by
      intro x hx
      by_cases hxu : x ∈ u
      · simp [hxu]
      · obtain ⟨h1, h2, h3⟩ := hrest x hx hxu
        rw [ite_eq_left (Finset.mem_compl.mpr hxu), ite_eq_right hxu,
          refVec_of_cond ⟨h1.mpr hc.1, by omega⟩, h3, pow_succ]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hcount : ∑ x ∈ refRest A π, (if x ∈ u then (0 : ℂ) else 1) = (k : ℂ) + 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.sdiff_eq_filter, hc.2]
      push_cast; ring
    rw [hcount]; ring
  · rw [refVec_of_not_cond hc, mul_zero]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxu : x ∈ u
    · simp [hxu]
    · obtain ⟨h1, h2, -⟩ := hrest x hx hxu
      rw [ite_eq_left (Finset.mem_compl.mpr hxu)]
      exact refVec_of_not_cond fun hc' => hc ⟨h1.mp hc'.1, by omega⟩

/-- **The top reference state is a highest-weight state**: `raiseOp (refVec 0) = 0`. -/
theorem raiseOp_refVec_zero : raiseOp (refVec A π 0) = 0 := by
  funext u
  rw [raiseOp, ← sum_ite_mem, sum_univ_pairs hπA hπinj, Pi.zero_apply]
  have hR : ∀ x ∈ refRest A π, (if x ∈ u then refVec A π 0 (u.erase x) else 0) = 0 := by
    intro x hx
    split_ifs with hxu
    · refine refVec_of_not_cond fun hc => ?_
      have hmem : x ∈ refRest A π \ u.erase x := by simp [hx]
      rw [Finset.card_eq_zero.mp hc.2] at hmem
      simp at hmem
    · rfl
  rw [Finset.sum_eq_zero hR, zero_add]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hyπ : π y ∉ A := hπA y hy
  have hne : y ≠ π y := fun h => hyπ (h ▸ hy)
  by_cases h1 : y ∈ u <;> by_cases h2 : π y ∈ u
  · rw [ite_eq_left h1, ite_eq_left h2]
    have hQ1 := pairOk_iff_of_pair hπA hπinj (u := u) (u' := u.erase y) hy
      (fun w hw _ => by simp [hw]) (by simp [hne.symm, h2])
    have hQ2 := pairOk_iff_of_pair hπA hπinj (u := u) (u' := u.erase (π y)) hy
      (fun w _ hw => by simp [hw]) (by simp [hne, h1])
    have hR1 := refRest_sdiff_erase_of_not_mem (π := π) (u := u) (not_mem_refRest_of_mem hy)
    have hR2 := refRest_sdiff_erase_of_not_mem (π := π) (u := u) (not_mem_refRest_image hy)
    by_cases hc : (∀ x ∈ A, x ≠ y → (x ∈ u ↔ π x ∉ u)) ∧ (refRest A π \ u).card = 0
    · rw [refVec_of_cond ⟨hQ1.mpr hc.1, hR1 ▸ hc.2⟩, refVec_of_cond ⟨hQ2.mpr hc.1, hR2 ▸ hc.2⟩]
      have hs1 : (u.erase y \ A).card = (u \ A).card := by
        rw [Finset.erase_sdiff_comm, Finset.erase_eq_of_notMem (by simp [hy])]
      have hs2 : (u.erase (π y) \ A).card + 1 = (u \ A).card := by
        rw [Finset.erase_sdiff_comm, Finset.card_erase_add_one (by simp [h2, hyπ])]
      rw [hs1, ← hs2, pow_succ]
      ring
    · rw [refVec_of_not_cond (by rw [hQ1, hR1]; exact hc),
        refVec_of_not_cond (by rw [hQ2, hR2]; exact hc), add_zero]
  · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    refine refVec_of_not_cond fun hc => ?_
    have := hc.1 y hy
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff, not_not] at this
    exact h2 this.2
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    refine refVec_of_not_cond fun hc => ?_
    have := hc.1 y hy
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true,
      iff_true] at this
    exact h1 this.2
  · simp [h1, h2]

/-- **Support of the reference states**: a configuration in the support of `refVec A π k` has
`|u| + k = M - |A|` up spins. -/
theorem card_add_of_refVec_ne_zero {k : ℕ} {u : Finset (Fin M)} (h : refVec A π k u ≠ 0) :
    u.card + k = M - A.card := by
  obtain ⟨hp, hk⟩ := cond_of_refVec_ne_zero h
  have hu := sum_univ_pairs hπA hπinj (fun x => if x ∈ u then 1 else 0)
  have hM := sum_univ_pairs hπA hπinj (fun _ => (1 : ℕ))
  have hpair : ∀ y ∈ A, ((if y ∈ u then 1 else 0) + if π y ∈ u then 1 else 0) = 1 := by
    intro y hy
    have := hp y hy
    by_cases h1 : y ∈ u
    · simp [h1, this.mp h1]
    · have h2 : π y ∈ u := by by_contra h2; exact h1 (this.mpr h2)
      simp [h1, h2]
  rw [Finset.sum_congr rfl hpair] at hu
  simp only [Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hu
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hM
  have hsplit := Finset.card_sdiff_add_card_inter (refRest A π) u
  omega

/-- **The reference states are nonzero** for `k ≤ M - 2|A|`. -/
theorem exists_refVec_ne_zero {k : ℕ} (hk : k + 2 * A.card ≤ M) :
    ∃ u, refVec A π k u ≠ 0 := by
  have hM := sum_univ_pairs hπA hπinj (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hM
  obtain ⟨T, hTR, hTk⟩ := Finset.exists_subset_card_eq (s := refRest A π) (n := k) (by omega)
  refine ⟨A ∪ (refRest A π \ T), ?_⟩
  have hp : PairOk A π (A ∪ (refRest A π \ T)) := by
    intro x hx
    have h1 := hπA x hx
    have h2 := not_mem_refRest_image (π := π) hx
    simp [hx, h1, h2]
  have hR : refRest A π \ (A ∪ (refRest A π \ T)) = T := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not]
    constructor
    · rintro ⟨h1, -, h2⟩; exact h2 h1
    · intro hw
      have hwR := hTR hw
      exact ⟨hwR, fun hwA => mem_refRest_iff.mp hwR |>.1 hwA, fun _ => hw⟩
  rw [refVec_of_cond ⟨hp, by rw [hR, hTk]⟩]
  exact pow_ne_zero _ (by norm_num)

end Reference

end QM.ManyBody
