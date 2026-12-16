/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Wavefunction.SizeConsistency

/-!
# Hubbard dimers in determinant space

Each spin species on a fragment has four occupation states, ordered as vacuum,
bonding, antibonding, and both. Determinants put spin up before spin down and
order the first fragment before the second. Number-conserving local bilinears
therefore act on their own factors without a fermionic parity string.

## Main results

* `paired_action` identifies the invariant four-determinant matrix.
* `ground_state` and `ground_eigenspace` give the energy and the entire ground-state line.
* `cid_minimum` proves a strict inequality for the minimum over all doubles.
* `zero_hopping` verifies equality at the boundary.
* `split_cid` separates the three coupled configurations from the other doubles.
-/

noncomputable section

open Finset Matrix Real

namespace QM.ManyBody.TwoDimerCID

abbrev SpinOcc := Fin 4
abbrev Fragment := SpinOcc × SpinOcc
abbrev Config := Fragment × Fragment

private def count : SpinOcc → ℕ := ![0,1,1,2]
private def kinetic : SpinOcc → ℝ := ![0,-1,1,0]
private def singly : SpinOcc → ℝ := ![0,1,1,0]
private def flip : SpinOcc → SpinOcc := ![0,2,1,3]

/-- Annihilators for bonding and antibonding orbitals of one spin, including
the minus sign for removing the second orbital from the double occupation. -/
private def bondAnn : Matrix SpinOcc SpinOcc ℝ := !![0,1,0,0; 0,0,0,0; 0,0,0,1; 0,0,0,0]
private def antiAnn : Matrix SpinOcc SpinOcc ℝ := !![0,0,1,0; 0,0,0,-1; 0,0,0,0; 0,0,0,0]

private def leftAnn := (1 / sqrt 2) • (bondAnn + antiAnn)
private def rightAnn := (1 / sqrt 2) • (bondAnn - antiAnn)
private def siteNumber (L : Matrix SpinOcc SpinOcc ℝ) := L.transpose * L
private def hop := -(leftAnn.transpose * rightAnn + rightAnn.transpose * leftAnn)

/-- The site-basis Hubbard action, evaluated in the normalized molecular orbitals. -/
def siteAction (t U : ℝ) (f : Fragment → ℝ) (p : Fragment) : ℝ :=
  t*((∑ i, hop p.1 i * f (i,p.2)) + ∑ j, hop p.2 j * f (p.1,j)) +
  U*∑ i, ∑ j, (siteNumber leftAnn p.1 i * siteNumber leftAnn p.2 j +
    siteNumber rightAnn p.1 i * siteNumber rightAnn p.2 j)*f (i,j)

private def diagonal (p : Fragment) (t U : ℝ) :=
  t*(kinetic p.1+kinetic p.2) + U/2*(count p.1 : ℝ)*(count p.2 : ℝ)
private def cross (p : Fragment) := singly p.1*singly p.2
private def partner (p : Fragment) : Fragment := (flip p.1,flip p.2)

private def localH (t U : ℝ) (f : Fragment → ℝ) (p : Fragment) :=
  diagonal p t U*f p + U/2*cross p*f (partner p)

private def occupied : SpinOcc → Finset (Fin 2) := ![∅,{0},{1},{0,1}]

/-- The two small signed matrices are the annihilators of the repository Fock space. -/
theorem orbital_annihilators (i j : SpinOcc) :
    (bondAnn i j : ℂ) = ann 0 (occupied i) (occupied j) ∧
    (antiAnn i j : ℂ) = ann 1 (occupied i) (occupied j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [ann_apply,occupied,bondAnn,antiAnn,jwSign,below,Finset.filter_insert,
      Finset.ext_iff,Fin.forall_fin_succ]
  rw [show ({x ∈ ({0} : Finset (Fin 2)) | x = 0}) = {0} by decide]
  norm_num

private def spinBlock (p : Config) : Fin 4 → SpinOcc := ![p.1.1,p.1.2,p.2.1,p.2.2]

/-- The occupied spin-orbital set in the eight-mode Fock convention. -/
def determinant (p : Config) : Finset (Fin 8) :=
  univ.filter fun k => (finProdFinEquiv.symm k : Fin 4 × Fin 2).2 ∈
    occupied (spinBlock p (finProdFinEquiv.symm k : Fin 4 × Fin 2).1)

private def readSpin (s : Finset (Fin 8)) (i : Fin 4) : SpinOcc :=
  if finProdFinEquiv (i,(0 : Fin 2)) ∈ s then
    if finProdFinEquiv (i,(1 : Fin 2)) ∈ s then 3 else 1
  else if finProdFinEquiv (i,(1 : Fin 2)) ∈ s then 2 else 0

/-- Tuple coordinates enumerate the full eight-mode Fock basis bijectively. -/
theorem determinant_bijective : Function.Bijective determinant := by
  let decode (s : Finset (Fin 8)) : Config :=
    ((readSpin s 0,readSpin s 1),(readSpin s 2,readSpin s 3))
  have h : Function.LeftInverse decode determinant := by
    rintro ⟨⟨a,b⟩,j⟩
    fin_cases a <;> revert b j <;> decide
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h.injective,by simp [Config,Fragment,SpinOcc]⟩

private theorem local_rules (i j : SpinOcc) :
    hop i j = (if i = j then kinetic i else 0) ∧
    siteNumber leftAnn i j = ((if i = j then (count i : ℝ) else 0) +
      (if flip i = j then singly i else 0))/2 ∧
    siteNumber rightAnn i j = ((if i = j then (count i : ℝ) else 0) -
      (if flip i = j then singly i else 0))/2 := by
  have hs : (sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> refine ⟨?_,?_,?_⟩ <;>
    norm_num [hop,siteNumber,leftAnn,rightAnn,bondAnn,antiAnn,Matrix.mul_apply,
      Fin.sum_univ_four,count,kinetic,flip,singly,Matrix.transpose_apply] <;>
    field_simp <;> nlinarith

theorem siteAction_eq (t U : ℝ) (f : Fragment → ℝ) (p : Fragment) :
    siteAction t U f p = diagonal p t U*f p + U/2*cross p*f (partner p) := by
  have h (i j : SpinOcc) :
      (siteNumber leftAnn p.1 i * siteNumber leftAnn p.2 j +
        siteNumber rightAnn p.1 i * siteNumber rightAnn p.2 j)*f (i,j) =
      (if p.1 = i then if p.2 = j then (count p.1 : ℝ)*(count p.2 : ℝ)*f (i,j)/2
        else 0 else 0) +
      (if flip p.1 = i then if flip p.2 = j then cross p*f (i,j)/2 else 0 else 0) := by
    rw [(local_rules _ _).2.1,(local_rules _ _).2.1,(local_rules _ _).2.2,(local_rules _ _).2.2]
    simp only [cross]
    split_ifs <;> ring
  unfold siteAction
  simp_rw [h,Finset.sum_add_distrib,(local_rules _ _).1,ite_mul,zero_mul]
  simp [Finset.sum_ite_irrel,diagonal,partner]
  ring

/-- Two uncoupled Hubbard fragments acting on determinant amplitudes. -/
def action (t U : ℝ) (f : Config → ℝ) (p : Config) :=
  siteAction t U (fun i => f (i,p.2)) p.1 + siteAction t U (fun j => f (p.1,j)) p.2

private theorem action_eq (t U : ℝ) (f : Config → ℝ) (p : Config) :
    action t U f p =
      localH t U (fun i => f (i,p.2)) p.1 + localH t U (fun j => f (p.1,j)) p.2 := by
  simp only [action,siteAction_eq,localH]

abbrev G : Fragment := (1,1)
abbrev D : Fragment := (2,2)

private def particles (p : Fragment) := count p.1 + count p.2
private def virtuals : SpinOcc → ℕ := ![0,0,1,1]
private def rankOn (p : Fragment) := virtuals p.1 + virtuals p.2

/-- All four-electron determinants, including interfragment charge transfers. -/
def HalfFilled (p : Config) := particles p.1 + particles p.2 = 4

/-- Reference and determinants obtained by exactly two substitutions from GG. -/
def CID (p : Config) := HalfFilled p ∧ (rankOn p.1 + rankOn p.2 = 0 ∨ rankOn p.1 + rankOn p.2 = 2)

instance (p : Config) : Decidable (HalfFilled p) := inferInstanceAs (Decidable (_ = 4))
instance (p : Config) : Decidable (CID p) := by unfold CID; infer_instance

theorem determinant_counts :
    (univ.filter HalfFilled).card = 70 ∧ (univ.filter CID).card = 37 := by decide

private def energy (t U : ℝ) := (U-sqrt (U^2+16*t^2))/2
private def alpha (t U : ℝ) := -2*t+U/2-energy t U
private def beta (t U : ℝ) := 2*t+U/2-energy t U

private theorem gaps {t U : ℝ} (ht : 0 < t) (hU : 0 < U) :
    0 < alpha t U ∧ 0 < beta t U ∧ alpha t U * beta t U = (U/2)^2 ∧
    energy t U < 0 ∧ energy t U < U/2-t := by
  let s := sqrt (U^2+16*t^2)
  have hs : s^2 = U^2+16*t^2 := sq_sqrt (by positivity)
  have h4 : 4*t < s := (lt_sqrt (by positivity)).2 (by nlinarith [sq_pos_of_pos hU])
  have hu : U < s := (lt_sqrt hU.le).2 (by nlinarith [sq_pos_of_pos ht])
  change 0 < -2*t+U/2-(U-s)/2 ∧ 0 < 2*t+U/2-(U-s)/2 ∧
    (-2*t+U/2-(U-s)/2)*(2*t+U/2-(U-s)/2) = (U/2)^2 ∧
    (U-s)/2 < 0 ∧ (U-s)/2 < U/2-t
  exact ⟨by linarith,by linarith,by nlinarith,by linarith,by linarith⟩

private def cost (t U : ℝ) (p : Fragment) :=
  if p = G ∨ p = D then 0 else
    diagonal p t U - U/2*((particles p : ℝ)-2) - energy t U - U/2*cross p

private theorem cost_pos {t U : ℝ} (ht : 0 < t) (hU : 0 < U) {p : Fragment}
    (hp : ¬(p = G ∨ p = D)) : 0 < cost t U p := by
  obtain ⟨_,_,_,he,h1⟩ := gaps ht hU
  simp only [cost,ite_eq_right_iff.mpr (fun h => (hp h).elim)]
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;>
    first | exact (hp (by decide)).elim
          | (norm_num [diagonal,particles,count,kinetic,cross,singly]; linarith)

private def defect (t U : ℝ) (f : Fragment → ℝ) :=
  ∑ p, (f p*localH t U f p - (energy t U+U/2*((particles p : ℝ)-2))*(f p)^2)

private theorem defect_eq {t U : ℝ} (ht : 0 < t) (hU : 0 < U) (f : Fragment → ℝ) :
    defect t U f = (∑ p, cost t U p*(f p)^2) + U/2*(f (1,2)+f (2,1))^2 +
      (alpha t U*f G+U/2*f D)^2/alpha t U := by
  obtain ⟨ha,_,hab,_,_⟩ := gaps ht hU
  have hp : (alpha t U*f G+U/2*f D)^2/alpha t U =
      alpha t U*(f G)^2+U*f G*f D+beta t U*(f D)^2 := by
    apply (div_eq_iff ha.ne').2
    linear_combination -(f D)^2*hab
  rw [hp]
  norm_num [defect,localH,cost,Fintype.sum_prod_type,Fin.sum_univ_four,
    alpha,beta,particles,diagonal,count,kinetic,cross,singly,partner,flip,G,D]
  ring

private def orbital (t U : ℝ) (p : Fragment) :=
  if p = G then U/2 else if p = D then -alpha t U else 0

private theorem local_min {t U : ℝ} (ht : 0 < t) (hU : 0 < U) (f : Fragment → ℝ) :
    0 ≤ defect t U f ∧ (defect t U f = 0 →
      ∀ p, f p = (f G/(U/2))*orbital t U p) := by
  have hc (p : Fragment) : 0 ≤ cost t U p := by
    by_cases h : p = G ∨ p = D
    · simp [cost,h]
    · exact (cost_pos ht hU h).le
  have hn (p : Fragment) : 0 ≤ cost t U p*(f p)^2 := mul_nonneg (hc p) (sq_nonneg _)
  have hs := Finset.sum_nonneg (s := univ) (fun p _ => hn p)
  have hm : 0 ≤ U/2*(f (1,2)+f (2,1))^2 := by positivity
  have ha := (gaps ht hU).1
  have hp : 0 ≤ (alpha t U*f G+U/2*f D)^2/alpha t U := by positivity
  rw [defect_eq ht hU]
  refine ⟨by linarith,?_⟩
  intro hz p
  by_cases hg : p = G
  · subst p; simp [orbital]; field_simp
  by_cases hd : p = D
  · subst p
    have H : (alpha t U*f G+U/2*f D)^2/alpha t U = 0 := by linarith
    have H' : alpha t U*f G+U/2*f D = 0 := by
      exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp H).resolve_right ha.ne')
    simp [orbital,show D ≠ G by decide]
    field_simp
    linarith
  have H := Finset.single_le_sum (f := fun p => cost t U p*(f p)^2)
    (fun p _ => hn p) (mem_univ p)
  have hzero : cost t U p*(f p)^2 = 0 := by linarith [hn p]
  have hcost := cost_pos ht hU (not_or.mpr ⟨hg,hd⟩)
  simpa [orbital,hg,hd] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hcost.ne')

/-- Determinant ordering of the closed-shell fragment pairs. -/
def paired : Fin 4 → Config := ![(G,G),(D,G),(G,D),(D,D)]

theorem cid_paired (i : Fin 4) : CID (paired i) ↔ i ≠ 3 := by fin_cases i <;> decide

/-- Embedding the four closed-shell coefficients into the whole determinant space. -/
def embed (x : Fin 4 → ℝ) (p : Config) :=
  if p = paired 0 then x 0 else if p = paired 1 then x 1 else
  if p = paired 2 then x 2 else if p = paired 3 then x 3 else 0

private theorem selected (p : Fragment) : p = G ∨ p = D ↔ partner p = G ∨ partner p = D := by
  revert p
  decide

private theorem embed_zero_left (x : Fin 4 → ℝ) {i : Fragment} (hi : ¬(i = G ∨ i = D))
    (j : Fragment) : embed x (i,j) = 0 := by
  simp [embed,paired,not_or.mp hi]

private theorem embed_zero_right (x : Fin 4 → ℝ) (i : Fragment) {j : Fragment}
    (hj : ¬(j = G ∨ j = D)) : embed x (i,j) = 0 := by
  simp [embed,paired,not_or.mp hj]

/-- Equality as full-space vectors proves invariance as well as identifying the matrix. -/
theorem paired_action (t U : ℝ) (x : Fin 4 → ℝ) :
    action t U (embed x) = embed (ciTwo (-2*t+U/2) (2*t+U/2) (U/2) *ᵥ x) := by
  funext ⟨i,j⟩
  rw [action_eq]
  dsimp only [localH]
  by_cases hi : i = G ∨ i = D
  · by_cases hj : j = G ∨ j = D
    · rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        norm_num [embed,paired,ciTwo,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
          G,D,partner,diagonal,count,kinetic,cross,singly,flip] <;> ring
    · simp [embed_zero_right _ _ hj,embed_zero_right _ _ (mt (selected j).mpr hj)]
  · simp [embed_zero_left _ hi,embed_zero_left _ (mt (selected i).mpr hi)]

/-- The neutral sector contains every determinant with four occupied modes. -/
theorem halfFilled_iff_card (p : Config) : HalfFilled p ↔ (determinant p).card = 4 := by
  obtain ⟨⟨a,b⟩,j⟩ := p
  fin_cases a <;> revert b j <;> decide

/-- The CID condition is precisely a four-electron set with zero or two
occupied orbitals outside the reference determinant. -/
theorem cid_iff_substitutions (p : Config) : CID p ↔
    (determinant p).card = 4 ∧ ((determinant p \ determinant (G,G)).card = 0 ∨
      (determinant p \ determinant (G,G)).card = 2) := by
  obtain ⟨⟨a,b⟩,j⟩ := p
  fin_cases a <;> revert b j <;> decide

/-- The three surviving paired coordinates give the doubles-truncated block. -/
theorem cid_paired_matrix (a b c : ℝ) (i j : Fin 3) :
    ciTwo a b c i.castSucc j.castSucc = cidTwo a b c i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The CID projection restricted to the invariant block discards exactly DD. -/
theorem project_paired (x : Fin 4 → ℝ) (p : Config) :
    (if CID p then embed x p else 0) = embed ![x 0,x 1,x 2,0] p := by
  by_cases h : ∃ i, p = paired i
  · obtain ⟨i,rfl⟩ := h
    fin_cases i <;> norm_num [embed,paired,CID,HalfFilled,particles,rankOn,count,virtuals,G,D]
  · have hn := not_exists.mp h
    simp [embed,hn]

private def realDefect (t U : ℝ) (f : Config → ℝ) :=
  ∑ p, (f p*action t U f p - 2*energy t U*(f p)^2)

private theorem separate {f : Config → ℝ} (hf : ∀ p, ¬HalfFilled p → f p = 0) (t U : ℝ) :
    realDefect t U f = (∑ j, defect t U (fun i => f (i,j))) +
      ∑ i, defect t U (fun j => f (i,j)) := by
  unfold realDefect defect
  rw [Fintype.sum_prod_type,Finset.sum_comm (f := fun j i =>
    f (i,j)*localH t U (fun k => f (k,j)) i -
      (energy t U+U/2*((particles i : ℝ)-2))*f (i,j)^2)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [action_eq]
  by_cases h : HalfFilled (i,j)
  · have hn : (particles i : ℝ)+(particles j : ℝ) = 4 := by
      exact_mod_cast (show particles i+particles j = 4 from h)
    dsimp only
    linear_combination U/2*f (i,j)^2*hn
  · simp [hf _ h]

private def ground (t U : ℝ) (p : Config) := orbital t U p.1*orbital t U p.2

private theorem real_min {t U : ℝ} (ht : 0 < t) (hU : 0 < U) {f : Config → ℝ}
    (hf : ∀ p, ¬HalfFilled p → f p = 0) :
    0 ≤ realDefect t U f ∧ (realDefect t U f = 0 →
      ∀ p, f p = (f (G,G)/(U/2)^2)*ground t U p) := by
  have hL (j : Fragment) := local_min ht hU (fun i => f (i,j))
  have hR (i : Fragment) := local_min ht hU (fun j => f (i,j))
  rw [separate hf]
  have h₁ := Finset.sum_nonneg (s := univ) (fun j _ => (hL j).1)
  have h₂ := Finset.sum_nonneg (s := univ) (fun i _ => (hR i).1)
  refine ⟨by linarith,?_⟩
  rintro hz ⟨i,j⟩
  have h₃ := Finset.single_le_sum (fun j _ => (hL j).1) (mem_univ j)
  have h₄ := Finset.single_le_sum (fun i _ => (hR i).1) (mem_univ G)
  have hleft := (hL j).2 (by linarith [(hL j).1]) i
  have hright := (hR G).2 (by linarith [(hR G).1]) j
  rw [hleft,hright]
  dsimp [ground]
  ring

private theorem orbital_eigen {t U : ℝ} (ht : 0 < t) (hU : 0 < U) (p : Fragment) :
    localH t U (orbital t U) p = energy t U*orbital t U p := by
  by_cases hp : p = G ∨ p = D
  · have hab := (gaps ht hU).2.2.1
    rcases hp with rfl|rfl <;>
      norm_num [localH,diagonal,orbital,partner,cross,singly,flip,G,D,count,kinetic]
    · dsimp [alpha]; ring
    · dsimp [beta] at hab; nlinarith
  · have hq := mt (selected p).mpr hp
    simp [localH,orbital,not_or.mp hp,not_or.mp hq]

/-- Action on arbitrary complex determinant amplitudes of the real Hubbard Hamiltonian. -/
def fockAction (t U : ℝ) (x : Config → ℂ) (p : Config) : ℂ :=
  ⟨action t U (fun i => (x i).re) p, action t U (fun i => (x i).im) p⟩

def normSquared (x : Config → ℂ) := ∑ p, Complex.normSq (x p)

def expectation (t U : ℝ) (x : Config → ℂ) :=
  ∑ p, ((star (x p))*fockAction t U x p).re

def Supported (P : Config → Prop) (x : Config → ℂ) := ∀ p, ¬P p → x p = 0

/-- An unnormalized product of the two single-fragment ground orbitals. -/
def groundVector (t U : ℝ) (p : Config) : ℂ := ground t U p

private theorem product_eigen {t U : ℝ} (ht : 0 < t) (hU : 0 < U) (i j : Fragment) :
    action t U (ground t U) (i,j) = 2*energy t U*ground t U (i,j) := by
  have hi := orbital_eigen ht hU i
  have hj := orbital_eigen ht hU j
  rw [action_eq]
  dsimp [localH,ground] at hi hj ⊢
  linear_combination orbital t U j*hi + orbital t U i*hj

private theorem energy_split (t U : ℝ) (x : Config → ℂ) :
    expectation t U x - 2*energy t U*normSquared x =
      realDefect t U (fun p => (x p).re) + realDefect t U (fun p => (x p).im) := by
  simp only [expectation,normSquared,realDefect,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp [Complex.mul_re,Complex.normSq_apply,fockAction]
  ring

/-- The ground energy bounds every complex four-electron state. Equality forces
a scalar multiple of the product ground vector. -/
theorem ground_bound {t U : ℝ} (ht : 0 < t) (hU : 0 < U) {x : Config → ℂ}
    (hx : Supported HalfFilled x) :
    (U-sqrt (U^2+16*t^2))*normSquared x ≤ expectation t U x ∧
    ((U-sqrt (U^2+16*t^2))*normSquared x = expectation t U x →
      ∃ z : ℂ, x = z • groundVector t U) := by
  have hr := real_min ht hU (f := fun p => (x p).re) (fun p hp => by simp [hx p hp])
  have hi := real_min ht hU (f := fun p => (x p).im) (fun p hp => by simp [hx p hp])
  have H := energy_split t U x
  rw [show 2*energy t U = U-sqrt (U^2+16*t^2) by unfold energy; ring] at H
  refine ⟨by linarith [hr.1,hi.1],?_⟩
  intro he
  have hr' := hr.2 (by linarith [hr.1,hi.1])
  have hi' := hi.2 (by linarith [hr.1,hi.1])
  refine ⟨⟨(x (G,G)).re/(U/2)^2,(x (G,G)).im/(U/2)^2⟩,?_⟩
  funext p
  apply Complex.ext
  · simpa [groundVector,Complex.mul_re] using hr' p
  · simpa [groundVector,Complex.mul_im] using hi' p

/-- The extremizer belongs to the four-electron sector, solves the full
eigenvalue equation and has a nonzero quadruple component. -/
theorem ground_state {t U : ℝ} (ht : 0 < t) (hU : 0 < U) :
    Supported HalfFilled (groundVector t U) ∧ groundVector t U (D,D) ≠ 0 ∧
    fockAction t U (groundVector t U) =
      ((U-sqrt (U^2+16*t^2) : ℝ) : ℂ) • groundVector t U := by
  have ha := (gaps ht hU).1
  refine ⟨?_,by simp [groundVector,ground,orbital,show D ≠ G by decide,ha.ne'],?_⟩
  · rintro ⟨i,j⟩ hp
    by_cases h : i = G ∨ i = D
    · rcases h with rfl|rfl <;> by_cases k : j = G ∨ j = D
      all_goals first
        | (rcases k with rfl|rfl <;> exact (hp (by decide)).elim)
        | simp [groundVector,ground,orbital,not_or.mp k]
    · simp [groundVector,ground,orbital,not_or.mp h]
  · funext ⟨i,j⟩
    apply Complex.ext
    · have h := product_eigen ht hU i j
      rw [show 2*energy t U = U-sqrt (U^2+16*t^2) by unfold energy; ring] at h
      simpa [fockAction,groundVector,Complex.mul_re] using h
    · simp [fockAction,groundVector,Complex.mul_im,action_eq,localH]

private theorem strict_cid {t U : ℝ} (ht : 0 < t) (hU : 0 < U) {x : Config → ℂ}
    (hx : Supported CID x) (hn : x ≠ 0) :
    (U-sqrt (U^2+16*t^2))*normSquared x < expectation t U x := by
  have H := ground_bound ht hU (x := x) (fun p hp => hx p (fun h => hp h.1))
  by_contra! hle
  have heq := le_antisymm H.1 hle
  obtain ⟨z,rfl⟩ := H.2 heq
  have hz := hx (D,D) (by decide)
  change z * groundVector t U (D,D) = 0 at hz
  have := (mul_eq_zero.mp hz).resolve_right (ground_state ht hU).2.1
  exact hn (by simp [this])

section Minimum

-- Keep the finite sums folded while comparing Rayleigh quotients.
attribute [local irreducible] expectation normSquared

private theorem unit_cid {t U : ℝ} (ht : 0 < t) (hU : 0 < U) (x : Config → ℂ)
    (hx : Supported CID x) (h1 : normSquared x = 1) :
    U-sqrt (U^2+16*t^2) < expectation t U x := by
  have hn : x ≠ 0 := by
    rintro rfl
    simp [normSquared] at h1
  simpa only [h1,mul_one] using (@strict_cid t U ht hU x hx hn)

/-- Minimum over normalized states in the full reference-plus-doubles space. -/
theorem cid_minimum {t U : ℝ} (ht : 0 < t) (hU : 0 < U) :
    ∃ x : Config → ℂ, Supported CID x ∧ normSquared x = 1 ∧
      U-sqrt (U^2+16*t^2) < expectation t U x ∧
      ∀ y, Supported CID y → normSquared y = 1 → expectation t U x ≤ expectation t U y := by
  let S := {x : Config → ℂ | Supported CID x ∧ normSquared x = 1}
  have closedS : IsClosed S := by
    change IsClosed ({x : Config → ℂ | Supported CID x} ∩ {x | normSquared x = 1})
    apply IsClosed.inter
    · change IsClosed (({p : Config | ¬CID p}).pi (fun _ => ({0} : Set ℂ)))
      exact isClosed_set_pi (fun _ _ => isClosed_singleton)
    · apply isClosed_eq _ continuous_const
      unfold normSquared
      fun_prop
  have hc : IsCompact S := by
    apply (isCompact_univ_pi fun _ : Config => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      closedS
    intro x hx p _
    have h := Finset.single_le_sum (f := fun i => Complex.normSq (x i))
      (fun i _ => Complex.normSq_nonneg _) (mem_univ p)
    have hn : normSquared x = 1 := hx.2
    unfold normSquared at hn
    rw [← Complex.sq_norm,hn] at h
    simpa using (show ‖x p‖ ≤ 1 by nlinarith [norm_nonneg (x p)])
  have hne : S.Nonempty := by
    refine ⟨fun p => if p = (G,G) then 1 else 0,?_,?_⟩
    · intro p hp
      have he : p ≠ (G,G) := by rintro rfl; exact hp (by decide)
      simp [he]
    · simp [normSquared,apply_ite Complex.normSq]
  have cont : Continuous (expectation t U) := by
    unfold expectation fockAction
    simp only [action_eq,localH,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    fun_prop
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hne cont.continuousOn
  change Supported CID x ∧ normSquared x = 1 at hx
  exact ⟨x,hx.1,hx.2,unit_cid ht hU x hx.1 hx.2,fun y hy hn => hmin ⟨hy,hn⟩⟩

end Minimum

private theorem fockAction_smul (t U : ℝ) (z : ℂ) (x : Config → ℂ) :
    fockAction t U (z • x) = z • fockAction t U x := by
  funext p
  apply Complex.ext <;>
    simp [fockAction,action_eq,localH,Complex.mul_re,Complex.mul_im] <;> ring

/-- On the four-electron sector the complete bottom eigenspace is the line
through the product ground state. -/
theorem ground_eigenspace {t U : ℝ} (ht : 0 < t) (hU : 0 < U)
    {x : Config → ℂ} (hx : Supported HalfFilled x) :
    fockAction t U x = ((U-sqrt (U^2+16*t^2) : ℝ) : ℂ) • x ↔
      ∃ z : ℂ, x = z • groundVector t U := by
  constructor
  · intro h
    apply (ground_bound ht hU hx).2
    unfold expectation normSquared
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [h]
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  · rintro ⟨z,rfl⟩
    rw [fockAction_smul,(ground_state ht hU).2.2,smul_comm]

/-- At zero hopping the all-spin-up determinant is a CID state with exact
ground energy zero. -/
theorem zero_hopping {U : ℝ} (hU : 0 < U) :
    (∃ x : Config → ℂ, Supported CID x ∧ normSquared x = 1 ∧ expectation 0 U x = 0) ∧
    ∀ x : Config → ℂ, Supported HalfFilled x → 0 ≤ expectation 0 U x := by
  constructor
  · let up : Config := ((3,0),(3,0))
    let x (p : Config) : ℂ := if p = up then 1 else 0
    refine ⟨x,?_,?_,?_⟩
    · intro p hp
      have h : p ≠ up := by rintro rfl; exact hp (by decide)
      simp [x,h]
    · simp [x,normSquared,apply_ite Complex.normSq]
    · unfold expectation
      rw [Finset.sum_eq_single up]
      · norm_num [x,up,fockAction,action_eq,localH,diagonal,kinetic,count,cross,singly]
      · intro p _ h
        simp [x,h]
      · simp
  · intro x hx
    have hc : Continuous (fun t : ℝ => expectation t U x -
        (U-sqrt (U^2+16*t^2))*normSquared x) := by
      unfold expectation fockAction
      simp only [action_eq,localH,diagonal,Complex.mul_re,Complex.star_def,
        Complex.conj_re,Complex.conj_im]
      fun_prop
    have hp : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ expectation t U x -
        (U-sqrt (U^2+16*t^2))*normSquared x := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact sub_nonneg.mpr (ground_bound ht hU hx).1
    have hz := le_of_tendsto_of_tendsto tendsto_const_nhds
      (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto hp
    simpa [Real.sqrt_sq hU.le] using hz


/-! ### Separating the reference and the two local pair substitutions -/

/-- Remove the three configurations coupled to the bonding reference. -/
def remainder (x : Config → ℂ) (p : Config) :=
  if p = (G,G) ∨ p = (D,G) ∨ p = (G,D) then 0 else x p

private lemma cid_aux (p : Config) (hp : CID p)
    (h : ¬ (p = (G,G) ∨ p = (D,G) ∨ p = (G,D))) :
    kinetic p.1.1 + kinetic p.1.2 + (kinetic p.2.1 + kinetic p.2.2) = 0 ∧
    ¬ ((partner p.1,p.2) = (G,G) ∨ (partner p.1,p.2) = (D,G) ∨ (partner p.1,p.2) = (G,D)) ∧
    ¬ ((p.1,partner p.2) = (G,G) ∨ (p.1,partner p.2) = (D,G) ∨ (p.1,partner p.2) = (G,D)) := by
  have hh : ∀ q : Config, CID q → ¬ (q = (G,G) ∨ q = (D,G) ∨ q = (G,D)) →
      (virtuals q.1.1 + virtuals q.1.2 + (virtuals q.2.1 + virtuals q.2.2) = 2 ∧
      ¬ ((partner q.1,q.2) = (G,G) ∨ (partner q.1,q.2) = (D,G) ∨ (partner q.1,q.2) = (G,D)) ∧
      ¬ ((q.1,partner q.2) = (G,G) ∨ (q.1,partner q.2) = (D,G) ∨ (q.1,partner q.2) = (G,D))) := by
    intro ⟨⟨a,b⟩,j⟩
    fin_cases a <;> revert b j <;> decide
  obtain ⟨hv,hl,hr⟩ := hh p hp h
  refine ⟨?_,hl,hr⟩
  have he (i : SpinOcc) : kinetic i = 2*(virtuals i : ℝ) - count i := by
    fin_cases i <;> norm_num [kinetic,virtuals,count]
  have hc := hp.1
  unfold HalfFilled particles at hc
  have hu := congrArg (Nat.cast : ℕ → ℝ) hv
  have hn := congrArg (Nat.cast : ℕ → ℝ) hc
  push_cast at hu hn
  simp only [he]
  linarith

private lemma away {x : Config → ℂ} {p : Config} (hp : CID p)
    (h : ¬ (p = (G,G) ∨ p = (D,G) ∨ p = (G,D))) (t U : ℝ) :
    fockAction t U x p = fockAction 0 U (remainder x) p := by
  obtain ⟨hk,hl,hr⟩ := cid_aux p hp h
  simp only [fockAction,action_eq,localH,diagonal,remainder,ite_eq_right h,
    ite_eq_right hl,ite_eq_right hr]
  congr 1
  · linear_combination t * (x p).re * hk
  · linear_combination t * (x p).im * hk

/-- Interaction plus hopping quadratic form on the three selected determinants. -/
def three (t U a b c : ℝ) :=
  (U-4*t)*a^2 + U*(b^2+c^2) + U*a*(b+c)

def selectedNorm (x : Config → ℂ) :=
  Complex.normSq (x (G,G)) + Complex.normSq (x (D,G)) + Complex.normSq (x (G,D))

lemma split_norm (x : Config → ℂ) :
    normSquared x = normSquared (remainder x) + selectedNorm x := by
  have he (p : Config) : Complex.normSq (x p) = Complex.normSq (remainder x p) +
      (if p = (G,G) then Complex.normSq (x (G,G)) else 0) +
      (if p = (D,G) then Complex.normSq (x (D,G)) else 0) +
      (if p = (G,D) then Complex.normSq (x (G,D)) else 0) := by
    by_cases h : p = (G,G) ∨ p = (D,G) ∨ p = (G,D)
    · rcases h with rfl|rfl|rfl <;> simp [remainder,G,D]
    simp [remainder,not_or.mp h,not_or.mp (not_or.mp h).2]
  unfold normSquared selectedNorm
  rw [Finset.sum_congr rfl (fun p _ => he p)]
  simp [Finset.sum_add_distrib,add_assoc]

private def term (t U : ℝ) (x : Config → ℂ) (p : Config) :=
  (star (x p)*fockAction t U x p).re

private lemma split_sum {x : Config → ℂ} (hx : Supported CID x) (t U : ℝ) :
    expectation t U x = expectation 0 U (remainder x) + term t U x (G,G) +
      term t U x (D,G) + term t U x (G,D) := by
  have he (p : Config) : term t U x p = term 0 U (remainder x) p +
      (if p = (G,G) then term t U x (G,G) else 0) +
      (if p = (D,G) then term t U x (D,G) else 0) +
      (if p = (G,D) then term t U x (G,D) else 0) := by
    by_cases h : p = (G,G) ∨ p = (D,G) ∨ p = (G,D)
    · rcases h with rfl|rfl|rfl <;> simp [term,remainder,G,D]
    obtain ⟨hg,hd⟩ := not_or.mp h
    obtain ⟨hl,hr⟩ := not_or.mp hd
    simp only [ite_eq_right hg,ite_eq_right hl,ite_eq_right hr,add_zero,term,
      show remainder x p = x p by simp [remainder,h]]
    by_cases hp : CID p
    · rw [away hp h]
    simp [hx p hp]
  change (∑ p, term t U x p) = (∑ p, term 0 U (remainder x) p) + _ + _ + _
  rw [Finset.sum_congr rfl (fun p _ => he p)]
  simp [Finset.sum_add_distrib]

/-- Every other double has zero total kinetic energy. Its interaction
contribution belongs entirely to the positive zero-hopping remainder. -/
theorem split_cid {x : Config → ℂ} (hx : Supported CID x) (t U : ℝ) :
    expectation t U x = expectation 0 U (remainder x) +
      three t U (x (G,G)).re (x (D,G)).re (x (G,D)).re +
      three t U (x (G,G)).im (x (D,G)).im (x (G,D)).im := by
  rw [split_sum hx]
  have hz : x (D,D) = 0 := hx _ (by decide)
  norm_num [term,fockAction,Complex.mul_re,action_eq,localH,diagonal,kinetic,count,cross,
    singly,partner,flip,three,G,D] at hz ⊢
  rw [hz]
  simp
  ring

/-- Opposite parallel-spin pairs give a normalized neutral double at zero energy. -/
theorem parallel_trial (t U : ℝ) :
    let k : Config := ((3,0),(0,3))
    let v := fun p => if p = k then (1 : ℂ) else 0
    Supported CID v ∧ normSquared v = 1 ∧ expectation t U v = 0 := by
  intro k v
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have h : p ≠ k := by rintro rfl; exact hp (by decide)
    simp [v,h]
  · simp [v,normSquared,apply_ite Complex.normSq]
  · unfold expectation
    rw [Finset.sum_eq_single k]
    · norm_num [v,k,fockAction,action_eq,localH,diagonal,kinetic,count,cross,singly]
    · intro p _ h
      simp [v,h]
    · simp


/-! ### Charge compression -/

/-- Site number on one dimer, summed over its two spin species. -/
def localCharge (right : Bool) (p q : Fragment) : ℝ :=
  let n := siteNumber (if right then rightAnn else leftAnn)
  (if p.2 = q.2 then n p.1 q.1 else 0) +
  (if p.1 = q.1 then n p.2 q.2 else 0)

/-- Specify the fragment, then the site within it. -/
def siteCharge (second right : Bool) (p q : Config) : ℝ :=
  if second then (if p.1 = q.1 then localCharge right p.2 q.2 else 0)
  else (if p.2 = q.2 then localCharge right p.1 q.1 else 0)

private lemma diagonal_charge (right : Bool) (p : Fragment) :
    localCharge right p p = ((count p.1 : ℝ) + count p.2)/2 := by
  have he (i : SpinOcc) : (if flip i = i then singly i else 0) = 0 := by
    fin_cases i <;> norm_num [singly,flip]
  cases right <;>
    simp [localCharge,(local_rules _ _).2.1,(local_rules _ _).2.2,he] <;> ring

/-- Site charge is blind to all coherences between the four pair configurations. -/
theorem paired_charge (second right : Bool) (i j : Fin 4) :
    siteCharge second right (paired i) (paired j) = if i = j then 1 else 0 := by
  have hg : localCharge right G G = 1 := by rw [diagonal_charge]; norm_num [G,count]
  have hd : localCharge right D D = 1 := by rw [diagonal_charge]; norm_num [D,count]
  have hgd : localCharge right G D = 0 := by simp [localCharge]
  have hdg : localCharge right D G = 0 := by simp [localCharge]
  have hn : G ≠ D := by decide
  fin_cases i <;> fin_cases j <;> cases second <;>
    norm_num [siteCharge,paired,hg,hd,hgd,hdg,hn,Ne.symm hn]

theorem parallel_charge (second right : Bool) :
    let k : Config := ((3,0),(0,3))
    siteCharge second right k k = 1 := by
  cases second <;> norm_num [siteCharge,diagonal_charge,count]

end QM.ManyBody.TwoDimerCID
