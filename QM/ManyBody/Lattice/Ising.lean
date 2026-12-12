/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Algebra.Order.BigOperators.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Square lattice Ising domain walls

Spins are bits on unit faces of the dual grid. The exterior bit is zero (plus).
A wall is a finite set of dual edges with even incidence at each vertex.

## Main results

* `spin_walls` and `walls_inside` identify plus-boundary spin configurations with
  even edge sets in the dual grid of the box.
* `peierls` bounds the weight of a reversed spin by a contour sum.
* `ordered` and `spontaneous` give a uniform positive lower bound at low temperature,
  including the thermodynamic liminf.
-/

namespace QM.ManyBody.Ising
open Finset
noncomputable section

abbrev Point := ℤ × ℤ
abbrev Edge := Bool × Point
abbrev Bit := ZMod 2

def tip : Edge → Point
  | (true, x, y) => (x, y+1)
  | (false, x, y) => (x+1, y)

def across : Edge → Point
  | (true, x, y) => (x-1, y)
  | (false, x, y) => (x, y-1)

def δ (f : Point → Bit) (e : Edge) := f e.2 + f (tip e)

/-- Vanishing boundary tested against arbitrary vertex functions over the two-element field. -/
def Closed (s : Finset Edge) := ∀ f : Point → Bit, ∑ e ∈ s, δ f e = 0

def bit {α : Type} [DecidableEq α] (s : Finset α) (a : α) : Bit :=
  if a ∈ s then 1 else 0

def crossAt (p : Point) (e : Edge) : Bit :=
  if e.1 = true ∧ e.2.2 = p.2 ∧ e.2.1 ≤ p.1 then 1 else 0

/-- Parity of crossings on the horizontal ray to the left of the face center. -/
def spin (s : Finset Edge) (p : Point) := ∑ e ∈ s, crossAt p e

lemma twice (a : Bit) : a + a = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

lemma closed_sdiff {s t : Finset Edge} (hs : Closed s) (ht : Closed t) (h : t ⊆ s) :
    Closed (s \ t) := by
  intro f
  simpa [ht f, hs f] using sum_sdiff (f := δ f) h

def cut (p v : Point) : Bit := if v.2 = p.2 ∧ v.1 ≤ p.1 then 1 else 0

private lemma crossing (e d : Edge) :
    crossAt e.2 d + crossAt (across e) d =
      (if d = e then 1 else 0) + (if e.1 then 0 else δ (cut e.2) d) := by
  rcases e with ⟨b,x,y⟩
  rcases d with ⟨c,i,j⟩
  cases b <;> cases c <;> simp [crossAt, across, δ, cut, tip]
  all_goals split_ifs <;> first | omega | decide | simp_all [twice]
  all_goals symm; apply ite_eq_right; omega

theorem gradient {s : Finset Edge} (hs : Closed s) (e : Edge) :
    spin s e.2 + spin s (across e) = bit s e := by
  unfold spin
  rw [← sum_add_distrib]
  simp_rw [crossing, sum_add_distrib]
  cases e.1 <;> simp [hs (cut e.2), bit]

lemma spin_zero {s : Finset Edge} {p : Point}
    (h : ∀ e ∈ s, e.1 = true → e.2.2 = p.2 → p.1 < e.2.1) :
    spin s p = 0 := by
  apply sum_eq_zero
  intro e he
  exact ite_eq_right fun a => (h e he a.1 a.2.1).not_ge a.2.2

lemma spin_zero_right {s : Finset Edge} (hs : Closed s) {p : Point}
    (h : ∀ e ∈ s, e.1 = true → e.2.2 = p.2 → e.2.1 ≤ p.1) :
    spin s p = 0 := by
  rw [← hs (fun v => if v.2 ≤ p.2 then 1 else 0)]
  apply sum_congr rfl
  rintro ⟨b,x,y⟩ he
  cases b
  · simp [crossAt, δ, tip]
    exact (twice _).symm
  · have := h _ he rfl
    simp only at this
    simp [crossAt, δ, tip]
    split_ifs <;> first | omega | simp_all [twice]

    symm; apply ite_eq_right; omega

def incident (v : Point) : Finset Edge :=
  {(true,v), (false,v), (true,v.1,v.2-1), (false,v.1-1,v.2)}

lemma mem_incident (v : Point) (e : Edge) : e ∈ incident v ↔ e.2 = v ∨ tip e = v := by
  rcases v with ⟨x,y⟩
  rcases e with ⟨b,i,j⟩
  cases b <;> simp [incident, tip] <;> omega
def next (v : Point) (e : Edge) := if e.2 = v then tip e else e.2

private lemma endpoints {u : Point} {e : Edge} (h : e ∈ incident u) :
    (e.2 = u ∧ tip e = next u e) ∨ (tip e = u ∧ e.2 = next u e) := by
  unfold next
  split
  · exact .inl ⟨by assumption,rfl⟩
  · exact .inr ⟨((mem_incident _ _).mp h).resolve_left (by assumption),rfl⟩

private lemma unique_step {u : Point} {e d : Edge} (he : e ∈ incident u)
    (hd : d ∈ incident u) (hn : next u e = next u d) : e = d := by
  have hh : (e.2 = d.2 ∧ tip e = tip d) ∨ (tip e = d.2 ∧ e.2 = tip d) := by
    have := endpoints he
    have := endpoints hd
    grind
  rcases e with ⟨b,x,y⟩
  rcases d with ⟨c,i,j⟩
  cases b <;> cases c <;> simp [tip] at hh ⊢ <;> omega

/-- Walks arriving at w without immediately reversing the preceding edge.
The final step, when possible, is forced by the destination. -/
def walks : ℕ → Point → Point → Edge → Finset (Finset Edge)
  | 0, v, w, _ => if v = w then {∅} else ∅
  | n+1, v, w, d => ((incident v).erase d).biUnion fun e =>
      (walks n (next v e) w e).image (insert e)

private lemma next_incident {v : Point} {e : Edge} (h : e ∈ incident v) :
    e ∈ incident (next v e) := by
  rw [mem_incident]
  rcases endpoints h with h|h
  · exact .inr h.2
  · exact .inl h.2

lemma walk_count (n : ℕ) (v w : Point) (d : Edge) (hd : d ∈ incident v) :
    (walks (n+1) v w d).card ≤ 3^n := by
  induction n generalizing v d with
  | zero =>
    rw [pow_zero,card_le_one]
    intro a ha b hb
    rw [walks] at ha hb
    obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
    obtain ⟨f,hf,k⟩ := mem_biUnion.mp hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp k
    simp only [walks] at hs ht
    split at hs <;> simp at hs
    split at ht <;> simp at ht
    have := unique_step (mem_erase.mp he).2 (mem_erase.mp hf).2 (by grind)
    rw [hs,ht,this]
  | succ n ih =>
    rw [walks,pow_succ']
    apply card_biUnion_le.trans
    have hc : (incident v).card ≤ 4 := by
      unfold incident
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      simp
    calc
      _ ≤ ∑ _ ∈ (incident v).erase d, 3^n := sum_le_sum fun e he =>
        card_image_le.trans (ih _ _ (next_incident (mem_erase.mp he).2))
      _ = ((incident v).erase d).card * 3^n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_erase_of_mem hd]; omega)

private lemma span {n : ℕ} {u w : Point} {d : Edge} {s : Finset Edge}
    (hs : s ∈ walks n u w d) :
    u.1 ≤ w.1 + n ∧ ∀ e ∈ s, e.1 = true → 2 * e.2.1 + 1 ≤ u.1 + w.1 + n := by
  induction n generalizing u d s with
  | zero =>
    rw [walks] at hs
    split at hs <;> simp_all
  | succ n ih =>
    rw [walks] at hs
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hs
    obtain ⟨s,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hr⟩ := ih (u := next u e) (d := e) (s := s) hm
    have hx : u.1 ≤ (next u e).1 + 1 ∧ (next u e).1 ≤ u.1 + 1 ∧
        (e.1 = true → e.2.1 = u.1 ∧ (next u e).1 = u.1) := by
      have hh := endpoints (mem_erase.mp he).2
      generalize next u e = z at hh ⊢
      rcases e with ⟨b,x,y⟩
      cases b <;> rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [tip] <;> omega
    refine ⟨by omega,?_⟩
    intro b hb hv
    rcases mem_insert.mp hb with rfl|hm
    · obtain ⟨_,_⟩ := hx.2.2 hv; omega
    · have := hr b hm hv; omega

def Joins (s : Finset Edge) (u v : Point) :=
  ∀ f : Point → Bit, ∑ e ∈ s, δ f e = f u + f v

private lemma step {e : Edge} {v : Point} (h : e ∈ incident v) (f : Point → Bit) :
    δ f e = f v + f (next v e) := by
  unfold δ next
  split
  · rename_i he; rw [he]
  · rename_i he; rw [((mem_incident _ _).mp h).resolve_left he, add_comm]

/-- Follow unused edges until the other odd vertex is reached. -/
lemma trail (s : Finset Edge) (u v : Point) (h : Joins s u v) (d : Edge) (hd : d ∉ s) :
    ∃ t ⊆ s, t ∈ walks t.card u v d ∧ Joins t u v := by
  induction s using Finset.strongInductionOn generalizing u d with
  | _ s ih =>
    by_cases huv : u = v
    · subst v
      exact ⟨∅, empty_subset _, by simp [walks], fun f => by simp [twice]⟩
    obtain ⟨e,he,hu⟩ : ∃ e ∈ s, e ∈ incident u := by
      by_contra! hn
      let g : Point → Bit := fun x => if x = u then 1 else 0
      have hz : ∑ e ∈ s, δ g e = 0 := by
        apply sum_eq_zero
        intro e he
        have hh := not_or.mp (mt (mem_incident _ _).mpr (hn e he))
        simp [δ,g,hh.1,hh.2]
      rw [h g] at hz
      simp [g, Ne.symm huv] at hz
    have hr : Joins (s.erase e) (next u e) v := by
      intro f
      apply add_left_cancel (a := δ f e)
      rw [add_sum_erase _ _ he, h f, step hu, add_assoc, ← add_assoc (f (next u e)), twice,
        zero_add]
    obtain ⟨t,ht,htw,htj⟩ := ih _ (erase_ssubset he) _ hr e (notMem_erase _ _)
    have hn : e ∉ t := fun ha => notMem_erase _ _ (ht ha)
    refine ⟨insert e t, insert_subset he (ht.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, walks]
      exact mem_biUnion.mpr ⟨e, mem_erase.mpr ⟨fun h => hd (h ▸ he),hu⟩, mem_image.mpr ⟨t,htw,rfl⟩⟩
    · intro f
      rw [sum_insert hn, htj f, step hu, add_assoc, ← add_assoc (f (next u e)), twice,
        zero_add]


private lemma even_closed {s : Finset Edge} (hs : Closed s) : 2 ∣ s.card := by
  let f := fun v : Point => ((v.1 + v.2 : ℤ) : Bit)
  have he (e : Edge) : δ f e = 1 := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp only [δ, f, tip, Int.cast_add,Int.cast_one] <;>
      linear_combination twice (x : Bit) + twice (y : Bit)
  have hh := hs f
  simp only [he,sum_const,nsmul_eq_mul,mul_one] at hh
  exact (ZMod.natCast_eq_zero_iff _ _).mp hh

/-- At length 2k+4 start at a vertical edge crossing the leftward ray.
Reaching the opposite ray and returning takes at least two steps per column. -/
def candidates (p : Point) (k : ℕ) :=
  (Icc (p.1 - (k : ℤ)) p.1).biUnion fun x =>
    let e : Edge := (true,x,p.2)
    (walks (2*k+3) (tip e) e.2 e).image (insert e)

lemma candidate_count (p : Point) (k : ℕ) :
    (candidates p k).card ≤ (k+1) * 3^(2*k+2) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ Icc (p.1 - (k : ℤ)) p.1, 3^(2*k+2) := by
      apply sum_le_sum
      intro x _
      let e : Edge := (true,x,p.2)
      exact card_image_le.trans (walk_count (2*k+2) (tip e) e.2 e
        ((mem_incident _ _).mpr (.inr rfl)))
    _ = _ := by
      rw [sum_const, smul_eq_mul,Int.card_Icc]
      congr 1; omega

/-- Peel off a closed trail. If its parity at p vanishes, recurse on the remainder.
No choice of a planar resolution of four-valent vertices is required. -/
lemma contour {s : Finset Edge} (hs : Closed s) {p : Point} (hp : spin s p ≠ 0) :
    ∃ t ⊆ s, Closed t ∧ spin t p ≠ 0 ∧ ∃ k, t.card = 2*k+4 ∧ t ∈ candidates p k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hl := mt (spin_zero (s := s) (p := p)) hp
    push Not at hl
    obtain ⟨e,he,hv,hy,hx⟩ := hl
    have hj : Joins (s.erase e) (tip e) e.2 := by
      intro f
      apply add_left_cancel (a := δ f e)
      rw [add_sum_erase _ _ he, hs f, add_comm (f (tip e)), δ, twice]
    obtain ⟨t,ht,hw,hj'⟩ := trail _ _ _ hj e (notMem_erase _ _)
    have hn : e ∉ t := fun ha => notMem_erase _ _ (ht ha)
    let c := insert e t
    have hc : c ⊆ s := insert_subset he (ht.trans (erase_subset _ _))
    have hcl : Closed c := by
      intro f
      unfold c
      rw [sum_insert hn, hj' f, add_comm (f (tip e))]
      exact twice _
    by_cases hz : spin c p = 0
    · have hlt : s \ c ⊂ s := ⟨sdiff_subset, fun h =>
        (mem_sdiff.mp (h he)).2 (mem_insert_self _ _)⟩
      have hbad : spin (s \ c) p ≠ 0 := by
        intro h
        apply hp
        unfold spin at *
        rw [← sum_sdiff hc, h, hz, zero_add]
      obtain ⟨a,ha,hh⟩ := ih _ hlt (closed_sdiff hs hcl hc) hbad
      exact ⟨a, ha.trans hlt.1, hh⟩
    have hr := mt (spin_zero_right hcl (p := p)) hz
    push Not at hr
    obtain ⟨b,hb,hb',_,hbx⟩ := hr
    have hbt : b ∈ t := (mem_insert.mp hb).resolve_left (by rintro rfl; omega)
    have hspan := (span hw).2 b hbt hb'
    have hx' : (tip e).1 = e.2.1 := by
      rcases e with ⟨d,x,y⟩
      change d = true at hv
      subst d; rfl
    have hcard : c.card = t.card + 1 := card_insert_of_notMem hn
    obtain ⟨m,hm⟩ := even_closed hcl
    refine ⟨c,hc,hcl,hz,m-2,by omega,?_⟩
    apply mem_biUnion.mpr
    refine ⟨e.2.1,mem_Icc.mpr ⟨by omega,hx⟩,?_⟩
    have heq : (true,e.2) = e := by rw [← hv]
    simp only [heq,show (e.2.1,p.2) = e.2 by rw [← hy],show 2*(m-2)+3 = t.card by omega]
    exact mem_image.mpr ⟨t,hw,rfl⟩

def square (p : Point) (n : ℕ) :=
  Icc (p.1 - (n : ℤ)) (p.1 + n) ×ˢ Icc (p.2 - (n : ℤ)) (p.2 + n)
/-- The four broken bonds contributed modulo two by one reversed spin. -/
def shell (p : Point) : Finset Edge :=
  {(true,p), (false,p), (true,p.1+1,p.2), (false,p.1,p.2+1)}

lemma mem_shell (p : Point) (e : Edge) : e ∈ shell p ↔ e.2 = p ∨ across e = p := by
  rcases p with ⟨x,y⟩
  rcases e with ⟨b,i,j⟩
  cases b <;> simp [shell, across] <;> omega

lemma shell_closed (p : Point) : Closed (shell p) := by
  intro f
  rcases p with ⟨x,y⟩
  simp [shell, δ, tip]
  generalize f (x,y) = a
  generalize f (x,y+1) = b
  generalize f (x+1,y) = c
  generalize f (x+1,y+1) = d
  convert congrArg₂ (· + ·) (congrArg₂ (· + ·) (twice a) (twice b))
    (congrArg₂ (· + ·) (twice c) (twice d)) using 1
  · ac_rfl
  · simp

def frame (Λ : Finset Point) := Λ.biUnion shell

/-- All nearest-neighbor bonds with opposite spins, including boundary bonds. -/
def walls (A : Finset Point) :=
  (frame A).filter fun e => bit A e.2 + bit A (across e) ≠ 0

lemma walls_subset {A Λ : Finset Point} (h : A ⊆ Λ) : walls A ⊆ frame Λ := by
  intro e he
  obtain ⟨p,hp,he'⟩ := mem_biUnion.mp (mem_filter.mp he).1
  exact mem_biUnion.mpr ⟨p,h hp,he'⟩

lemma walls_bit (A : Finset Point) (e : Edge) :
    bit (walls A) e = bit A e.2 + bit A (across e) := by
  have hh : e ∈ frame A ↔ e.2 ∈ A ∨ across e ∈ A := by
    simp only [frame, mem_biUnion, mem_shell]
    grind
  have hm : e ∈ walls A ↔ _ := mem_filter
  rw [bit, if_congr hm rfl rfl]
  unfold bit
  by_cases h : e.2 ∈ A <;> by_cases k : across e ∈ A <;> simp [hh,h,k,twice]

lemma walls_closed (A : Finset Point) : Closed (walls A) := by
  intro f
  have hw (e : Edge) : bit (walls A) e = ∑ p ∈ A, bit (shell p) e := by
    rw [walls_bit]
    have hn : e.2 ≠ across e := by
      rcases e with ⟨b,x,y⟩
      cases b <;> simp [across] <;> omega
    have hi (p : Point) : bit (shell p) e =
        (if e.2 = p then (1 : Bit) else 0) + (if across e = p then 1 else 0) := by
      simp only [bit,mem_shell]
      split_ifs <;> first | decide | grind
    simp_rw [hi, sum_add_distrib, sum_ite_eq]
    rfl
  calc
    _ = ∑ e ∈ frame A, bit (walls A) e * δ f e := by
      simp only [bit, ite_mul, one_mul, zero_mul, ← sum_filter]
      rw [show (frame A).filter (· ∈ walls A) = walls A by
        ext e; simp only [mem_filter, and_iff_right_of_imp (show e ∈ walls A → e ∈ frame A from
          fun h => walls_subset (Subset.refl _) h)]]
    _ = ∑ p ∈ A, ∑ e ∈ frame A, bit (shell p) e * δ f e := by
      simp_rw [hw, sum_mul]
      rw [sum_comm]
    _ = 0 := by
      apply sum_eq_zero
      intro p hp
      have hh : (frame A).filter (· ∈ shell p) = shell p := by
        ext e
        exact mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.mpr ⟨p,hp,h⟩)
      simp only [bit, ite_mul, one_mul, zero_mul, ← sum_filter, hh]
      exact shell_closed p f

abbrev box (N : ℕ) := square (0,0) N

lemma exterior {N : ℕ} {s : Finset Edge} (hs : Closed s) (h : s ⊆ frame (box N))
    {p : Point} (hp : p ∉ box N) : spin s p = 0 := by
  have hb (e : Edge) (he : e ∈ s) (hv : e.1 = true) (hy : e.2.2 = p.2) :
      -(N : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ (N : ℤ)+1 ∧ -(N : ℤ) ≤ p.2 ∧ p.2 ≤ N := by
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp (h he)
    rcases e with ⟨b,x,y⟩
    change b = true at hv
    subst b
    rw [mem_shell] at hq'
    rcases hq' with rfl | rfl <;> simp [box, square, across] at hq hy ⊢ <;> omega
  simp [box,square] at hp
  by_cases hx : p.1 ≤ N
  · apply spin_zero
    intro e he hv hy
    have := hb e he hv hy
    omega
  · apply spin_zero_right hs
    intro e he hv hy
    have := hb e he hv hy
    omega

lemma spin_walls {N : ℕ} {A : Finset Point} (ha : A ⊆ box N) (p : Point) :
    spin (walls A) p = bit A p := by
  rcases p with ⟨x,y⟩
  have base (i : ℤ) (hi : i < -(N : ℤ)) : spin (walls A) (i,y) = bit A (i,y) := by
    have hn : (i,y) ∉ box N := by simp [box,square]; omega
    rw [exterior (walls_closed A) (walls_subset ha) hn]
    simp [bit,mt (@ha (i,y)) hn]
  by_cases hx : x < -(N : ℤ)
  · exact base x hx
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = -(N : ℤ)-1+k := ⟨(x+N+1).toNat, by omega⟩
  clear hx
  induction k with
  | zero => exact base _ (by omega)
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    let x := -(N : ℤ)-1+k
    have g := gradient (walls_closed A) (true,x+1,y)
    rw [walls_bit] at g
    simp only [across, add_sub_cancel_right] at g
    rw [show spin (walls A) (x,y) = bit A (x,y) from ih] at g
    exact add_right_cancel g

def inside (N : ℕ) (s : Finset Edge) := (box N).filter fun p => spin s p ≠ 0

lemma inside_walls {N : ℕ} {A : Finset Point} (ha : A ⊆ box N) :
    inside N (walls A) = A := by
  ext p
  rw [inside, mem_filter, spin_walls ha]
  by_cases h : p ∈ A
  · simp [bit,h,ha h]
  · simp [bit,h]

lemma walls_inside {N : ℕ} {s : Finset Edge} (hs : Closed s) (h : s ⊆ frame (box N)) :
    walls (inside N s) = s := by
  have hb (p : Point) : bit (inside N s) p = spin s p := by
    by_cases hp : p ∈ box N
    · simp [bit,inside,hp]
      exact (show ∀ b : Bit, (if b = 0 then 0 else 1) = b by decide) _
    · simp [bit,inside,hp,exterior hs h hp]
  ext e
  have he := walls_bit (inside N s) e
  rw [hb,hb,gradient hs] at he
  by_cases h1 : e ∈ walls (inside N s) <;> by_cases h2 : e ∈ s <;>
    simp_all only [bit, ↓reduceIte, one_ne_zero, zero_ne_one, iff_self]

/-- Plus boundary conditions. A configuration lists exactly its minus sites. -/
def configs (N : ℕ) := (box N).powerset

/-- Relative to the all-plus configuration, every broken bond costs 2J.
The parameter q is exp(-2βJ). -/
def weight (q : ℝ) (A : Finset Point) := q ^ (walls A).card

def partition (N : ℕ) (q : ℝ) := ∑ A ∈ configs N, weight q A

def event (N : ℕ) (t : Finset Edge) :=
  (configs N).filter fun A => t ⊆ walls A

/-- Deleting a fixed closed subset of broken bonds injects the event into all configurations. -/
theorem deletion (N : ℕ) {q : ℝ} (hq : 0 ≤ q) {t : Finset Edge} (ht : Closed t) :
    ∑ A ∈ event N t, weight q A ≤ q ^ t.card * partition N q := by
  let eraseLoop := fun A => inside N (walls A \ t)
  have he (A) (ha : A ∈ event N t) : walls (eraseLoop A) = walls A \ t := by
    obtain ⟨hm,hsub⟩ := mem_filter.mp ha
    exact walls_inside (closed_sdiff (walls_closed A) ht hsub)
      (sdiff_subset.trans (walls_subset (mem_powerset.mp hm)))
  have hi : Set.InjOn eraseLoop ↑(event N t) := by
    intro A ha B hb hab
    obtain ⟨ha',hta⟩ := mem_filter.mp ha
    obtain ⟨hb',htb⟩ := mem_filter.mp hb
    have hh := congrArg walls hab
    rw [he A ha, he B hb] at hh
    have eq : walls A = walls B := by
      rw [← sdiff_union_of_subset hta, hh, sdiff_union_of_subset htb]
    rw [← inside_walls (mem_powerset.mp ha'),eq,inside_walls (mem_powerset.mp hb')]
  have hsub : (event N t).image eraseLoop ⊆ configs N := by
    intro B hb
    obtain ⟨A,_,rfl⟩ := mem_image.mp hb
    exact mem_powerset.mpr (filter_subset _ _)
  calc
    _ = q ^ t.card * ∑ B ∈ (event N t).image eraseLoop, weight q B := by
      rw [sum_image hi, mul_sum]
      apply sum_congr rfl
      intro A ha
      unfold weight
      rw [he A ha, ← pow_add, add_comm, card_sdiff_add_card_eq_card (mem_filter.mp ha).2]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq _) (pow_nonneg hq _)

lemma partition_pos (N : ℕ) {q : ℝ} (hq : 0 < q) : 0 < partition N q :=
  sum_pos (fun _ _ => pow_pos hq _) ⟨∅, mem_powerset.mpr (empty_subset _)⟩

open scoped Classical
def loops (p : Point) (n : ℕ) :=
  (candidates p n).filter fun t => Closed t ∧ t.card = 2*n+4

def bad (N : ℕ) (p : Point) := (configs N).filter (p ∈ ·)

/-- Every reversed spin is surrounded by a loop of broken bonds.
Keep the crossing parity for estimates that distinguish surrounding loops. -/
lemma surrounding_loop (N : ℕ) (p : Point) {A : Finset Point} (ha : A ∈ bad N p) :
    ∃ i ∈ range (frame (box N)).card, ∃ t ∈ loops p i, spin t p ≠ 0 ∧ A ∈ event N t := by
  obtain ⟨hc,hp⟩ := mem_filter.mp ha
  have hb : A ⊆ box N := mem_powerset.mp hc
  have hm : spin (walls A) p ≠ 0 := by simp [spin_walls hb,bit,hp]
  obtain ⟨t,ht,htc,hs,k,hk,hw⟩ := contour (walls_closed A) hm
  have hle := card_le_card (ht.trans (walls_subset hb))
  exact ⟨k,mem_range.mpr (by omega),t,mem_filter.mpr ⟨hw,htc,hk⟩,hs,mem_filter.mpr ⟨hc,ht⟩⟩

private lemma union_bound (N : ℕ) (p : Point) (w : Finset Point → ℝ) (hw₀ : ∀ A, 0 ≤ w A) :
    ∑ A ∈ bad N p, w A ≤
      ∑ i ∈ range (frame (box N)).card, ∑ t ∈ loops p i, ∑ A ∈ event N t, w A := by
  let R := range (frame (box N)).card
  let E (i : ℕ) := (loops p i).biUnion (event N)
  have he : bad N p ⊆ R.biUnion E := by
    intro A ha
    obtain ⟨i,hi,t,ht,_,hA⟩ := surrounding_loop N p ha
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨t,ht,hA⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg he (fun A _ _ => hw₀ A)).trans
    ((sum_biUnion_le_of_nonneg hw₀ R E).trans ?_)
  exact sum_le_sum fun i _ => sum_biUnion_le_of_nonneg hw₀ (loops p i) (event N)

/-- Upper bound on the total weight at perimeter 2k+4, relative to the partition function. -/
def layer (q : ℝ) (k : ℕ) := ((k : ℝ)+1) * 3^(2*k+2) * q^(2*k+4)

/-- A Peierls estimate for arbitrary nonnegative configuration weights.
Only the weight bound on each individual closed contour is model specific. -/
theorem peierls_of_contours (N : ℕ) (p : Point) {q : ℝ} (hq : 0 < q)
    (w : Finset Point → ℝ) (hw : ∀ A, 0 ≤ w A) {Z : ℝ} (hz : 0 ≤ Z)
    (hc₀ : ∀ t, Closed t → ∑ A ∈ event N t, w A ≤ q ^ t.card * Z) :
    ∑ A ∈ bad N p, w A ≤
      (∑ i ∈ range (frame (box N)).card, layer q i) * Z := by
  apply (union_bound N p w hw).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _ ∈ loops p i, q^(2*i+4) * Z := by
      apply sum_le_sum
      intro t ht
      obtain ⟨_,hc,he⟩ := mem_filter.mp ht
      simpa only [he] using hc₀ t hc
    _ = ((loops p i).card : ℝ) * (q^(2*i+4) * Z) := by simp
    _ ≤ (((i : ℝ)+1) * 3^(2*i+2)) * (q^(2*i+4) * Z) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hq.le _) hz)
      exact_mod_cast (card_filter_le _ _).trans (candidate_count p i)
    _ = _ := by simp only [layer, mul_assoc]

theorem peierls (N : ℕ) (p : Point) {q : ℝ} (hq : 0 < q) :
    ∑ A ∈ bad N p, weight q A ≤
      (∑ i ∈ range (frame (box N)).card, layer q i) * partition N q := by
  exact peierls_of_contours N p hq (weight q) (fun _ => pow_nonneg hq.le _)
    (partition_pos N hq).le (fun _ => deletion N hq.le)

/-- Expectation of the spin at p with fixed plus exterior and zero applied field. -/
def magnetization (N : ℕ) (p : Point) (β J : ℝ) : ℝ :=
  let q := Real.exp (-2*β*J)
  1 - 2 * ((∑ A ∈ bad N p, weight q A) / partition N q)

/-- The series is bounded by a telescoping majorant when 15 q² ≤ 1. -/
lemma geometric (m : ℕ) {q : ℝ} (hu : 15*q^2 ≤ 1) :
    ∑ i ∈ range m, layer q i ≤ 1/4 := by
  let R := fun k : ℕ => ((k : ℝ)/10 + 1/4) * (3/5)^k
  have h (k : ℕ) : layer q k ≤ R k - R (k+1) := by
    calc
      _ = ((k : ℝ)+1) * (9*(q^2)^2) * (9*q^2)^k := by
        unfold layer
        rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow]
        ring
      _ ≤ ((k : ℝ)+1) * (9*((1/15 : ℝ))^2) * (3/5)^k := by
        gcongr <;> linarith
      _ = _ := by unfold R; rw [pow_succ]; push_cast; ring
  apply (sum_le_sum (s := range m) fun k _ => h k).trans
  rw [sum_range_sub']
  have hm : 0 ≤ R m := by unfold R; positivity
  exact (sub_le_self _ hm).trans_eq (by simp [R])

lemma activity {x : ℝ} (hx : Real.log 15 ≤ -2*x) : 15 * Real.exp x ^ 2 ≤ 1 := by
  have hh := Real.exp_le_exp.mpr (show x+x ≤ -Real.log 15 by linarith)
  rw [Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 15)] at hh
  linarith

theorem ordered (N : ℕ) (p : Point) {β J : ℝ} (hc : Real.log 15 ≤ 4*β*J) :
    1/2 ≤ magnetization N p β J := by
  let q := Real.exp (-2*β*J)
  have hq : 0 < q := Real.exp_pos _
  have hu : 15*q^2 ≤ 1 := activity (by linarith)
  have hz := partition_pos N hq
  have hp : (∑ A ∈ bad N p, weight q A) / partition N q ≤ 1/4 :=
    (div_le_iff₀ hz).mpr ((peierls N p hq).trans
      (mul_le_mul_of_nonneg_right (geometric _ hu) hz.le))
  change 1/2 ≤ 1 - 2 * ((∑ A ∈ bad N p, weight q A) / partition N q)
  linarith

open Filter

/-- Positive spontaneous magnetization in the plus boundary prescription. -/
theorem spontaneous (p : Point) {β J : ℝ} (hc : Real.log 15 ≤ 4*β*J) :
    1/2 ≤ liminf (fun N => magnetization N p β J) atTop := by
  apply le_liminf_of_le _ (Eventually.of_forall fun N => ordered N p hc)
  apply IsBoundedUnder.isCoboundedUnder_ge
  apply isBoundedUnder_of_eventually_le (a := 1)
  apply Eventually.of_forall
  intro N
  let q := Real.exp (-2*β*J)
  have hq : 0 < q := Real.exp_pos _
  have hm : 0 ≤ ∑ A ∈ bad N p, weight q A := sum_nonneg fun _ _ => pow_nonneg hq.le _
  exact sub_le_self _ (mul_nonneg (by norm_num) (div_nonneg hm (partition_pos N hq).le))

end
end QM.ManyBody.Ising
