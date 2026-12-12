/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Lattice.MarshallGround
import QM.ManyBody.Lattice.SpinExchange

/-!
# Nagaoka ferromagnetism in the one-hole projected Hubbard model

## Main results

* `nagaoka` gives a fully polarized ground state.
* `nagaoka_multiplet` identifies the full ground eigenspace under connectivity.
-/

namespace QM.ManyBody.Nagaoka

open Matrix QM.Finite Marshall

variable {V : Type*} [DecidableEq V]

open Equiv Finset
open scoped Pointwise

/-- N occupied spin slots and N+1 lattice sites. The extra site is the
reference position of the hole. The finset lists the down spins. -/
abbrev Config (V : Type*) := Option V × Finset V

/-- Position of slot i when the hole is at x. -/
def site (x : Option V) (i : V) := swap none x (some i)

lemma site_ne (x : Option V) (i : V) : site x i ≠ x := by
  simpa [site] using (swap none x).injective.ne (show some i ≠ none by simp)

/-- There is exactly one occupied slot at every site other than the hole. -/
theorem occupied {x y : Option V} (h : y ≠ x) : ∃! i, site x i = y := by
  have hn : swap none x y ≠ none := by
    intro he
    have := congrArg (swap none x) he
    simp at this
    exact h this
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hn
  refine ⟨i,?_,?_⟩
  · change swap none x (some i) = y
    rw [← hi,swap_apply_self]
  intro j hj
  rw [← hj,site,swap_apply_self] at hi
  exact Option.some.inj hi

/-- The change of spin slots when the electron at y moves to x. -/
def transport : Option V → Option V → Perm V
  | some i, some j => swap i j
  | _, _ => 1

/-- Transport moves just the electron at the new hole, leaving all other
occupied sites fixed. -/
theorem site_transport (x y : Option V) (i : V) :
    site y (transport x y i) = swap x y (site x i) := by
  cases x <;> cases y <;> simp [site,transport,swap_apply_def] <;> split_ifs <;> grind

private lemma reverse (x y : Option V) : transport y x = (transport x y)⁻¹ := by
  cases x <;> cases y <;> simp [transport,swap_comm]

/-- Lift one hole hop to the full spin configuration. -/
def hop (s : Config V) (y : Option V) : Config V := (y,transport s.1 y • s.2)

@[simp] lemma hop_card (s : Config V) (y : Option V) : (hop s y).2.card = s.2.card := by
  simp [hop]

@[simp] lemma hop_back (s : Config V) (y : Option V) : hop (hop s y) s.1 = s := by
  simp only [hop,reverse s.1 y,inv_smul_smul,Prod.mk.eta]

variable (t : Matrix (Option V) (Option V) ℝ)

/-- The projected one-hole Hamiltonian in the signed configuration basis.
The electron hopping convention is +t. -/
def ham : Matrix (Config V) (Config V) ℝ :=
  fun s u => if hop s u.1 = u then -t s.1 u.1 else 0

lemma ham_symm (hs : t.IsSymm) : (ham t).IsSymm := by
  ext s u
  have eq : hop u s.1 = s ↔ hop s u.1 = u := by
    constructor
    · intro h
      rw [← h,hop_back]
    · intro h
      rw [← h,hop_back]
  simp only [transpose_apply,ham,eq,hs.apply s.1 u.1]

variable [Fintype V]

lemma ham_action (u : Config V → ℝ) (s : Config V) :
    (ham t *ᵥ u) s = ∑ y, -t s.1 y * u (hop s y) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (hop s y).2]
  · simp [ham,hop]
  · intro v _ hv
    simp [ham,hop] at hv ⊢
    exact fun h => (hv h.symm).elim
  · simp

/-- A labelled configuration records the permutation from electron labels
to occupied slots in addition to the hole position and the down-spin set. -/
abbrev Labelled (V : Type*) := Config V → Perm V → ℂ

private def phase : Option V → ℂ
  | none => 1
  | some _ => -1

/-- Antisymmetry under relabelling the N electrons. -/
def Alternating (Φ : Labelled V) : Prop :=
  ∀ s π ρ, Φ s (π * ρ) = ((Perm.sign ρ : ℤ) : ℂ) * Φ s π

/-- The extra sign fixes the orientation as the hole moves. -/
def encode (u : Config V → ℂ) : Labelled V :=
  fun s π => phase s.1 * ((Perm.sign π : ℤ) : ℂ) * u s

/-- Projected hopping in first quantization. Only moves into the unique
empty site survive the projection forbidding double occupancy. -/
def projected (Φ : Labelled V) : Labelled V :=
  fun s π => ∑ y, (t s.1 y : ℂ) * Φ (hop s y) (transport s.1 y * π)

theorem alternating_iff (Φ : Labelled V) : Alternating Φ ↔ ∃! u, encode u = Φ := by
  have sq (x : Option V) : phase x * phase x = 1 := by cases x <;> simp [phase]
  constructor
  · intro h
    refine ⟨fun s => phase s.1 * Φ s 1,?_,?_⟩
    · funext s π
      have hh := h s 1 π
      rw [one_mul] at hh
      unfold encode
      rw [hh]
      linear_combination ((Perm.sign π : ℤ) : ℂ) * Φ s 1 * sq s.1
    · intro v hv
      funext s
      rw [← hv]
      simp [encode,← mul_assoc,sq]
  · rintro ⟨u,rfl,_⟩ s π ρ
    simp [encode,Perm.sign_mul]
    ring

private lemma phase_transport (x y : Option V) (hne : x ≠ y) :
    phase y * ((Perm.sign (transport x y) : ℤ) : ℂ) = -phase x := by
  cases x <;> cases y <;> simp [phase,transport] at hne ⊢
  simp [hne]

lemma complex_action (u : Config V → ℂ) (s : Config V) : (complexMatrix (ham t) *ᵥ u) s = ∑ y, -(t s.1 y : ℂ) * u (hop s y) := by
    rw [mulVec,dotProduct,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (hop s y).2]
    · simp [complexMatrix,ham,hop]
    · intro v _ hv
      have h : hop s y ≠ (y,v) := fun he => hv (congrArg Prod.snd he).symm
      simp [complexMatrix,ham,h]
    · simp

/-- Fermion antisymmetry converts positive electron hopping to negative
hole hopping, including hops involving the reference site. -/
theorem projected_encode (h0 : ∀ x, t x x = 0) (u : Config V → ℂ) :
    projected t (encode u) = encode (complexMatrix (ham t) *ᵥ u) := by
  funext s π
  rw [projected,encode,complex_action,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : s.1 = y
  · subst y
    simp [h0]
  have hsign := phase_transport s.1 y h
  simp only [encode,hop,Perm.sign_mul,Units.val_mul,Int.cast_mul]
  linear_combination (t s.1 y : ℂ) * ((Perm.sign π : ℤ) : ℂ) * u (y,transport s.1 y • s.2) * hsign

/-- Positive bonds connect all hole positions. -/
def Connected : Prop := ∀ x y, Relation.ReflTransGen (fun i j => 0 < t i j) x y

/-- Tasaki connectivity in each fixed magnetization sector. -/
def SectorConnected : Prop := ∀ s u : Config V, s.2.card = u.2.card →
  Relation.ReflTransGen (fun v w => ∃ y, 0 < t v.1 y ∧ hop v y = w) s u

/-- Energy of a single hole. -/
noncomputable def energy := groundEnergy (complexMatrix (-t))

/-- Spectral bottom on the full complex projected space. -/
noncomputable def bottom := groundEnergy (complexMatrix (ham t))

private lemma hole_pos (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j) (hc : Connected t) :
    ∃ p : Option V → ℝ, (∀ x, 0 < p x) ∧ (-t) *ᵥ p = energy t • p := by
  have hsym : (-t).IsSymm := hs.neg
  obtain ⟨hb,w,hw,he⟩ := real_ground_data hsym
  have off : ∀ i j, i ≠ j → (-t) i j ≤ 0 := fun i j _ => neg_nonpos.mpr (ht i j)
  have h := abs_eigen_of_nonpos hsym off hb he
  refine ⟨fun i => |w i|,fun i => abs_pos.mpr ?_,h⟩
  intro hz
  apply hw
  funext j
  apply abs_eq_zero.mp
  induction hc i j with
  | refl => exact abs_eq_zero.mpr hz
  | tail _ hxy ih =>
    exact zero_of_negative_bond off (fun k => abs_nonneg (w k)) h (neg_neg_of_pos hxy) ih

omit [Fintype V] in
private lemma offdiag (ht : ∀ i j, 0 ≤ t i j) : ∀ s u, s ≠ u → ham t s u ≤ 0 := by
  intro s u _
  unfold ham
  split
  · exact neg_nonpos.mpr (ht _ _)
  · exact le_rfl

private lemma lift_eigen {p : Option V → ℝ} (he : (-t) *ᵥ p = energy t • p) :
    ham t *ᵥ (fun s => p s.1) = energy t • (fun s => p s.1) := by
  funext s
  rw [ham_action]
  exact congrFun he s.1

private lemma bottom_eq (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j)
    {p : Option V → ℝ} (hp : ∀ i, 0 < p i) (he : (-t) *ᵥ p = energy t • p) :
    bottom t = energy t := by
  obtain ⟨hb,w,hw,heig⟩ := real_ground_data (ham_symm t hs)
  let v : Config V → ℝ := fun s => p s.1
  let z : Config V → ℝ := fun s => |w s|
  have hz : ham t *ᵥ z = bottom t • z := abs_eigen_of_nonpos (ham_symm t hs) (offdiag t ht) hb heig
  have hv : ham t *ᵥ v = energy t • v := lift_eigen t he
  have pos : 0 < v ⬝ᵥ z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hp s.1).le (abs_nonneg _))
      ⟨i,mem_univ _,mul_pos (hp i.1) (abs_pos.mpr hi)⟩
  have eq := dotProduct_mulVec v (ham t) z
  rw [hz,← mulVec_transpose,(ham_symm t hs).eq,hv,dotProduct_smul,smul_dotProduct] at eq
  exact mul_right_cancel₀ pos.ne' eq

/-- Magnetization sector indexed by the number of down spins. -/
def sector (s : Config V) : Fin (Fintype.card V+1) :=
  ⟨s.2.card,Nat.lt_succ_of_le (card_le_univ _)⟩

private lemma sector_hop (s : Config V) (y : Option V) : sector (hop s y) = sector s :=
  Fin.ext (hop_card s y)

/-- One amplitude per magnetization sector, times a common hole profile. -/
def lift (p : Option V → ℝ) : (Fin (Fintype.card V+1) → ℂ) →ₗ[ℂ] (Config V → ℂ) where
  toFun c s := (p s.1 : ℂ) * c (sector s)
  map_add' c d := by ext s; simp [mul_add]
  map_smul' z c := by funext s; simp [mul_left_comm]

private lemma lift_complex {p : Option V → ℝ} (he : (-t) *ᵥ p = energy t • p)
    (c : Fin (Fintype.card V+1) → ℂ) :
    complexMatrix (ham t) *ᵥ lift p c = (energy t : ℂ) • lift p c := by
  funext s
  rw [complex_action]
  have h := congrFun (complexify_eigen he) s.1
  simp only [complexMatrix,mulVec,dotProduct,map_apply,Matrix.neg_apply,Complex.ofReal_neg,Pi.smul_apply,
    smul_eq_mul] at h
  change (∑ y, -(t s.1 y : ℂ) * ((p y : ℂ)* c (sector (hop s y)))) =
    (energy t : ℂ) * ((p s.1 : ℂ)*c (sector s))
  simp_rw [sector_hop,← mul_assoc,← Finset.sum_mul,h]

/-- Raising flips one down spin to up. The sum is over possible inputs
for a specified output configuration. -/
def plus (u : Config V → ℂ) (s : Config V) : ℂ :=
  ∑ i ∈ s.2ᶜ, u (s.1,insert i s.2)

/-- Lowering flips one up spin to down. -/
def minus (u : Config V → ℂ) (s : Config V) : ℂ :=
  ∑ i ∈ s.2, u (s.1,s.2.erase i)

/-- Total spin squared in the projected basis, S⁻S⁺ + Sᶻ(Sᶻ+1). -/
noncomputable def totalSpinSq (u : Config V → ℂ) (s : Config V) : ℂ :=
  let m := (Fintype.card V : ℂ)/2 - s.2.card
  minus (plus u) s + m*(m+1)*u s

/-- Spin quantum number for saturated magnetization. -/
noncomputable def maxSpin (V : Type*) [Fintype V] : ℂ := (Fintype.card V : ℂ)/2

private lemma saturated (p : Option V → ℝ) (c : Fin (Fintype.card V+1) → ℂ) :
    totalSpinSq (lift p c) = (maxSpin V*(maxSpin V+1)) • lift p c := by
  let u := lift p c
  funext s
  have hp (i : V) (hi : i ∈ s.2) :
      plus u (s.1,s.2.erase i) = ((Fintype.card V : ℂ)-s.2.card+1)*u s := by
    have he (j : V) (hj : j ∈ (s.2.erase i)ᶜ) : u (s.1,insert j (s.2.erase i)) = u s := by
      have hh : sector (s.1,insert j (s.2.erase i)) = sector s := by
        apply Fin.ext
        exact (card_insert_of_notMem (mem_compl.mp hj)).trans (card_erase_add_one hi)
      change (p s.1 : ℂ)*c _ = (p s.1 : ℂ)*c _
      rw [hh]
    have hcard : ((s.2.erase i).card : ℂ) + 1 = s.2.card := by exact_mod_cast card_erase_add_one hi
    unfold plus
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _)]
    congr 1
    linear_combination -hcard
  change minus (plus u) s + _ * u s = _ * u s
  unfold minus
  rw [sum_congr rfl hp,sum_const,nsmul_eq_mul]
  unfold maxSpin
  ring

/-- A complex vector at the lowest energy of the projected model. -/
noncomputable def groundSpace : Submodule ℂ (Config V → ℂ) :=
  Module.End.eigenspace (complexMatrix (ham t)).mulVecLin (bottom t : ℂ)

private lemma mem_ground {u : Config V → ℂ} :
    u ∈ groundSpace t ↔ complexMatrix (ham t) *ᵥ u = (bottom t : ℂ) • u :=
  Module.End.mem_eigenspace_iff

private lemma propagate (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j) (hc : SectorConnected t)
    {u : Config V → ℝ} (he : ham t *ᵥ u = bottom t • u)
    {s w : Config V} (hsw : s.2.card = w.2.card) (hu : u s = 0) : u w = 0 := by
  have h := abs_eigen_of_nonpos (ham_symm t hs) (offdiag t ht)
    (real_ground_data (ham_symm t hs)).1 he
  apply abs_eq_zero.mp
  have path := hc s w hsw
  clear hsw
  induction path with
  | refl => exact abs_eq_zero.mpr hu
  | @tail a b _ step ih =>
    obtain ⟨y,hy,rfl⟩ := step
    exact zero_of_negative_bond (offdiag t ht) (fun k => abs_nonneg (u k)) h
      (show ham t a (hop a y) < 0 by simp [ham,hop,hy]) ih

omit [DecidableEq V] in
private lemma sector_onto (k : Fin (Fintype.card V+1)) :
    ∃ s : Config V, sector s = k := by
  obtain ⟨D,_,hd⟩ := Finset.exists_subset_card_eq (s := (univ : Finset V))
    (n := k.val) (by rw [card_univ]; exact Nat.le_of_lt_succ k.isLt)
  exact ⟨(none,D),Fin.ext hd⟩

omit [DecidableEq V] in
private lemma lift_inj {p : Option V → ℝ} (hp : ∀ i, 0 < p i) : Function.Injective (lift p) := by
  intro c d h
  funext k
  obtain ⟨s,rfl⟩ := sector_onto k
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hp s.1).ne') (congrFun h s)

private lemma full_range (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j) (hc : SectorConnected t)
    {p : Option V → ℝ} (hp : ∀ i, 0 < p i) (he : (-t) *ᵥ p = energy t • p) :
    groundSpace t = LinearMap.range (lift p) := by
  have eq := bottom_eq t hs ht hp he
  have mem (c) : lift p c ∈ groundSpace t :=
    (mem_ground t).mpr (by rw [eq]; exact lift_complex t he c)
  refine le_antisymm ?_ (by rintro _ ⟨c,rfl⟩; exact mem c)
  intro u hu
  choose s hs' using (sector_onto (V := V))
  let c := fun k => u (s k) / (p (s k).1 : ℂ)
  have hz : u - lift p c ∈ groundSpace t := (groundSpace t).sub_mem hu (mem c)
  obtain ⟨hre,him⟩ := complex_eigen_parts ((mem_ground t).mp hz)
  have zero (k) : (u - lift p c) (s k) = 0 := by
    change u (s k) - (p (s k).1 : ℂ) * c (sector (s k)) = 0
    rw [hs']
    unfold c
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp _).ne'),sub_self]
  refine ⟨c,?_⟩
  apply eq_of_sub_eq_zero
  rw [← neg_sub,neg_eq_zero]
  funext w
  have card : (s (sector w)).2.card = w.2.card := congrArg Fin.val (hs' (sector w))
  apply Complex.ext
  · exact propagate t hs ht hc hre card (congrArg Complex.re (zero _))
  · exact propagate t hs ht hc him card (congrArg Complex.im (zero _))

/-- Strong Nagaoka theorem. The entire complex ground space has one
amplitude per down-spin count and a common strictly positive hole
profile. Its dimension is N+1 and every vector has spin N/2. -/
theorem nagaoka_multiplet (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j)
    (hc : Connected t) (hsector : SectorConnected t) :
    bottom t = energy t ∧
    (∃ p : Option V → ℝ, (∀ x, 0 < p x) ∧ (-t) *ᵥ p = energy t • p ∧
      groundSpace t = LinearMap.range (lift p)) ∧
    Module.finrank ℂ (groundSpace t) = Fintype.card V + 1 ∧
    ∀ u ∈ groundSpace t, totalSpinSq u = (maxSpin V*(maxSpin V+1)) • u := by
  obtain ⟨p,hp,he⟩ := hole_pos t hs ht hc
  have eq := full_range t hs ht hsector hp he
  refine ⟨bottom_eq t hs ht hp he,⟨p,hp,he,eq⟩,?_,?_⟩
  · rw [eq,LinearMap.finrank_range_of_inj (lift_inj hp)]
    simp
  · rw [eq]
    rintro _ ⟨c,rfl⟩
    exact saturated p c

/-- A hub joined to every site of a connected graph suffices for both
connectivity hypotheses. Three hops around a triangle exchange the two
outer spins while returning the hole to the hub. -/
theorem hub_connectivity (hs : t.IsSymm) (G : SimpleGraph V) (hg : G.Connected)
    (hub : ∀ i, 0 < t none (some i)) (rim : ∀ i j, G.Adj i j → 0 < t (some i) (some j)) :
    Connected t ∧ SectorConnected t := by
  have back (i : V) : 0 < t (some i) none := by rw [hs.apply]; exact hub i
  constructor
  · intro x y
    have arrive : Relation.ReflTransGen (fun i j => 0 < t i j) x none := by
      cases x with
      | none => exact .refl
      | some i => exact .single (back i)
    cases y with
    | none => exact arrive
    | some j => exact arrive.tail (hub j)
  · rintro ⟨x,A⟩ ⟨y,B⟩ hcard
    let step := fun s u : Config V => ∃ j, 0 < t s.1 j ∧ hop s j = u
    let reach := Relation.ReflTransGen step
    have enter (D : Finset V) (i : V) : step (none,D) (some i,D) :=
      ⟨some i,hub i,by simp [hop,transport]⟩
    have leave (D : Finset V) (i : V) : step (some i,D) (none,D) :=
      ⟨none,back i,by simp [hop,transport]⟩
    have arrive : reach (x,A) (none,A) := by
      cases x with
      | none => exact .refl
      | some i => exact .single (leave A i)
    have depart : reach (none,B) (y,B) := by
      cases y with
      | none => exact .refl
      | some j => exact .single (enter B j)
    refine arrive.trans (Relation.ReflTransGen.trans ?_ depart)
    let P := fun s : SpinSector V A.card => reach (none,A) (none,s.val)
    refine spinExchange_induction G hg P ⟨A,rfl⟩ .refl ?_ ⟨B,hcard.symm⟩
    intro i j hij D hD
    have edge : step (some i,D.val) (some j,swap i j • D.val) :=
      ⟨some j,rim i j hij,rfl⟩
    exact ((hD.tail (enter D.val i)).tail edge).tail (leave _ j)

/-- Equal spin amplitudes in the sector with k down spins. -/
def level (p : Option V → ℝ) (k : ℕ) (s : Config V) : ℂ :=
  if s.2.card = k then (p s.1 : ℂ) else 0

omit [Fintype V] in
/-- The levels form a single ladder. Lowering the all-up state successively
reaches each sector, with the combinatorial factor k+1 at the next step. -/
theorem lower_level (p : Option V → ℝ) (k : ℕ) :
    minus (level p k) = ((k+1 : ℕ) : ℂ) • level p (k+1) := by
  funext s
  rw [minus,Pi.smul_apply,smul_eq_mul]
  by_cases h : s.2.card = k+1
  · have eq (i : V) (hi : i ∈ s.2) : level p k (s.1,s.2.erase i) = (p s.1 : ℂ) := by
      have hh := card_erase_add_one hi
      simp [level,show (s.2.erase i).card = k by omega]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,h]
    simp [level,h]
  · have eq (i : V) (hi : i ∈ s.2) : level p k (s.1,s.2.erase i) = 0 := by
      have hh := card_erase_add_one hi
      simp [level,show (s.2.erase i).card ≠ k by omega]
    rw [sum_eq_zero eq]
    simp [level,h]

/-- Every magnetization is represented at the ground energy even without
the additional sector connectivity assumption. -/
theorem ground_levels (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j) (hc : Connected t) :
    bottom t = energy t ∧ ∃ p : Option V → ℝ, (∀ x, 0 < p x) ∧ ∀ k ≤ Fintype.card V,
      level p k ∈ groundSpace t ∧ level p k ≠ 0 ∧
      totalSpinSq (level p k) = (maxSpin V*(maxSpin V+1)) • level p k := by
  obtain ⟨p,hp,he⟩ := hole_pos t hs ht hc
  refine ⟨bottom_eq t hs ht hp he,p,hp,fun k hk => ?_⟩
  let c : Fin (Fintype.card V+1) → ℂ := fun i => if i.val = k then 1 else 0
  have eq : level p k = lift p c := by
    funext s
    simp [level,lift,c,sector]
  rw [eq]
  refine ⟨(mem_ground t).mpr ?_,?_,saturated p c⟩
  · rw [bottom_eq t hs ht hp he]
    exact lift_complex t he c
  · intro h
    have hz := lift_inj hp (h.trans (map_zero (lift p)).symm)
    have hh := congrFun hz ⟨k,Nat.lt_succ_of_le hk⟩
    simp [c] at hh

/-- Weak Nagaoka theorem. Just connectivity of the hopping graph suffices
for an all-up ground vector. All magnetizations have the one-hole energy. -/
theorem nagaoka (hs : t.IsSymm) (ht : ∀ i j, 0 ≤ t i j) (hc : Connected t) :
    bottom t = energy t ∧
    ∃ u ∈ groundSpace t, u ≠ 0 ∧ (∀ s : Config V, s.2 ≠ ∅ → u s = 0) ∧
      totalSpinSq u = (maxSpin V*(maxSpin V+1)) • u := by
  obtain ⟨eq,p,_,levels⟩ := ground_levels t hs ht hc
  obtain ⟨hm,hne,hspin⟩ := levels 0 (Nat.zero_le _)
  refine ⟨eq,level p 0,hm,hne,fun s h => ?_,hspin⟩
  simp [level,h]

end QM.ManyBody.Nagaoka
