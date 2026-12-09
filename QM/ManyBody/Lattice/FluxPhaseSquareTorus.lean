/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseTorus

/-!
# Canonical winding and plaquette flux in an even square torus

Index a row by the cyclic group of order `2*(n+1)`. The mirror at bond `k`
pairs columns `k-i` and `k+1+i`. Repeatedly copying the half that contains
the previously fixed plaquettes produces a minimizing configuration.

## Main results

* `squareTorus_flux_minimum` realizes all square and winding phases simultaneously.
-/

namespace QM.ManyBody

open Matrix Complex Fin.NatCast

/-- Coordinates in a periodic direction of even length. -/
abbrev FluxAxis (n : ℕ) := Fin ((n + 1) + (n + 1))

private instance axis_nonzero (n : ℕ) : NeZero ((n+1)+(n+1)) := ⟨by omega⟩

private abbrev Strip (n : ℕ) := Fin (n + 1)

private def axisChart {n : ℕ} (k : FluxAxis n) : Strip n ⊕ Strip n ≃ FluxAxis n :=
  ((Fin.revPerm.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans (Equiv.addLeft (k - n))

private lemma cast_lt {n j : ℕ} (hj : j < (n + 1) + (n + 1)) :
    ((⟨j, hj⟩ : FluxAxis n)) = (j : FluxAxis n) := by
  apply Fin.ext
  exact (Nat.mod_eq_of_lt hj).symm

private lemma axis_left {n : ℕ} (k : FluxAxis n) (i : Strip n) :
    axisChart k (.inl i) = k - (i.val : FluxAxis n) := by
  change k - n + Fin.castAdd (n + 1) i.rev = _
  rw [show Fin.castAdd (n + 1) i.rev = (i.rev.val : FluxAxis n) from
    cast_lt (by have := i.rev.isLt; omega)]
  have hv : i.rev.val + i.val = n := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [eq_sub_iff_add_eq, add_assoc, ← Nat.cast_add, hv, sub_add_cancel]

private lemma axis_right {n : ℕ} (k : FluxAxis n) (i : Strip n) :
    axisChart k (.inr i) = k + 1 + (i.val : FluxAxis n) := by
  change k - n + Fin.natAdd (n + 1) i = _
  rw [show Fin.natAdd (n+1) i = ((n+1+i.val : ℕ) : FluxAxis n) from
    cast_lt (by have := i.isLt; omega)]
  push_cast
  abel

/-- Left and right coordinates of the cut through bond `k` in the first direction. -/
def fluxAxisChart {n : ℕ} (Y : Type*) (k : FluxAxis n) :
    (Fin (n+1) × Y) ⊕ (Fin (n+1) × Y) ≃ FluxAxis n × Y :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((axisChart k).prodCongr (Equiv.refl Y))

/-- Product around a full periodic row, using opposite seams to display its two halves. -/
def windingProduct {n : ℕ} (H : Matrix (FluxAxis n) (FluxAxis n) ℂ) : ℂ :=
  mirrorCircuitProduct (H.submatrix (axisChart (n : FluxAxis n)) (axisChart n)) id

/-- Product of the four oriented hoppings around a rectangle. -/
def plaquetteProduct {X Y : Type*} (H : Matrix (X × Y) (X × Y) ℂ) (a b : X) (y z : Y) : ℂ :=
  H (b,y) (a,y) * H (a,z) (b,z) * (H (a,y) (a,z) * H (b,z) (b,y))

private def GoodStrip {X Y : Type*} (H : Matrix (X × Y) (X × Y) ℂ) (a b : X) : Prop :=
  ∀ y z, CanonicalProduct 1 (plaquetteProduct H a b y z)

private lemma good_symm {X Y : Type*} {H : Matrix (X × Y) (X × Y) ℂ} {a b : X}
    (h : GoodStrip H a b) : GoodStrip H b a := by
  intro y z
  simpa only [plaquetteProduct, mul_comm, mul_left_comm, mul_assoc] using h z y

/-- The two paths on either side of the final cut and their two closing bonds
are the edges of a cycle of length `2*(n+1)`. -/
private inductive FluxAxisBond (n : ℕ) : FluxAxis n → FluxAxis n → Prop where
  | left (i : Fin n) : FluxAxisBond n (axisChart (n : FluxAxis n) (.inl i.castSucc))
      (axisChart (n : FluxAxis n) (.inl i.succ))
  | right (i : Fin n) : FluxAxisBond n (axisChart (n : FluxAxis n) (.inr i.castSucc))
      (axisChart (n : FluxAxis n) (.inr i.succ))
  | first : FluxAxisBond n (axisChart (n : FluxAxis n) (.inl 0))
      (axisChart (n : FluxAxis n) (.inr 0))
  | last : FluxAxisBond n (axisChart (n : FluxAxis n) (.inl (Fin.last n)))
      (axisChart (n : FluxAxis n) (.inr (Fin.last n)))

private lemma first_step (n : ℕ) :
    axisChart (n : FluxAxis n) (.inl 0) + 1 = axisChart (n : FluxAxis n) (.inr 0) := by
  simp [axis_left, axis_right]

private lemma last_step (n : ℕ) :
    axisChart (n : FluxAxis n) (.inr (Fin.last n)) + 1 =
      axisChart (n : FluxAxis n) (.inl (Fin.last n)) := by
  have hz := Fin.natCast_self ((n+1)+(n+1))
  change (((n+1)+(n+1) : ℕ) : FluxAxis n) = 0 at hz
  push_cast at hz
  simp only [axis_left, axis_right, Fin.val_last, sub_self]
  convert hz using 1
  abel

private lemma left_step {n : ℕ} (i : Fin n) :
    axisChart (n : FluxAxis n) (.inl i.succ) + 1 =
      axisChart (n : FluxAxis n) (.inl i.castSucc) := by
  simp only [axis_left, Fin.val_succ, Nat.cast_succ, Fin.val_castSucc]
  abel

private lemma right_step {n : ℕ} (i : Fin n) :
    axisChart (n : FluxAxis n) (.inr i.castSucc) + 1 =
      axisChart (n : FluxAxis n) (.inr i.succ) := by
  simp only [axis_right, Fin.val_succ, Nat.cast_succ, Fin.val_castSucc]
  abel

private lemma successor_bond {n : ℕ} (x : FluxAxis n) :
    FluxAxisBond n x (x+1) ∨ FluxAxisBond n (x+1) x := by
  obtain ⟨i | i, rfl⟩ := (axisChart (n : FluxAxis n)).surjective x
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl (first_step n ▸ FluxAxisBond.first)
    · exact Or.inr (left_step j ▸ FluxAxisBond.left j)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inr (last_step n ▸ FluxAxisBond.last)
    · exact Or.inl (right_step j ▸ FluxAxisBond.right j)

/-- In cyclic coordinates the winding product traverses every bond once,
including the hopping across the periodic seam. -/
theorem windingProduct_eq_prod {n : ℕ} (H : Matrix (FluxAxis n) (FluxAxis n) ℂ) :
    windingProduct H = ∏ x : FluxAxis n, H (x+1) x := by
  let e := axisChart (n : FluxAxis n)
  rw [← e.prod_comp (fun x => H (x+1) x), Fintype.prod_sum_type]
  rw [Fin.prod_univ_succ (fun i => H (e (.inl i)+1) (e (.inl i))),
    Fin.prod_univ_castSucc (fun i => H (e (.inr i)+1) (e (.inr i)))]
  simp only [e, windingProduct, mirrorCircuitProduct, Matrix.submatrix_apply, id_eq,
    first_step, last_step, left_step, right_step, Finset.prod_mul_distrib]
  ring

variable {n : ℕ} {Y : Type*} [DecidableEq Y]

private abbrev Grid (n : ℕ) (Y : Type*) := Matrix (FluxAxis n × Y) (FluxAxis n × Y) ℂ

private noncomputable abbrev gridFold (H : Grid n Y) (k : FluxAxis n) :=
  foldAlong (fluxAxisChart Y k) H

/-- Hoppings along a column at fixed first coordinate. -/
def fluxColumn {X Y : Type*} (H : Matrix (X × Y) (X × Y) ℂ) (x : X) : Matrix Y Y ℂ :=
  H.submatrix (fun y => (x,y)) (fun y => (x,y))

/-- Hoppings along a row at fixed second coordinate. -/
def fluxRow {X Y : Type*} (H : Matrix (X × Y) (X × Y) ℂ) (y : Y) : Matrix X X ℂ :=
  H.submatrix (fun x => (x,y)) (fun x => (x,y))

private lemma grid_left (H : Grid n Y) (k : FluxAxis n) (i j : Strip n) (y z : Y) :
    gridFold H k (axisChart k (.inl i),y) (axisChart k (.inl j),z) =
      H (axisChart k (.inl i),y) (axisChart k (.inl j),z) :=
  congrFun (congrFun (foldAlong_chart (fluxAxisChart Y k) H) (.inl (i,y))) (.inl (j,z))

private lemma grid_right (H : Grid n Y) (k : FluxAxis n) (i j : Strip n) (y z : Y) :
    gridFold H k (axisChart k (.inr i),y) (axisChart k (.inr j),z) =
      -H (axisChart k (.inl i),y) (axisChart k (.inl j),z) :=
  congrFun (congrFun (foldAlong_chart (fluxAxisChart Y k) H) (.inr (i,y))) (.inr (j,z))

private lemma copy_strip (H : Grid n Y) (k : FluxAxis n) (i j : Strip n)
    (h : GoodStrip H (axisChart k (.inl i)) (axisChart k (.inl j))) :
    GoodStrip (gridFold H k) (axisChart k (.inl i)) (axisChart k (.inl j)) ∧
    GoodStrip (gridFold H k) (axisChart k (.inr i)) (axisChart k (.inr j)) := by
  constructor <;> intro y z <;> simpa only [plaquetteProduct, grid_left, grid_right, neg_mul_neg]
    using h y z

private lemma seam_strip {H : Grid n Y} (hh : H.IsHermitian) (k : FluxAxis n) (i : Strip n) :
    GoodStrip (gridFold H k) (axisChart k (.inl i)) (axisChart k (.inr i)) := by
  intro y z
  let e := fluxAxisChart Y k
  have hc := foldLeft_circuit (H.submatrix e e) (hh.submatrix e)
    (fun j : Fin 2 => if j = 0 then (i,y) else (i,z))
  rw [← foldAlong_chart] at hc
  have h₀ : (Fin.castSucc (0 : Fin 1)) = 0 := rfl
  have h₁ : Fin.last 1 ≠ 0 := by decide
  have h₂ : (0 : Fin 1).succ ≠ 0 := by decide
  have hl (a : Strip n) (b : Y) : e (.inl (a,b)) = (axisChart k (.inl a), b) := rfl
  have hr (a : Strip n) (b : Y) : e (.inr (a,b)) = (axisChart k (.inr a), b) := rfl
  simp only [mirrorCircuitProduct, Fin.prod_univ_one, h₀, h₁, h₂, ite_true, ite_false,
    Matrix.submatrix_apply, hl, hr] at hc
  exact hc

private lemma copy_columns {H : Grid n Y} (k : FluxAxis n) {P : Matrix Y Y ℂ → Prop}
    (hn : ∀ A, P A → P (-A)) (hc : ∀ x, P (fluxColumn H x)) :
    ∀ x, P (fluxColumn (gridFold H k) x) := by
  intro x
  obtain ⟨i | i, rfl⟩ := (axisChart k).surjective x
  · have he : fluxColumn (gridFold H k) (axisChart k (.inl i)) =
          fluxColumn H (axisChart k (.inl i)) :=
      Matrix.ext fun y z => grid_left H k i i y z
    rw [he]
    exact hc _
  · have he : fluxColumn (gridFold H k) (axisChart k (.inr i)) =
          -fluxColumn H (axisChart k (.inl i)) :=
      Matrix.ext fun y z => grid_right H k i i y z
    exact he ▸ hn _ (hc _)

private lemma grid_winding {H : Grid n Y} (hh : H.IsHermitian) (y : Y) :
    CanonicalProduct n (windingProduct (fluxRow (gridFold H n) y)) := by
  let e := fluxAxisChart Y (n : FluxAxis n)
  have hc := foldLeft_circuit (H.submatrix e e) (hh.submatrix e) (fun i : Strip n => (i,y))
  rw [← foldAlong_chart] at hc
  exact hc

private lemma left_at {k j : ℕ} (i : Strip n) (hs : j + i.val = k) :
    axisChart (k : FluxAxis n) (.inl i) = (j : FluxAxis n) := by
  rw [axis_left, sub_eq_iff_eq_add, ← Nat.cast_add, hs]

variable [Fintype Y]

private lemma fill_strips {X : Grid n Y} {G : Grid n Y → Prop} (hm : G X)
    (herm : ∀ H, G H → H.IsHermitian) (hs : ∀ H, G H → ∀ k, G (gridFold H k))
    {P : Matrix Y Y ℂ → Prop} (hn : ∀ A, P A → P (-A)) (hc : ∀ x, P (fluxColumn X x))
    (k : ℕ) (hk : k ≤ n) :
    ∃ H, G H ∧ (∀ x, P (fluxColumn H x)) ∧
      ∀ j : ℕ, j < k → GoodStrip H (j : FluxAxis n) ((j+1 : ℕ) : FluxAxis n) := by
  induction k with
  | zero => exact ⟨X, hm, hc, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
    obtain ⟨H, hH, hcH, hprev⟩ := ih (by omega)
    refine ⟨gridFold H k, hs H hH _, copy_columns _ hn hcH, ?_⟩
    intro j hj
    by_cases hjk : j = k
    · subst j
      simpa only [axis_left, axis_right, Fin.val_zero, Nat.cast_zero, sub_zero, add_zero,
        Nat.cast_succ] using seam_strip (herm H hH) (k : FluxAxis n) 0
    · let i : Strip n := ⟨k-j, by omega⟩
      let i' : Strip n := ⟨k-(j+1), by omega⟩
      have ha := left_at i (j := j) (k := k) (by dsimp [i]; omega)
      have hb := left_at i' (j := j+1) (k := k) (by dsimp [i']; omega)
      have hh := hprev j (by omega)
      rw [← ha, ← hb] at hh ⊢
      exact (copy_strip H k i i' hh).1

private theorem finish_strips {X : Grid n Y} {G : Grid n Y → Prop} (hm : G X)
    (herm : ∀ H, G H → H.IsHermitian) (hs : ∀ H, G H → ∀ k, G (gridFold H k))
    {P : Matrix Y Y ℂ → Prop} (hn : ∀ A, P A → P (-A)) (hc : ∀ x, P (fluxColumn X x)) :
    ∃ H, G H ∧ (∀ x, P (fluxColumn H x)) ∧
      (∀ y : Y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      ∀ a b, FluxAxisBond n a b → GoodStrip H a b := by
  obtain ⟨H, hH, hcH, hi⟩ := fill_strips hm herm hs hn hc n le_rfl
  refine ⟨gridFold H n, hs H hH _, copy_columns _ hn hcH, grid_winding (herm H hH), ?_⟩
  have inside (i : Fin n) : GoodStrip H (axisChart (n : FluxAxis n) (.inl i.castSucc))
      (axisChart (n : FluxAxis n) (.inl i.succ)) := by
    let j := n-(i.val+1)
    have ha := left_at i.castSucc (k := n) (j := j+1) (by dsimp [j]; omega)
    have hb := left_at i.succ (k := n) (j := j) (by dsimp [j]; omega)
    rw [ha, hb]
    exact good_symm (hi j (by dsimp [j]; omega))
  intro a b hab
  cases hab with
  | left i => exact (copy_strip H n _ _ (inside i)).1
  | right i => exact (copy_strip H n _ _ (inside i)).2
  | first => exact seam_strip (herm H hH) _ _
  | last => exact seam_strip (herm H hH) _ _

/-- The cylinder folding argument for any family of Hermitian hoppings preserved by the cuts. -/
theorem squareCylinder_of_folds {G : Grid n Y → Prop} {X : Grid n Y} (hX : G X)
    (herm : ∀ H, G H → H.IsHermitian) (hs : ∀ H, G H → ∀ k, G (gridFold H k)) :
    ∃ H, G H ∧ (∀ y : Y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      ∀ x, ∀ y z : Y, CanonicalProduct 1 (plaquetteProduct H x (x+1) y z) := by
  obtain ⟨H, hm, _, hw, hp⟩ := finish_strips (P := fun _ => True) hX herm hs (by simp) (by simp)
  refine ⟨H,hm,hw,fun x => ?_⟩
  exact (successor_bond x).elim (hp _ _) (fun h => good_symm (hp _ _ h))

/-- On an even periodic cylinder with mirror-symmetric bond magnitudes, one
free-electron minimizer has the canonical winding on every row and π flux
through every occupied square, including the closing seam. -/
theorem squareCylinder_flux_minimum (T : Matrix (FluxAxis n × Y) (FluxAxis n × Y) ℂ)
    (ht : T.IsHermitian)
    (hs : ∀ k, MirrorBonds (T.submatrix (fluxAxisChart Y k) (fluxAxisChart Y k))) :
    ∃ H, IsFluxMinimum T H ∧
      (∀ y : Y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      ∀ x, ∀ y z : Y, CanonicalProduct 1 (plaquetteProduct H x (x+1) y z) := by
  obtain ⟨X, hx, hmin⟩ := exists_hopping_flux_minimum ht
  exact squareCylinder_of_folds (G := IsFluxMinimum T) ⟨hx,hmin⟩ (fun _ h => h.1.1)
    (fun _ h k => h.foldAlong _ (hs k))

/-- Mirror coordinates for a cut across the second periodic direction. -/
def fluxSecondChart {n m : ℕ} (k : FluxAxis m) :=
  (fluxAxisChart (FluxAxis n) k).trans (Equiv.prodComm _ _)

/-- The torus folding argument fixes both windings for a family closed under spatial reflection. -/
theorem squareTorus_of_folds {n m : ℕ} {G : Grid n (FluxAxis m) → Prop} {X : Grid n (FluxAxis m)}
    (hm : G X) (herm : ∀ H, G H → H.IsHermitian) (hx : ∀ H, G H → ∀ k, G (gridFold H k))
    (hy : ∀ H, G H → G (foldAlong (fluxSecondChart (m : FluxAxis m)) H)) :
    ∃ H, G H ∧ (∀ y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      (∀ x, CanonicalProduct m (windingProduct (fluxColumn H x))) ∧
      ∀ x y, CanonicalProduct 1 (plaquetteProduct H x (x+1) y (y+1)) := by
  let e := fluxSecondChart (n := n) (m : FluxAxis m)
  have hc (x : FluxAxis n) :
      CanonicalProduct m (windingProduct (fluxColumn (foldAlong e X) x)) := by
    have hh := foldLeft_circuit (X.submatrix e e) ((herm X hm).submatrix e) (fun i : Strip m => (i,x))
    rw [← foldAlong_chart] at hh
    exact hh
  have hn (A : Matrix (FluxAxis m) (FluxAxis m) ℂ) : windingProduct (-A) = windingProduct A :=
    mirrorCircuit_neg _ _
  obtain ⟨H,hH,hw₂,hw₁,hp⟩ := finish_strips (hy X hm) herm hx
    (P := fun A => CanonicalProduct m (windingProduct A)) (fun A h => hn A ▸ h) hc
  refine ⟨H,hH,hw₁,hw₂,fun x y => ?_⟩
  have hg := (successor_bond x).elim (hp _ _) (fun h => good_symm (hp _ _ h))
  exact hg y (y+1)

/-- For even sides of lengths `2*(n+1)` and `2*(m+1)`, mirror symmetry of the
bond magnitudes in both directions gives one global minimizer with canonical
products on every plaquette and on every winding row and column. -/
theorem squareTorus_flux_minimum {n m : ℕ}
    (T : Matrix (FluxAxis n × FluxAxis m) (FluxAxis n × FluxAxis m) ℂ) (ht : T.IsHermitian)
    (hx : ∀ k, MirrorBonds (T.submatrix (fluxAxisChart _ k) (fluxAxisChart _ k)))
    (hy : ∀ k, MirrorBonds (T.submatrix (fluxSecondChart k) (fluxSecondChart k))) :
    ∃ H, IsFluxMinimum T H ∧
      (∀ y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      (∀ x, CanonicalProduct m (windingProduct (fluxColumn H x))) ∧
      ∀ x y, CanonicalProduct 1 (plaquetteProduct H x (x+1) y (y+1)) := by
  obtain ⟨X, hX, hmin⟩ := exists_hopping_flux_minimum ht
  have hm : IsFluxMinimum T X := ⟨hX,hmin⟩
  exact squareTorus_of_folds hm (fun _ h => h.1.1) (fun _ h k => h.foldAlong _ (hx k))
    (fun _ h => h.foldAlong _ (hy _))

end QM.ManyBody
