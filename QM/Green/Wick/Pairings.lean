/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# Labelled Wick pairings for two quartic vertices

The labels 0 and 1 are the external fermions. Each subsequent group of four labels is one
interaction vertex, in creation, creation, annihilation, annihilation order.

## Main results

* `connected_count_one` and `connected_count_two` count the pairings for each time ordering.
-/

namespace QM.Green.Wick

/-- A signed list of contractions, each oriented from left to right in the field word. -/
structure Diagram where
  odd : Bool
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- External label 1 is a creator. The first two fields of each quartic vertex are creators. -/
def creator (i : ℕ) : Bool := if i < 2 then i == 1 else (i - 2) % 4 < 2

/-- Remove each possible partner in turn. Passing one field reverses the fermionic sign. -/
def partners (i : ℕ) : List ℕ → List (Bool × ℕ × List ℕ)
  | [] => []
  | j :: js =>
    let tail := (partners i js).map fun (s, k, rest) => (!s, k, j :: rest)
    if creator i == creator j then tail else (false, j, js) :: tail

/-- Full oriented pairings of a field word, with the sign given by fermionic interchanges. -/
def pairings : ℕ → List ℕ → List Diagram
  | 0, [] => [⟨false, []⟩]
  | n + 1, i :: js => (partners i js).flatMap fun (s, j, rest) =>
      (pairings n rest).map fun p => ⟨s ^^ p.odd, (i, j) :: p.edges⟩
  | _, _ => []

/-- Vertex of a field position, treating the two external fields as separate vertices. -/
def vertex (i : ℕ) : ℕ := if i < 2 then i else 2 + (i - 2) / 4

/-- Every proper cut containing external vertex 0 has a contraction crossing it. -/
def connectedOn (nodes : List ℕ) (p : Diagram) : Bool :=
  nodes.sublists.all fun cut =>
    !cut.contains 0 || cut.length == nodes.length || p.edges.any fun (i, j) =>
      cut.contains (vertex i) != cut.contains (vertex j)

/-- Chronological words classified by the number of vertices to the left of the external
annihilator. The external creator is at zero and placed last. -/
def fieldWord (n left : ℕ) : List ℕ :=
  let slots := (List.range (4 * n)).map (· + 2)
  slots.take (4 * left) ++ [0] ++ slots.drop (4 * left) ++ [1]

/-- First order has four connected labelled contractions in either time ordering. -/
theorem connected_count_one (k : Fin 2) :
    ((pairings 3 (fieldWord 1 k)).filter (connectedOn [0, 1, 2])).length = 4 := by
  fin_cases k <;> decide +kernel

/-- Second order has eighty connected labelled contractions in each of the three orderings. -/
theorem connected_count_two (k : Fin 3) :
    ((pairings 5 (fieldWord 2 k)).filter (connectedOn [0, 1, 2, 3])).length = 80 := by
  fin_cases k <;> decide +kernel

/-- Number of intersecting pairs of contraction arcs above the ordered word. The first
endpoint of the first arc precedes the first endpoint of the second, so each crossing is counted
once. -/
def crossingCount (w : List ℕ) (p : Diagram) : ℕ :=
  (p.edges.map fun (a, b) => p.edges.countP fun (c, d) =>
    w.idxOf a < w.idxOf c && w.idxOf c < w.idxOf b && w.idxOf b < w.idxOf d).sum

private def crossingSigns (w : List ℕ) (ps : List Diagram) : Bool :=
  ps.all fun p => p.odd == (crossingCount w p % 2 == 1)

/-- The recursive CAR signs equal the parity of arc crossings in every one-vertex diagram. -/
theorem crossing_sign_one (k : Fin 2) {p : Diagram} (hp : p ∈ pairings 3 (fieldWord 1 k)) :
    p.odd = (crossingCount (fieldWord 1 k) p % 2 == 1) := by
  have hc : crossingSigns (fieldWord 1 k) (pairings 3 (fieldWord 1 k)) = true := by
    fin_cases k <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hc _ hp)

/-- The recursive CAR signs equal the parity of arc crossings in every two-vertex diagram. -/
theorem crossing_sign_two (k : Fin 3) {p : Diagram} (hp : p ∈ pairings 5 (fieldWord 2 k)) :
    p.odd = (crossingCount (fieldWord 2 k) p % 2 == 1) := by
  have hc : crossingSigns (fieldWord 2 k) (pairings 5 (fieldWord 2 k)) = true := by
    fin_cases k <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hc _ hp)

/-- Evaluate a signed list of contractions in an arbitrary complex two-point kernel. -/
noncomputable def Diagram.weight (C : ℕ → ℕ → ℂ) (p : Diagram) : ℂ :=
  (if p.odd then -1 else 1) * (p.edges.map fun (i, j) => C i j).prod

/-- Sum of the weights of labelled diagrams. -/
noncomputable def diagramSum (C : ℕ → ℕ → ℂ) (ps : List Diagram) : ℂ :=
  (ps.map (Diagram.weight C)).sum

private def join (ps qs : List Diagram) := ps.flatMap fun p =>
  qs.map fun q => Diagram.mk (p.odd ^^ q.odd) (p.edges ++ q.edges)

private def canonical (p : Diagram) : Diagram :=
  ⟨p.odd, p.edges.insertionSort (fun a b => a.1 ≤ b.1)⟩

private lemma weight_canonical (C : ℕ → ℕ → ℂ) (p : Diagram) :
    (canonical p).weight C = p.weight C := by
  unfold Diagram.weight canonical
  congr 1
  exact ((List.perm_insertionSort _ _).map _).prod_eq

private lemma same_sum (C : ℕ → ℕ → ℂ) {ps qs : List Diagram}
    (h : (ps.map canonical).Perm (qs.map canonical)) : diagramSum C ps = diagramSum C qs := by
  have he := (h.map (Diagram.weight C)).sum_eq
  simpa [diagramSum, List.map_map, Function.comp_def, weight_canonical] using he

private lemma sum_append (C : ℕ → ℕ → ℂ) (ps qs : List Diagram) :
    diagramSum C (ps ++ qs) = diagramSum C ps + diagramSum C qs := by simp [diagramSum]

private lemma sum_join (C : ℕ → ℕ → ℂ) (ps qs : List Diagram) :
    diagramSum C (join ps qs) = diagramSum C ps * diagramSum C qs := by
  have hw (p q : Diagram) : (Diagram.mk (p.odd ^^ q.odd) (p.edges ++ q.edges)).weight C =
      p.weight C * q.weight C := by
    rcases p with ⟨s, e⟩
    rcases q with ⟨t, f⟩
    cases s <;> cases t <;> simp [Diagram.weight]
  induction ps with
  | nil => simp [diagramSum, join]
  | cons p ps ih =>
    rw [show join (p :: ps) qs = _ ++ join ps qs from rfl, sum_append, ih]
    simp only [diagramSum, List.map_cons, List.sum_cons, add_mul, List.map_map,
      Function.comp_def, hw, List.sum_map_mul_left]

/-- Diagrams on the subword induced by the given vertices, in the original time ordering. -/
def onVertices (w nodes : List ℕ) : List Diagram :=
  let v := w.filter (fun i => nodes.contains (vertex i))
  pairings (v.length / 2) v

/-- The non-vacuum part of the diagrams on an induced subword. -/
def linked (w nodes : List ℕ) : List Diagram := (onVertices w nodes).filter (connectedOn nodes)

/-- At first order the discarded diagrams factor into the free external line and the vacuum
expectation of the interaction vertex. -/
theorem linked_sum_one (C : ℕ → ℕ → ℂ) (k : Fin 2) :
    let w := fieldWord 1 k
    diagramSum C (onVertices w [0, 1, 2]) = diagramSum C (linked w [0, 1, 2]) +
      diagramSum C (onVertices w [0, 1]) * diagramSum C (onVertices w [2]) := by
  dsimp only
  rw [← sum_join, ← sum_append]
  apply same_sum
  fin_cases k <;> decide +kernel

/-- Partition the diagrams by the component containing the external line. At second order
the complement is empty, one isolated vertex, or a two-vertex vacuum diagram. -/
theorem linked_sum_two (C : ℕ → ℕ → ℂ) (k : Fin 3) :
    let w := fieldWord 2 k
    diagramSum C (onVertices w [0, 1, 2, 3]) = diagramSum C (linked w [0, 1, 2, 3]) +
      diagramSum C (linked w [0, 1, 2]) * diagramSum C (onVertices w [3]) +
      diagramSum C (linked w [0, 1, 3]) * diagramSum C (onVertices w [2]) +
      diagramSum C (onVertices w [0, 1]) * diagramSum C (onVertices w [2, 3]) := by
  dsimp only
  simp only [← sum_join, ← sum_append]
  apply same_sum
  fin_cases k <;> decide +kernel

/-- The first-order factorization also holds inside the ten-position word when either
quartic vertex is omitted. -/
theorem linked_sum_single_vertex (C : ℕ → ℕ → ℂ) (k : Fin 3) (v : Fin 2) :
    let w := fieldWord 2 k
    let j := v.val + 2
    diagramSum C (onVertices w [0, 1, j]) = diagramSum C (linked w [0, 1, j]) +
      diagramSum C (onVertices w [0, 1]) * diagramSum C (onVertices w [j]) := by
  dsimp only
  rw [← sum_join, ← sum_append]
  apply same_sum
  fin_cases k <;> fin_cases v <;> decide +kernel

end QM.Green.Wick
