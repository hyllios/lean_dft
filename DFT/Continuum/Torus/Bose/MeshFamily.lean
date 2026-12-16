/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshTrace

/-!
# A common subsequence of ordered real grid modes

## Main results

* `mode_family` extracts all eigenfunctions along a single refinement.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Matrix Matrix.Spectral

private lemma diagonal_limits {X : Type} [TopologicalSpace X] (u : ℕ → ℕ → X)
    (P : ℕ → X → Prop)
    (extract : ∀ i (r : ℕ → ℕ), StrictMono r → ∃ (x : X) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j ↦ u i (r (k j))) atTop (𝓝 x) ∧ P i x) :
    ∃ (f : ℕ → X) (r : ℕ → ℕ), StrictMono r ∧
      ∀ i, Tendsto (fun j ↦ u i (r j)) atTop (𝓝 (f i)) ∧ P i (f i) := by
  let S := {r : ℕ → ℕ // StrictMono r}
  choose f k hk lim hp using fun i (r : S) ↦ extract i r.val r.prop
  let R : ℕ → S := Nat.rec ⟨id, strictMono_id⟩
    (fun i r ↦ ⟨r.val ∘ k i r, r.prop.comp (hk i r)⟩)
  have succ (i t) : (R (i + 1)).val t = (R i).val (k i (R i) t) := rfl
  have sub (i n : ℕ) (hin : i ≤ n) (t : ℕ) :
      ∃ l ≥ t, (R n).val t = (R i).val l := by
    induction n, hin using Nat.le_induction generalizing t with
    | base => exact ⟨t, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨l, hl, h⟩ := ih (k n (R n) t)
      exact ⟨l, ((hk n (R n)).id_le _).trans hl, (succ n t).trans h⟩
  let r (n) := (R n).val n
  have hr : StrictMono r := by
    intro i n hin
    obtain ⟨l, hl, h⟩ := sub i n hin.le n
    exact ((R i).prop (hin.trans_le hl)).trans_eq h.symm
  refine ⟨fun i ↦ f i (R i), r, hr, fun i ↦ ⟨?_, hp i (R i)⟩⟩
  intro s hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((lim i (R i)).eventually hs)
  change ∀ᶠ n in atTop, u i (r n) ∈ s
  filter_upwards [eventually_ge_atTop (i+1), eventually_ge_atTop N] with n hn hn'
  obtain ⟨l, hl, h⟩ := sub (i+1) n hn n
  change u i ((R n).val n) ∈ s
  rw [h, succ]
  exact hN _ (hn'.trans hl)

/-- The k-th grid mode in continuum units, with the same cyclic convention as orderedLevel. -/
def gridWave (a : Fin M → ℝ) (k : ℕ) (i : Fin M) :=
  Real.sqrt M * gridBasis a (gridOrder a (Fin.ofNat M k)) i

lemma wave_eigen (a : Fin M → ℝ) (k : ℕ) :
    field (kinetic M) a *ᵥ (fun i ↦ (gridWave a k i : ℂ)) =
      (orderedLevel a k : ℂ) • (fun i ↦ (gridWave a k i : ℂ)) := by
  let l := gridOrder a (Fin.ofNat M k)
  have eq : (fun i ↦ (gridWave a k i : ℂ)) =
      (Real.sqrt M : ℂ) • (fun i ↦ (gridBasis a l i : ℂ)) := by
    funext i
    simp [gridWave, l]
  rw [eq, mulVec_smul, grid_basis_eigen, smul_comm]
  rfl

lemma wave_norm (a : Fin M → ℝ) (k : ℕ) :
    (∑ i, gridWave a k i ^ 2) / M = 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let l := gridOrder a (Fin.ofNat M k)
  have h : ∑ i, gridBasis a l i ^ 2 = 1 := by simpa [sq] using grid_orthogonal a l l
  simp only [gridWave, mul_pow, Real.sq_sqrt hm.le, ← Finset.mul_sum]
  rw [h, mul_one, div_self hm.ne']

variable {v : RingDual} (s : OrbitalData v) {m : ℕ → ℕ} [∀ j, NeZero (m j)]
  {a : ∀ j, Fin (m j) → ℝ}

/-- Orthogonality will follow from the common refinement and the quadrature limit. -/
theorem mode_family (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (a j)) atTop (𝓝 v)) :
    ∃ (f : ℕ → periodicSpace) (r : ℕ → ℕ), StrictMono r ∧ ∀ k,
      Tendsto (fun j ↦ meshLift (gridWave (a (r j)) k)) atTop (𝓝 (f k)) ∧
      ‖JE (f k).val‖ ^ 2 = 1 ∧ ∀ g : periodicSpace,
        orbitalForm v (f k) g = s.E k * inner ℝ (JE (f k).val) (JE g.val) := by
  refine diagonal_limits (fun k j ↦ meshLift (gridWave (a j) k))
    (fun k f ↦ ‖JE f.val‖ ^ 2 = 1 ∧ ∀ g : periodicSpace,
      orbitalForm v f g = s.E k * inner ℝ (JE f.val) (JE g.val)) ?_
  intro k r hr
  let : ∀ j, NeZero ((m ∘ r) j) := fun j ↦ inferInstanceAs (NeZero (m (r j)))
  exact mode_compact (m := m ∘ r) (z := fun j ↦ gridWave (a (r j)) k)
    (v := fun j ↦ a (r j)) (e := fun j ↦ orderedLevel (a (r j)) k)
    (hm.comp hr.tendsto_atTop) (hv.comp hr.tendsto_atTop)
    ((level_limit s hm hv k).comp hr.tendsto_atTop)
    (fun j ↦ wave_eigen _ _) (fun j ↦ wave_norm _ _)

end DFT.Continuum.Torus.Bose
