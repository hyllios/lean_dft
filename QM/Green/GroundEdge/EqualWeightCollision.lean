/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.Diagonal
import QM.Green.GroundEdge.PairPositivity
import QM.Green.Explicit

/-!
# A gapless collision of full equal-weight ground ensembles

Four particles occupy eight modes. Two fields interchange the energies of two pairs
of orbitals. Under either field there are four minimizing determinants. At each mode
the multiset of four transition energies is identical for the two ensembles.

## Main results

* `equalWeight_ground_not_injective` gives two distinct representing fields for the
  same interaction and the same retarded Green matrix at intermediate filling. The pair
  interaction has lower bound 3, and both charge gaps vanish.
-/

namespace QM.Green
open Matrix QM.ManyBody Complex
open scoped ComplexOrder

namespace EqualWeightCollision

private abbrev Site := Fin 8
private abbrev Conf := Finset Site

-- The four groups are {0,1}, {2}, {3,4}, and {5,6,7}.
private def group : Site → Fin 4 := ![0, 0, 1, 2, 2, 3, 3, 3]
private def coupling (i j : Site) : ℤ :=
  if i < j then (![![42,18,3,14], ![18,0,18,12], ![3,18,42,14], ![14,12,14,3]]
    : Fin 4 → Fin 4 → ℤ) (group i) (group j) else 0
private def field (swap : Bool) (i : Site) : ℤ :=
  (if swap then ![-45,-54,-63,-37] else ![-63,-54,-45,-37]) (group i)
private def repulsion (s : Conf) : ℤ := ∑ i ∈ s, ∑ j ∈ s, coupling i j
private def energy (b : Bool) (s : Conf) : ℤ := (∑ i ∈ s, field b i) + repulsion s

private def ground (b : Bool) : Fin 4 → Conf :=
  if b then ![{0,2,3,4}, {1,2,3,4}, {3,5,6,7}, {4,5,6,7}]
  else ![{0,1,2,3}, {0,1,2,4}, {0,5,6,7}, {1,5,6,7}]

private def pole (b : Bool) (k : Fin 4) (i : Site) : ℤ :=
  let s := ground b k
  energy b (insert i s) - energy b (s.erase i)

-- Finite certificates use integer energies and the kernel decision procedure.
set_option maxRecDepth 8192 in
private theorem spectrum_check : ∀ (b : Bool) (s : Conf), -123 ≤ energy b s ∧
    (s.card = 4 → (energy b s = -123 ↔ ∃ k, s = ground b k)) := by decide +kernel

private theorem states_check : ∀ (b : Bool) (k : Fin 4),
    (ground b k).card = 4 ∧ energy b (ground b k) = -123 ∧
    ∀ l, ground b k = ground b l → k = l := by decide +kernel

set_option maxRecDepth 8192 in
private theorem repulsion_check : ∀ s : Conf, s.card = 2 → 3 ≤ repulsion s := by decide +kernel

private theorem poles_check : ∀ i : Site,
    Finset.univ.val.map (fun k => pole false k i) =
    Finset.univ.val.map (fun k => pole true k i) := by decide +kernel

private noncomputable def h (b : Bool) : Matrix Site Site ℂ :=
  diagonal fun i => (field b i : ℂ)
-- Only unordered pairs are summed in the energy. The factor 2 cancels the ½ in twoBody.
private noncomputable def V : Matrix (Site × Site) (Site × Site) ℂ :=
  diagonal fun p => (2 : ℂ) * (coupling p.1 p.2 : ℂ)

private lemma num_diagonal (i : Site) :
    num i = diagonal (fun s : Conf => if i ∈ s then (1 : ℂ) else 0) := by
  apply Matrix.ext_of_mulVec_single
  intro s
  rw [num_mulVec_single, diagonal_mulVec_single]
  by_cases hi : i ∈ s <;> simp [hi]

private lemma pair_term (i j : Site) :
    (coupling i j : ℂ) • (cre i * cre j * ann j * ann i) =
      (coupling i j : ℂ) • (num i * num j) := by
  by_cases hij : i = j
  · subst j; simp [coupling]
  · have hc : num j * ann i = ann i * num j := by
      rw [num_mul_ann, ite_eq_right (Ne.symm hij), sub_zero]
    have pq : num i * num j = cre i * cre j * ann j * ann i := by
      calc
        _ = cre i * (ann i * num j) := mul_assoc (cre i) (ann i) (num j)
        _ = cre i * (num j * ann i) := by rw [hc]
        _ = _ := by simp only [num, mul_assoc]
    rw [pq]

private lemma interaction_diag : twoBody V = diagonal fun s => (repulsion s : ℂ) := by
  have split : twoBody V =
      ∑ i, ∑ j, (coupling i j : ℂ) • (num i * num j) := by
    rw [twoBody, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [V, smul_smul, pair_term]
    · intro l _ hl; simp [V, Ne.symm hl]
    · simp
    · intro k _ hk; simp [V, Ne.symm hk]
    · simp
  rw [split]
  ext s t
  simp only [Matrix.sum_apply, Matrix.smul_apply, num_diagonal, diagonal_mul_diagonal,
    diagonal_apply, smul_eq_mul]
  by_cases eq : s = t
  · subst t
    simp [repulsion, mul_ite, Finset.sum_ite_mem]
  · simp [eq]

private lemma ham_diag (b : Bool) : ham (h b) V = diagonal fun s => (energy b s : ℂ) := by
  rw [ham, interaction_diag]
  ext s t
  simp only [Matrix.add_apply, oneBody, h, diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    show ∀ i : Site, cre i * ann i = num i from fun _ => rfl,
    Matrix.sum_apply, Matrix.smul_apply, num_diagonal, diagonal_apply, smul_eq_mul]
  by_cases eq : s = t
  · subst t; simp [energy, mul_ite]
  · simp [eq]

private lemma hermitian (b : Bool) : (ham (h b) V).IsHermitian := by
  rw [ham_diag, isHermitian_diagonal_iff]
  intro s; simp [IsSelfAdjoint]

private lemma diagonal_eigen (d : Conf → ℤ) (s : Conf) :
    toFockCLM (diagonal fun t => (d t : ℂ)) (detKet s) = (d s : ℂ) • detKet s := by
  change toFockCLM _ (WithLp.toLp 2 (Pi.single s 1)) = _
  rw [toEuclideanCLM_toLp, diagonal_mulVec_single]
  ext t
  by_cases eq : t = s <;> simp [detKet, EuclideanSpace.single, eq]

private lemma eigen (b : Bool) (s : Conf) :
    toFockCLM (ham (h b) V) (detKet s) = (energy b s : ℂ) • detKet s := by
  rw [ham_diag]; exact diagonal_eigen _ _

private noncomputable abbrev basis := EuclideanSpace.basisFun Conf ℂ
private noncomputable abbrev states (b : Bool) (k : Fin 4) := detKet (ground b k)

private lemma lower (d : Conf → ℤ) (m : ℤ) (bound : ∀ s, m ≤ d s) (Φ : Fock 8)
    (hn : ‖Φ‖ = 1) :
    (m : ℝ) ≤ (inner ℂ Φ (toFockCLM (diagonal fun s => (d s : ℂ)) Φ)).re := by
  apply le_re_inner_of_decomp (v := fun s => basis s) (E := fun s => (d s : ℝ))
      basis.orthonormal _ _ (basis.sum_repr' Φ).symm hn
  · intro s
    simpa only [basis, EuclideanSpace.basisFun_apply, Complex.ofReal_intCast] using
      diagonal_eigen d s
  · intro s; exact_mod_cast bound s

private lemma strict_pairs (Φ : Fock 8) (hn : IsNState 2 Φ) :
    3 ≤ (expectL Φ (twoBody V)).re := by
  let d (s : Conf) : ℤ := if s.card = 2 then repulsion s else 3
  have act : toFockCLM (twoBody V) Φ = toFockCLM (diagonal fun s => (d s : ℂ)) Φ := by
    ext s
    simp only [interaction_diag, ofLp_toEuclideanCLM, mulVec_diagonal]
    by_cases hc : s.card = 2
    · simp [d, hc]
    · simp [isNState_apply_eq_zero hn hc]
  change 3 ≤ (inner ℂ Φ (toFockCLM (twoBody V) Φ)).re
  rw [act]
  apply le_trans (b := ((3 : ℤ) : ℝ)) (by norm_num)
  apply lower _ _ _ _ hn.1
  intro s
  dsimp [d]
  split_ifs with hc
  · exact repulsion_check s hc
  · rfl

private lemma ground_of_energy (b : Bool) (s : Conf) (he : energy b s = -123) :
    IsNGround (ham (h b) V) s.card (detKet s) (-123) := by
  refine ⟨isNState_single s, ?_, fun Φ hn => ?_⟩
  · simpa only [he, Int.cast_neg, Int.cast_ofNat, Complex.ofReal_neg, Complex.ofReal_ofNat]
      using eigen b s
  · rw [ham_diag]
    exact_mod_cast lower (energy b) (-123) (fun t => (spectrum_check b t).1) Φ hn.1

private lemma full_ground (b : Bool) (k : Fin 4) :
    IsNGround (ham (h b) V) 4 (states b k) (-123) := by
  simpa only [(states_check b k).1] using ground_of_energy b _ (states_check b k).2.1

private lemma sector_minima (b : Bool) (n : ℕ) (hn : n ∈ Finset.Icc 3 5) :
    ∃ Φ, IsNGround (ham (h b) V) n Φ (-123) := by
  have make (s : Conf) (hc : s.card = n) (he : energy b s = -123) :
      ∃ Φ, IsNGround (ham (h b) V) n Φ (-123) :=
    ⟨detKet s, hc ▸ ground_of_energy b s he⟩
  obtain ⟨h3, h5⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact make {0,2,3} (by decide) ((by decide +kernel : ∀ c, energy c {0,2,3} = -123) b)
  · exact ⟨_, full_ground b 0⟩
  · exact make {0,3,5,6,7} (by decide) ((by decide +kernel : ∀ c, energy c {0,3,5,6,7} = -123) b)

private lemma ground_span (b : Bool) (Φ : Fock 8)
    (hg : IsNGround (ham (h b) V) 4 Φ (-123)) :
    Φ ∈ Submodule.span ℂ (Set.range (states b)) := by
  rw [← basis.sum_repr' Φ]
  apply Submodule.sum_mem
  intro s _
  by_cases hs : ∃ k, s = ground b k
  · obtain ⟨k, rfl⟩ := hs
    rw [show basis (ground b k) = states b k from EuclideanSpace.basisFun_apply Conf ℂ _]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have zero : Φ s = 0 := by
      by_cases hn : s.card = 4
      · have ne : energy b s ≠ -123 := fun eq => hs (((spectrum_check b s).2 hn).mp eq)
        have eq := congrArg (fun v : Fock 8 => v s) hg.2.1
        simp only [ham_diag, ofLp_toEuclideanCLM, mulVec_diagonal, PiLp.smul_apply,
          smul_eq_mul] at eq
        apply (mul_eq_zero.mp (show ((energy b s : ℂ) - (-123 : ℂ)) * Φ s = 0 by
          rw [sub_mul, eq]; norm_num)).resolve_left
        exact sub_ne_zero.mpr (by exact_mod_cast ne)
      · exact isNState_apply_eq_zero hg.1 hn
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, zero]

private lemma ensemble (b : Bool) :
    IsVRepGreenEqBy V 4 (h b) (greenEns (ham (h b) V) (fun _ : Fin 4 => (4 : ℝ)⁻¹) (states b)) := by
  refine ⟨?_, 4, states b, -123, by decide, ?_, full_ground b, ground_span b, fun _ _ => rfl⟩
  · rw [h, isHermitian_diagonal_iff]
    intro i; simp [IsSelfAdjoint]
  · simpa only [Function.comp_def, basis, EuclideanSpace.basisFun_apply, states, detKet] using
      basis.orthonormal.comp (ground b) (fun k l hkl => (states_check b k).2.2 l hkl)

private lemma same_green (z : ℂ) (hz : 0 < z.im) :
    greenEns (ham (h false) V) (fun _ : Fin 4 => (4 : ℝ)⁻¹) (states false) z =
    greenEns (ham (h true) V) (fun _ : Fin 4 => (4 : ℝ)⁻¹) (states true) z := by
  have one (b : Bool) (k : Fin 4) : greenMat (ham (h b) V) (states b k) z =
      diagonal fun i => (z - (pole b k i : ℂ))⁻¹ := by
    simpa [pole] using greenMat_detKet_diagonal (fun s => (energy b s : ℝ))
      (hermitian b) (fun s => by simpa using eigen b s) (ground b k) hz
  ext i j
  simp only [greenEns, Matrix.sum_apply, Matrix.smul_apply, one, diagonal_apply, smul_eq_mul]
  by_cases eq : i = j
  · subst j
    simp only [ite_true, ← Finset.mul_sum]
    congr 1
    have eq := congrArg (fun m : Multiset ℤ => (m.map (fun x : ℤ => (z - (x : ℂ))⁻¹)).sum)
      (poles_check i)
    simpa only [Multiset.map_map, Finset.sum_map_val, Function.comp_apply] using eq
  · simp [eq]

end EqualWeightCollision

open EqualWeightCollision in
/-- At four particles in eight modes, distinct fields give the same equal-weight Green
matrix for the entire ground space. The interaction costs at least 3 on every normalized
two-particle state. For both fields the three-, four- and five-particle minima are all −123. -/
theorem equalWeight_ground_not_injective :
    ∃ (V : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
      (a b : Matrix (Fin 8) (Fin 8) ℂ) (G : ℂ → Matrix (Fin 8) (Fin 8) ℂ),
      V.PosSemidef ∧ PositiveOnPairs V ∧ (∀ Φ, IsNState 2 Φ → 3 ≤ (expectL Φ (twoBody V)).re) ∧
      (∀ n ∈ Finset.Icc 3 5, (∃ Φ, IsNGround (ham a V) n Φ (-123)) ∧
        (∃ Φ, IsNGround (ham b V) n Φ (-123))) ∧ a ≠ b ∧
        IsVRepGreenEqBy V 4 a G ∧ IsVRepGreenEqBy V 4 b G := by
  let G := greenEns (ham (h false) V) (fun _ : Fin 4 => (4 : ℝ)⁻¹) (states false)
  refine ⟨V, h false, h true, G, ?_, ?_, strict_pairs,
    fun n hn => ⟨sector_minima false n hn, sector_minima true n hn⟩, ?_, ensemble false, ?_⟩
  · rw [V, posSemidef_diagonal_iff]
    intro p
    have nonneg : ∀ i j : Site, 0 ≤ coupling i j := by decide +kernel
    exact mul_nonneg (by norm_num) (by exact_mod_cast nonneg p.1 p.2)
  · exact fun Φ hn => le_trans (by norm_num) (strict_pairs Φ hn)
  · intro eq
    have := congrArg (fun A : Matrix Site Site ℂ => A 0 0) eq
    norm_num [h, field, group] at this
  · obtain ⟨hh, n, Ψ, E, hn, ho, hg, hall, hG⟩ := ensemble true
    exact ⟨hh, n, Ψ, E, hn, ho, hg, hall, fun z hz => (same_green z hz).trans (hG z hz)⟩

end QM.Green
