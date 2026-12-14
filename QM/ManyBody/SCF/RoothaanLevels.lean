/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Polynomial.Projection
import QM.ManyBody.SCF.Roothaan

/-!
# Comparing Roothaan updates at different energy levels

For a triple of updates A → B → C use the energy of the **last** pair (B,C).
At each attained energy minimize the distance from A to C. Comparing consecutive
levels then controls the actual two-step displacement by the variation of the
selected triples.

## Main results

* `roothaan_level_comparison` bounds the energy difference between two triples
  by a product of two distances between projectors.
* `roothaan_displacement_le_level_dist` bounds the actual two-step displacement
  by the distance between minimizing triples at consecutive energies.
* `roothaan_parity_of_polynomial_comparisons` reduces finite length and convergence to two
  polynomial comparisons per coordinate of a uniquely specified selector.
-/

namespace QM.ManyBody

open Matrix Finset Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {M N : ℕ} {γ : ℝ}
local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ
local notation "Triple[" n "]" => Mat[n] × Mat[n] × Mat[n]
variable (h : Mat[M]) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)

private lemma swap_energy (A B : Mat[M]) :
    roothaanPairEnergy h V A B = roothaanPairEnergy h V B A := by
  simp only [roothaanPairEnergy, fockPairing, ← linear_eq_fockMat, Complex.add_re]; ring

private lemma swap_interaction (A B : Mat[M]) :
    fockPairing 0 V A B = fockPairing 0 V B A := by
  simpa [roothaanPairEnergy] using swap_energy 0 V A B

private noncomputable def interactionAt (A : Mat[M]) : Mat[M] →ₗ[ℝ] ℝ where
  toFun := fockPairing 0 V A
  map_add' X Y := by
    simp [fockPairing, mul_add, Finset.sum_add_distrib]
  map_smul' t X := by
    simp only [fockPairing, Matrix.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    simp

private noncomputable def interaction : Mat[M] →L[ℝ] Mat[M] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (interactionAt V A).toContinuousLinearMap
      map_add' := by
        intro A B
        ext X
        change fockPairing 0 V (A + B) X = fockPairing 0 V A X + fockPairing 0 V B X
        rw [swap_interaction V (A + B), swap_interaction V A, swap_interaction V B]
        exact map_add (interactionAt V X) A B
      map_smul' := by
        intro t A
        ext X
        change fockPairing 0 V (t • A) X = t • fockPairing 0 V A X
        rw [swap_interaction V (t • A), swap_interaction V A]
        exact map_smul (interactionAt V X) t A }

private lemma interaction_eq (A B : Mat[M]) :
    interaction V A B = fockPairing h V A B - (∑ i, ∑ j, h i j * B i j).re := by
  change fockPairing 0 V A B = _
  simp [fockPairing, ← linear_eq_fockMat]
  ring

private lemma cost_le (hγ : 0 < γ) {A B C : Mat[M]} (ab : RoothaanStep h V N γ A B)
    (c : C ∈ hfDensitySet M N ∧ C * C = C) :
    roothaanPairEnergy h V A B ≤ roothaanPairEnergy h V A C := by
  have g := roothaan_gap_bound h V ab c.1 c.2
  rw [hsSquare_eq_norm_sq] at g
  exact add_le_add_right (sub_nonneg.mp ((mul_nonneg (half_pos hγ).le (sq_nonneg _)).trans g)) _

set_option backward.isDefEq.respectTransparency false in
/-- Compare the energy of X → Y with that of B → C using an update U → X.
The first comparison replaces Y by C. The second uses that X minimizes at U.
The constant depends only on the two-body interaction. -/
theorem roothaan_level_comparison (hγ : 0 < γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {U X Y B C : Mat[M]},
      RoothaanStep h V N γ U X → RoothaanStep h V N γ X Y →
      B ∈ hfDensitySet M N → B * B = B → RoothaanStep h V N γ B C →
      roothaanPairEnergy h V X Y - roothaanPairEnergy h V B C ≤ L * ‖U - C‖ * ‖X - B‖ := by
  let : NormedAddCommGroup (Mat[M] →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (Mat[M] →L[ℝ] ℝ) := inferInstance
  obtain ⟨L, hl, bound⟩ := (interaction V).bound
  refine ⟨L, hl.le, ?_⟩
  intro U X Y B C ux xy aB iB bc
  have h₁ := cost_le h V hγ xy (bc.projector h V)
  have h₂ := cost_le h V hγ ux ⟨aB, iB⟩
  rw [swap_energy h V X C] at h₁
  rw [swap_energy h V B C]
  calc
    _ ≤ interaction V (C - U) (X - B) := by
      simp only [map_sub, _root_.sub_apply]
      simp only [interaction_eq h V, roothaanPairEnergy] at h₁ h₂ ⊢
      linear_combination h₁ + h₂
    _ ≤ ‖interaction V (C - U) (X - B)‖ := le_abs_self _
    _ ≤ ‖interaction V (C - U)‖ * ‖X - B‖ := (interaction V (C - U)).le_opNorm _
    _ ≤ _ := by
      rw [norm_sub_rev U C]
      exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)

/-! ### Selecting a triple by successive scalar minima -/

open Semialgebraic (minimize successiveMin)

private lemma compact_minimize {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) (hne : S.Nonempty) {f : X → ℝ} (hf : Continuous f) :
    IsCompact (minimize S f) ∧ (minimize S f).Nonempty := by
  obtain ⟨x, hx, hm⟩ := hs.exists_isMinOn hne hf.continuousOn
  have eq : minimize S f = S ∩ {y | f y ≤ f x} := by
    ext y
    exact ⟨fun h => ⟨h.1, h.2 x hx⟩,
      fun h => ⟨h.1, fun z hz => h.2.trans (isMinOn_iff.mp hm z hz)⟩⟩
  rw [eq]
  exact ⟨hs.inter_right (isClosed_le hf continuous_const), x, hx, le_refl (f x)⟩

/-- Triples A → B → C at a given energy of (B,C). -/
def roothaanLevel (N : ℕ) (γ t : ℝ) : Set Triple[M] :=
  {p | p.1 ∈ hfDensitySet M N ∧ p.1 * p.1 = p.1 ∧
    RoothaanStep h V N γ p.1 p.2.1 ∧ RoothaanStep h V N γ p.2.1 p.2.2 ∧
    roothaanPairEnergy h V p.2.1 p.2.2 = t}

private lemma compact_level (N : ℕ) (γ t : ℝ) : IsCompact (roothaanLevel h V N γ t) := by
  have hk : IsCompact (hfDensitySet M N) := compact_hfDensitySet N
  have hs := isClosed_roothaanStep h V N γ
  apply (hk.prod (hk.prod hk)).of_isClosed_subset
  · exact (hk.isClosed.preimage continuous_fst).inter
      ((isClosed_eq (continuous_fst.mul continuous_fst) continuous_fst).inter
        ((hs.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
          ((hs.preimage continuous_snd).inter
            (isClosed_eq ((continuous_roothaanPairEnergy h V).comp continuous_snd)
              continuous_const))))
  · rintro p ⟨ha, _, ab, bc, _⟩
    exact ⟨ha, (ab.projector h V).1, (bc.projector h V).1⟩

/-- Triples minimizing the two-step distance at energy t. -/
noncomputable def roothaanLevelMinima (N : ℕ) (γ t : ℝ) : Set Triple[M] :=
  minimize (roothaanLevel h V N γ t) (fun p => ‖p.1 - p.2.2‖)

theorem roothaanLevelMinima_compact_nonempty {t : ℝ}
    (hne : (roothaanLevel h V N γ t).Nonempty) :
    IsCompact (roothaanLevelMinima h V N γ t) ∧ (roothaanLevelMinima h V N γ t).Nonempty := by
  exact compact_minimize (compact_level h V N γ t) hne (f := fun p => ‖p.1 - p.2.2‖) (by fun_prop)

private lemma successiveMin_spec {X ι : Type*} [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) (l : List ι) {S : Set X} (hs : IsCompact S) (hn : S.Nonempty) :
    (successiveMin f l S).Nonempty ∧ successiveMin f l S ⊆ S ∧
      ∀ x ∈ successiveMin f l S, ∀ y ∈ successiveMin f l S, ∀ i ∈ l, f i x = f i y := by
  induction l generalizing S with
  | nil => exact ⟨hn, Set.Subset.rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨hc, hne⟩ := compact_minimize hs hn (hf i)
    obtain ⟨hne', sub, eq⟩ := ih hc hne
    refine ⟨hne', fun _ hx => (sub hx).1, ?_⟩
    intro x hx y hy j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_antisymm ((sub hx).2 y (sub hy).1) ((sub hy).2 x (sub hx).1)
    · exact eq x hx y hy j hj

/-- Break ties by minimizing each real coordinate of the triple in order. -/
noncomputable def roothaanLevelChoice (N : ℕ) (γ t : ℝ) : Set Triple[M] :=
  successiveMin (fun i => (Module.finBasis ℝ Triple[M]).coord i)
    (List.finRange _) (roothaanLevelMinima h V N γ t)

/-- Every attained energy has a uniquely specified triple. -/
theorem roothaanLevelChoice_spec {t : ℝ} (hne : (roothaanLevel h V N γ t).Nonempty) :
    (∃! B, B ∈ roothaanLevelChoice h V N γ t) ∧
    roothaanLevelChoice h V N γ t ⊆ roothaanLevelMinima h V N γ t := by
  obtain ⟨hc, hn⟩ := roothaanLevelMinima_compact_nonempty h V hne
  let b := Module.finBasis ℝ Triple[M]
  obtain ⟨⟨B, hB⟩, sub, eq⟩ := successiveMin_spec (f := fun i => b.coord i)
    (fun i => (b.coord i).continuous_of_finiteDimensional) (List.finRange _) hc hn
  exact ⟨⟨B, hB, fun A hA => b.ext_elem_iff.mpr fun i => eq A hA B hB i (by simp)⟩, sub⟩

/-! ### Transferring length from the chosen triples to the iteration -/

private lemma displacement_bound {a L d v : ℝ} (ha : 0 < a) (hl : 0 ≤ L) (hv : 0 ≤ v)
    (h : a * d ^ 2 ≤ L * (v + d) * v) : d ≤ max 1 (2 * L / a) * v := by
  rcases le_or_gt d v with small | large
  · exact small.trans (le_mul_of_one_le_left hv (le_max_left ..))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hv)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (hv.trans_lt large)
  calc
    d * a * d = a * d ^ 2 := by ring
    _ ≤ L * (v + d) * v := h
    _ ≤ L * (d + d) * v := by gcongr
    _ = _ := by ring

section Iteration

variable (hγ : 0 < γ) (D : ℕ → Mat[M])
  (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
  (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))

include initial initial_proj step in
private lemma orbit_level (k : ℕ) :
    (D k, D (k + 1), D (k + 2)) ∈
      roothaanLevel h V N γ (roothaanPairEnergy h V (D (k + 1)) (D (k + 2))) := by
  have ha : D k ∈ hfDensitySet M N ∧ D k * D k = D k := by
    cases k with
    | zero => exact ⟨initial, initial_proj⟩
    | succ k => exact (step k).projector h V
  exact ⟨ha.1, ha.2, step k, step (k + 1), rfl⟩

include hγ initial initial_proj step

/-- At consecutive energies choose any two triples minimizing two-step distance.
Their distance controls the actual two-step displacement, with no smallness
assumption on the interaction relative to the gap. -/
theorem roothaan_displacement_le_level_dist :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ p ∈ roothaanLevelMinima h V N γ
      (roothaanPairEnergy h V (D (k + 1)) (D (k + 2))), ∀ q ∈ roothaanLevelMinima h V N γ
      (roothaanPairEnergy h V (D (k + 2)) (D (k + 3))),
      ‖D (k + 1) - D (k + 3)‖ ≤ C * ‖p - q‖ := by
  obtain ⟨L, hl, compare⟩ := roothaan_level_comparison (N := N) h V hγ
  refine ⟨max 1 (2 * L / (γ / 2)), by positivity, ?_⟩
  intro k p hp q hq
  have orbit := orbit_level h V D initial initial_proj step
  have drop := roothaan_descent h V D (fun j => (orbit j).1) (fun j => (orbit j).2.1) step (k + 1)
  rw [hsSquare_eq_norm_sq] at drop
  obtain ⟨⟨_, _, ux, xy, ep⟩, _⟩ := hp
  obtain ⟨⟨_, _, ab, bc, eq⟩, hmin⟩ := hq
  obtain ⟨aB, iB⟩ := ab.projector h V
  have upper := compare ux xy aB iB bc
  rw [ep, eq] at upper
  apply displacement_bound (half_pos hγ) hl (norm_nonneg _)
  apply (drop.trans upper).trans
  have first : ‖p.1 - q.2.2‖ ≤ ‖p - q‖ + ‖D (k + 1) - D (k + 3)‖ := by
    calc
      _ ≤ ‖p.1 - q.1‖ + ‖q.1 - q.2.2‖ := by
        simpa using norm_add_le (p.1 - q.1) (q.1 - q.2.2)
      _ ≤ _ := add_le_add (norm_fst_le (p - q)) (hmin _ (orbit (k + 1)))
  have mid : ‖p.2.1 - q.2.1‖ ≤ ‖p - q‖ :=
    (norm_fst_le (p - q).2).trans (norm_snd_le _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left first hl) mid (norm_nonneg _) (by positivity)

/-- Finite total variation of any choice along the visited energies suffices
for finite length of the two parity subsequences. -/
theorem roothaan_length_of_level_variation (z : ℕ → Triple[M])
    (hz : ∀ k, z k ∈ roothaanLevelMinima h V N γ
      (roothaanPairEnergy h V (D (k + 1)) (D (k + 2))))
    (hv : Summable fun k => ‖z k - z (k + 1)‖) :
    Summable fun k => ‖D k - D (k + 2)‖ := by
  obtain ⟨C, _, bound⟩ :=
    roothaan_displacement_le_level_dist h V hγ D initial initial_proj step
  apply (summable_nat_add_iff 1).mp
  exact (hv.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => bound k _ (hz k) _ (hz (k + 1)))

end Iteration

private lemma summable_decreasing {u : ℕ → ℝ} (hb : BddBelow (Set.range u))
    (hm : ∀ᶠ k in atTop, u (k + 1) ≤ u k) : Summable fun k => u k - u (k + 1) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨K, hK⟩ := eventually_atTop.mp hm
  let v := fun k => u (k + K)
  have mono (k) : v (k + 1) ≤ v k := by
    simpa [v, Nat.add_right_comm] using hK (k + K) (by omega)
  have hs : Summable fun k => v k - v (k + 1) := by
    apply summable_of_sum_range_le (fun k => sub_nonneg.mpr (mono k)) (c := v 0 - b)
    intro k
    rw [sum_range_sub']
    exact sub_le_sub_left (hb (Set.mem_range_self _)) _
  apply (summable_nat_add_iff K).mp
  simpa only [v, Nat.add_right_comm _ 1 K] using hs

private lemma finite_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hc : IsCompact S) {z : ℕ → E} (hz : ∀ k, z k ∈ S)
    (mono : ∀ i, let f := (Module.finBasis ℝ E).coord i
      (∀ᶠ k in atTop, f (z (k + 1)) ≤ f (z k)) ∨
      (∀ᶠ k in atTop, f (z k) ≤ f (z (k + 1)))) :
    Summable fun k => ‖z k - z (k + 1)‖ := by
  let b := Module.finBasis ℝ E
  have bounded (f : E →ₗ[ℝ] ℝ) : BddBelow (Set.range (fun k => f (z k))) :=
    (hc.bddBelow_image f.continuous_of_finiteDimensional.continuousOn).mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨_, hz k, rfl⟩)
  have coord (i) : Summable fun k => b.coord i (z k) - b.coord i (z (k + 1)) := by
    rcases mono i with h | h
    · exact summable_decreasing (bounded _) h
    · have h' := summable_decreasing (bounded (-b.coord i))
        (h.mono fun k hk => neg_le_neg hk)
      simpa [sub_eq_add_neg, add_comm] using h'.neg
  apply summable_norm_iff.mpr
  have hs := summable_sum (s := Finset.univ) (fun i _ => (coord i).smul_const (b i))
  simp only [sub_smul, sum_sub_distrib, Module.Basis.coord_apply, b.sum_repr] at hs
  exact hs

/-- The selected triple at energy t. Unattained energies are assigned zero. -/
noncomputable def roothaanLevelSelector (N : ℕ) (γ t : ℝ) : Triple[M] := by
  classical
  exact if hn : (roothaanLevel h V N γ t).Nonempty then
    (roothaanLevelChoice_spec h V hn).1.exists.choose else 0

theorem roothaanLevelSelector_mem {t : ℝ} (hn : (roothaanLevel h V N γ t).Nonempty) :
    roothaanLevelSelector h V N γ t ∈ roothaanLevelMinima h V N γ t := by
  rw [roothaanLevelSelector, dite_eq_left hn]
  exact (roothaanLevelChoice_spec h V hn).2 (roothaanLevelChoice_spec h V hn).1.exists.choose_spec

private lemma monotone_along_levels {e : ℕ → ℝ} {a : ℝ} (he : Antitone e)
    (low : ∀ k, a ≤ e k) (lim : Tendsto e atTop (𝓝 a)) {f : ℝ → ℝ}
    (hm : ∃ ε > (0 : ℝ), MonotoneOn f (Set.Ioo a (a + ε)) ∨
      AntitoneOn f (Set.Ioo a (a + ε))) :
    (∀ᶠ k in atTop, f (e (k + 1)) ≤ f (e k)) ∨ (∀ᶠ k in atTop, f (e k) ≤ f (e (k + 1))) := by
  by_cases flat : ∃ k, a = e k
  · obtain ⟨k, hk⟩ := flat
    left
    filter_upwards [eventually_ge_atTop k] with n hn
    have eq (m : ℕ) (hm : k ≤ m) : e m = a :=
      le_antisymm ((he hm).trans_eq hk.symm) (low _)
    rw [eq n hn, eq (n + 1) (by omega)]
  obtain ⟨ε, hp, m⟩ := hm
  have above (k) : a < e k := (low k).lt_of_ne (fun h => flat ⟨k, h⟩)
  have near : ∀ᶠ k in atTop, e k ∈ Set.Ioo a (a + ε) ∧ e (k + 1) ∈ Set.Ioo a (a + ε) := by
    filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right a hp)] with k hk
    exact ⟨⟨above _, hk⟩, above _, (he (Nat.le_succ k)).trans_lt hk⟩
  rcases m with m | m
  · exact Or.inl (near.mono fun k h => m h.2 h.1 (he (Nat.le_succ k)))
  · exact Or.inr (near.mono fun k h => m h.2 h.1 (he (Nat.le_succ k)))

/-- It suffices that each scalar coordinate of the fixed level selector is
monotone in either direction just above the limiting energy. The selector
need not be continuous at the limit, and the iteration may reach it exactly. -/
theorem roothaan_parity_of_level_monotonicity (hγ : 0 < γ) (D : ℕ → Mat[M])
    (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    (mono : let a := ⨅ k, roothaanPairEnergy h V (D k) (D (k + 1))
      ∀ i, let f := (Module.finBasis ℝ Triple[M]).coord i ∘ roothaanLevelSelector h V N γ
      ∃ ε > (0 : ℝ), MonotoneOn f (Set.Ioo a (a + ε)) ∨ AntitoneOn f (Set.Ioo a (a + ε))) :
    Summable (fun k => ‖D k - D (k + 2)‖) ∧
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P := by
  let E := fun k => roothaanPairEnergy h V (D k) (D (k + 1))
  let a := ⨅ k, E k
  let z := fun k => roothaanLevelSelector h V N γ (E (k + 1))
  have orbit := orbit_level h V D initial initial_proj step
  have adm (k) := (orbit k).1
  have proj (k) := (orbit k).2.1
  have hz (k) : z k ∈ roothaanLevelMinima h V N γ (E (k + 1)) :=
    roothaanLevelSelector_mem h V ⟨_, orbit k⟩
  have decreasing : Antitone E := antitone_nat_of_succ_le fun k => by
    have drop := roothaan_descent h V D adm proj step k
    rw [hsSquare_eq_norm_sq] at drop
    exact sub_nonneg.mp ((mul_nonneg (half_pos hγ).le (sq_nonneg _)).trans drop)
  obtain ⟨low, lim⟩ := roothaan_pair_energy_limit h V hγ D adm proj step
  have limit : Tendsto (fun k => E (k + 1)) atTop (𝓝 a) :=
    lim.comp (tendsto_add_atTop_nat 1)
  have hc : IsCompact (hfDensitySet M N) := compact_hfDensitySet N
  have mem (k) : z k ∈ hfDensitySet M N ×ˢ hfDensitySet M N ×ˢ hfDensitySet M N := by
    obtain ⟨ha, _, ab, bc, _⟩ := (hz k).1
    exact ⟨ha, (ab.projector h V).1, (bc.projector h V).1⟩
  have hv := finite_variation (hc.prod (hc.prod hc)) mem (fun i =>
    monotone_along_levels (fun _ _ hle => decreasing (Nat.add_le_add_right hle 1))
      (fun k => low (k + 1)) limit (mono i))
  have hs := roothaan_length_of_level_variation h V hγ D initial initial_proj step z hz hv
  have parity (r : ℕ) : ∃ P, Tendsto (fun k : ℕ => D (2 * k + r)) atTop (𝓝 P) := by
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_summable_dist
    have sub := hs.comp_injective (i := fun k : ℕ => 2 * k + r)
      (by intro i j he; dsimp at he; omega)
    simpa only [Function.comp_def, dist_eq_norm,
      show ∀ k, 2 * (k + 1) + r = 2 * k + r + 2 by omega] using sub
  obtain ⟨P, he⟩ := parity 0
  obtain ⟨Q, ho⟩ := parity 1
  exact ⟨hs, P, Q, he, ho, roothaan_steps_of_parity_limits h V D step he ho⟩

/-- It suffices to eliminate quantifiers in the comparisons of each selected
coordinate at two energies. No analytic parametrization of the minimizing set
is needed. The sign tests are independent of the initial projector. -/
theorem roothaan_parity_of_polynomial_comparisons (hγ : 0 < γ) (D : ℕ → Mat[M])
    (initial : D 0 ∈ hfDensitySet M N) (initial_proj : D 0 * D 0 = D 0)
    (step : ∀ k, RoothaanStep h V N γ (D k) (D (k + 1)))
    (tests : ∀ i, let f := (Module.finBasis ℝ Triple[M]).coord i ∘ roothaanLevelSelector h V N γ
      (HasPolynomialSignTest fun x u => f (x - u) ≤ f x) ∧
      (HasPolynomialSignTest fun x u => f x ≤ f (x + u))) :
    Summable (fun k => ‖D k - D (k + 2)‖) ∧
    ∃ P Q, Tendsto (fun k : ℕ => D (2 * k)) atTop (𝓝 P) ∧
      Tendsto (fun k : ℕ => D (2 * k + 1)) atTop (𝓝 Q) ∧
      RoothaanStep h V N γ P Q ∧ RoothaanStep h V N γ Q P :=
  roothaan_parity_of_level_monotonicity h V hγ D initial initial_proj step
    (fun i => exists_monotoneOn_or_antitoneOn_of_polynomial _ (tests i).1 (tests i).2)

end QM.ManyBody
