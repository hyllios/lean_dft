/-
Copyright (c) 2026 Miguel A. L. Marques, Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques, Stefano Pittalis
-/
import DFT.Lattice.Genericity.SquareSectors

/-!
# The plane of the two-fermion square, without a gap

`DFT.Lattice.Genericity.SquareSectors` proves the sector and potential results. This module
uses them to describe densities shared by distinct potentials.

On the plane `v₀ + v₂ = v₁ + v₃` write `δ = v₀ − v₁` and `σ = v₀ − v₃`. A ground state is explicit
in each sector of the hidden involution `Qsq`, with no gap hypothesis: `(0, 2, r − δ, r + δ, 2, 0)`
with `r = √(δ² + 4)` when `σ² ≤ δ²`, and `(r − σ, 2, 0, 0, −2, −(r + σ))` with `r = √(σ² + 4)` when
`δ² ≤ σ²`. These are the states `Ψ_A`, `Ψ_B` of Penz and van Leeuwen (J. Chem. Phys. 155, 244111
(2021), Secs. III C and IV B, Eqs. (45)–(49), Fig. 4; `δ = 2s`, `σ = 2t`), who also show that the
points with `|s| ≥ |t|`, `s ≠ 0` (and symmetrically) are not uniquely v-representable. New here: the
formal proof, the constant potentials not exceptional, the exceptional set and the set of shared
densities not closed, and the direction of `square_wall` fixed. Consequences:

* every non-constant potential of the plane is exceptional (`square_plane_exceptional`), while a
  constant potential is not (`square_const_not_exceptional`): the exceptional set contains the plane
  minus its line of constant potentials;
* the exceptional set of the square is not closed (`square_exceptional_not_closed`), although it
  lies in a closed, nowhere dense, null set (`square_generic_hk_ae`);
* `square_wall_plus`, `square_wall_minus`: which of the two directions of `square_wall_unit`
  (`DFT.Lattice.HK.SquareWall`), `(1, 1, −1, −1)` when
  `(v₀ − v₃)² ≤ (v₀ − v₁)²` and `(1, −1, −1, 1)` when `(v₀ − v₁)² ≤ (v₀ − v₃)²`;
* the densities produced by more than one potential do not form a closed set, for pure states
  (`SharedDens`, `square_sharedDens_not_closed`) and for ensembles (`SharedEnsDens`,
  `square_sharedEnsDens_not_closed`, the non-uv densities of Penz and van Leeuwen for real states):
  the densities of the `Q = +1` state at `(t, 0, 0, t)`, shared with
  `(t, 0, 0, t) + (t/2)(1, 1, −1, −1)`, tend to the uniform density as `t → 0`, and only constant
  potentials produce that one (weak Hohenberg–Kohn, also for ensembles `weak_hk_ens`, and
  `square_const_shared`). By the same example the uniquely v-representable densities are not
  open relative to the ensemble-v-representable ones (`square_uvDens_not_relOpen`);
* complex states give no new ensemble densities for a real Hamiltonian (`ensDensC_eq_ensDens`:
  with `ψ = a + i b`, the parts `a`, `b` are real ground states and `|ψ|² = a² + b²`), so both
  results hold in the setting of Penz and van Leeuwen, complex states and ensembles
  (`square_sharedEnsDensC_not_closed`, `square_uvDensC_not_relOpen`);
* the exact segment: along `(1, 1, −1, −1)` the `Q = +1` state stays a ground state exactly while
  `(v₀ − v₃ + 2ε)² ≤ (v₀ − v₁)²` (`square_segment_plus`; mirror `square_segment_minus`), and
  beyond it stays an eigenvector (`eigen_sq_plus`); for the counterexample
  `(3/4, −3/4, −3/4, 3/4)` this is `|ε| ≤ 3/4`, three times the bound `g/2` of `square_wall_plus`
  (`square_example_segment`).

Also `sq_plane_sos`, `ground_sq_plus`, `ground_sq_minus`, `support_const_of_shared`,
`square_plane_shared`, `square_const_shared`, `isGroundState_smul`, `psiSq` and its lemmas,
`EnsDens`, `dens_mem_ensDens`, `sharedDens_subset_sharedEnsDens`; for complex states `qfC`,
`normSqC`, `IsGroundStateC`, `densC`, `EnsDensC`, `SharedEnsDensC` and the lemmas behind
`ensDensC_eq_ensDens`.
-/

open DFT.Lattice.HK

open QM.Finite

namespace DFT.Lattice.Genericity

open Matrix

/-- A nonzero multiple of a ground state is a ground state. -/
lemma isGroundState_smul {V : Type*} [Fintype V] {M : Matrix V V ℝ} {ψ : V → ℝ}
    (h : IsGroundState M ψ) {a : ℝ} (ha : a ≠ 0) : IsGroundState M (a • ψ) := by
  refine ⟨smul_ne_zero ha h.1, fun φ => ?_⟩
  have h2 := h.2 φ
  have hq : qf M (a • ψ) = a ^ 2 * qf M ψ := by
    simp only [qf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hn : (a • ψ) ⬝ᵥ (a • ψ) = a ^ 2 * (ψ ⬝ᵥ ψ) := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  rw [hq, hn]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]

section sharedDens

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

/-- Densities of normalized ground states of two potentials that differ by more than a constant
(the densities "produced by more than one potential"; real pure states, degenerate ground states
allowed; `SharedEnsDens` is the ensemble version). -/
def SharedDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) : Set (V → ℝ) :=
  {ρ | ∃ (v v' : V → ℝ) (ψ ψ' : C → ℝ), IsGroundState (hamN H0 n v) ψ ∧ ψ ⬝ᵥ ψ = 1 ∧
      IsGroundState (hamN H0 n v') ψ' ∧ ψ' ⬝ᵥ ψ' = 1 ∧ dens n ψ = ρ ∧ dens n ψ' = ρ ∧
      ¬ ∃ k, ∀ i, v i - v' i = k}

end sharedDens

/-- The normalized `Q = +1` state of `ground_sq_plus` along `δ = t`: `(0, 2, r − t, r + t, 2, 0)`
with `r = √(t² + 4)`, divided by its norm `√(16 + 4t²)`. -/
noncomputable def psiSq (t : ℝ) : Fin 6 → ℝ :=
  (1 / Real.sqrt (16 + 4 * t ^ 2)) •
    ![0, 2, Real.sqrt (t ^ 2 + 4) - t, Real.sqrt (t ^ 2 + 4) + t, 2, 0]

lemma psiSq_norm (t : ℝ) : psiSq t ⬝ᵥ psiSq t = 1 := by
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ t ^ 2 + 4 by positivity)
  have hN := Real.sq_sqrt (show (0 : ℝ) ≤ 16 + 4 * t ^ 2 by positivity)
  simp [psiSq, dotProduct, Fin.sum_univ_succ]
  field_simp
  nlinarith [hr, hN]

lemma psiSq_ground {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {t : ℝ} (hδ : v 0 - v 1 = t)
    (hs : (v 0 - v 3) ^ 2 ≤ t ^ 2) : IsGroundState (hamN H0sq occ4 v) (psiSq t) := by
  exact isGroundState_smul (ground_sq_plus hv hδ (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity)) hs) (by positivity)

lemma continuous_dens_psiSq : Continuous fun t => dens occ4 (psiSq t) := by
  unfold dens psiSq
  fun_prop (disch := intro x; positivity)

/-- For `t ≠ 0`, the density of `psiSq t` is produced by `(t, 0, 0, t)` and by
`(t, 0, 0, t) + (t/2)·(1, 1, −1, −1)`. -/
lemma psiSq_mem_sharedDens {t : ℝ} (ht : t ≠ 0) : dens occ4 (psiSq t) ∈ SharedDens H0sq occ4 := by
  refine ⟨![t, 0, 0, t], ![t + t / 2, t / 2, -(t / 2), t - t / 2], psiSq t, psiSq t,
    psiSq_ground (by simp) (by simp) (by simpa using sq_nonneg t), psiSq_norm t,
    psiSq_ground (by simp) (by simp) (by simp), psiSq_norm t, rfl, rfl, ?_⟩
  rintro ⟨k, hk⟩
  have e0 := hk 0
  have e2 := hk 2
  simp at e0 e2
  exact ht (by linarith)

/-- The uniform density `(1/2, 1/2, 1/2, 1/2)` of `psiSq 0` is produced only by constant
potentials: by the weak Hohenberg–Kohn argument, any potential producing it has `psiSq 0`, a
ground state of the uniform square, as a ground state, and `square_const_shared` forces it to be
constant. -/
lemma psiSq_zero_not_mem_sharedDens : dens occ4 (psiSq 0) ∉ SharedDens H0sq occ4 := by
  rintro ⟨v, v', ψ, ψ', hψ, hN, hψ', hN', hd, hd', hnc⟩
  have hχ : IsGroundState (hamN H0sq occ4 fun _ => (0 : ℝ)) (psiSq 0) :=
    psiSq_ground (by simp) (by simp) (by simp)
  obtain ⟨c, hc⟩ := square_const_shared 0 hχ (weak_hk hχ hψ (psiSq_norm 0) hN hd.symm).1
  obtain ⟨c', hc'⟩ := square_const_shared 0 hχ (weak_hk hχ hψ' (psiSq_norm 0) hN' hd'.symm).1
  exact hnc ⟨c' - c, fun i => by linarith [hc i, hc' i]⟩

/-- **The densities produced by more than one potential do not form a closed set** (two fermions
on the square). The densities of `psiSq t`, `t ≠ 0`, are produced by two potentials
(`psiSq_mem_sharedDens`); as `t → 0` they tend to the uniform density, which only constant
potentials produce (`psiSq_zero_not_mem_sharedDens`). -/
theorem square_sharedDens_not_closed : ¬ IsClosed (SharedDens H0sq occ4) := by
  intro hcl
  have hlim : Filter.Tendsto (fun k : ℕ => dens occ4 (psiSq (1 / ((k : ℝ) + 1))))
      Filter.atTop (nhds (dens occ4 (psiSq 0))) :=
    (continuous_dens_psiSq.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact psiSq_zero_not_mem_sharedDens (hcl.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun k => psiSq_mem_sharedDens (by positivity)))

/-- The uniform density: `dens occ4 (psiSq 0) = (1/2, 1/2, 1/2, 1/2)`. -/
lemma dens_psiSq_zero : dens occ4 (psiSq 0) = fun _ => 1 / 2 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  funext i
  fin_cases i <;> simp [dens, psiSq, occ4, Fin.sum_univ_succ, h16, h4] <;> norm_num

section ensDens

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

/-- Densities of ground-state ensembles of `H(v)`: convex combinations of the densities of
finitely many normalized (real) ground states. -/
def EnsDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) (v : V → ℝ) : Set (V → ℝ) :=
  {ρ | ∃ (m : ℕ) (w : Fin m → ℝ) (ψ : Fin m → C → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, IsGroundState (hamN H0 n v) (ψ k) ∧ ψ k ⬝ᵥ ψ k = 1) ∧ ∑ k, w k • dens n (ψ k) = ρ}

/-- Densities of ground-state ensembles of two potentials that differ by more than a constant (the
non-uniquely v-representable densities of Penz and van Leeuwen, for real states). -/
def SharedEnsDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) : Set (V → ℝ) :=
  {ρ | ∃ v v' : V → ℝ, ρ ∈ EnsDens H0 n v ∧ ρ ∈ EnsDens H0 n v' ∧ ¬ ∃ k, ∀ i, v i - v' i = k}

/-- A pure-state density is an ensemble density (one state, weight one). -/
lemma dens_mem_ensDens {H0 : Matrix C C ℝ} {n : V → C → ℝ} {v : V → ℝ} {ψ : C → ℝ}
    (hψ : IsGroundState (hamN H0 n v) ψ) (hN : ψ ⬝ᵥ ψ = 1) : dens n ψ ∈ EnsDens H0 n v :=
  ⟨1, fun _ => 1, fun _ => ψ, fun _ => zero_le_one, by simp, fun _ => ⟨hψ, hN⟩, by simp⟩

lemma sharedDens_subset_sharedEnsDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) :
    SharedDens H0 n ⊆ SharedEnsDens H0 n := by
  rintro ρ ⟨v, v', ψ, ψ', hψ, hN, hψ', hN', rfl, hd', hnc⟩
  exact ⟨v, v', dens_mem_ensDens hψ hN, hd' ▸ dens_mem_ensDens hψ' hN', hnc⟩

/-- **Weak Hohenberg–Kohn for ensembles**: if a normalized ground state `χ` of `H(v)` has the
density of a ground-state ensemble of `H(v')`, then `χ` is a ground state of `H(v')`. -/
theorem weak_hk_ens {H0 : Matrix C C ℝ} {n : V → C → ℝ} {v v' : V → ℝ} {χ : C → ℝ}
    (hχ : IsGroundState (hamN H0 n v) χ) (hNχ : χ ⬝ᵥ χ = 1) (hens : dens n χ ∈ EnsDens H0 n v') :
    IsGroundState (hamN H0 n v') χ := by
  obtain ⟨m, w, ψ, hw, hw1, hψ, hd⟩ := hens
  -- the potential energies of the ensemble are those of χ
  have hpot : ∀ u : V → ℝ, ∑ k, w k * ∑ i, u i * dens n (ψ k) i = ∑ i, u i * dens n χ i := by
    intro u
    rw [← hd]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  -- variational inequalities, state by state
  have ha : ∀ k, qf H0 χ ≤ qf H0 (ψ k) + ∑ i, v i * dens n (ψ k) i - ∑ i, v i * dens n χ i := by
    intro k
    have := hχ.2 (ψ k)
    rw [(hψ k).2, hNχ, mul_one, mul_one, qf_hamN, qf_hamN] at this
    linarith
  have hb : ∀ k, qf H0 (ψ k) + ∑ i, v' i * dens n (ψ k) i ≤ qf H0 χ + ∑ i, v' i * dens n χ i := by
    intro k
    have := (hψ k).1.2 χ
    rw [(hψ k).2, hNχ, mul_one, mul_one, qf_hamN, qf_hamN] at this
    exact this
  -- weighted sums: the inequalities hb are equalities
  have hA : qf H0 χ ≤ ∑ k, w k * qf H0 (ψ k) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => mul_le_mul_of_nonneg_left (ha k) (hw k)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpot,
      ← Finset.sum_mul, hw1, one_mul] at this
    linarith
  have hgap : ∀ k, 0 ≤ (qf H0 χ + ∑ i, v' i * dens n χ i) -
      (qf H0 (ψ k) + ∑ i, v' i * dens n (ψ k) i) := fun k => sub_nonneg.2 (hb k)
  have hsum : ∑ k, w k * ((qf H0 χ + ∑ i, v' i * dens n χ i) -
      (qf H0 (ψ k) + ∑ i, v' i * dens n (ψ k) i)) = 0 := by
    have hle : ∑ k, w k * ((qf H0 χ + ∑ i, v' i * dens n χ i) -
        (qf H0 (ψ k) + ∑ i, v' i * dens n (ψ k) i)) ≤ 0 := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hpot,
        ← Finset.sum_mul, hw1, one_mul]
      linarith
    exact le_antisymm hle (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hgap k))
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, (fun _ => (0 : ℝ)) k < w k :=
    Finset.exists_lt_of_sum_lt (by simp [hw1])
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw k) (hgap k)).1 hsum k
    (Finset.mem_univ k)
  have heq : qf (hamN H0 n v') χ = qf (hamN H0 n v') (ψ k) := by
    rw [qf_hamN, qf_hamN]
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h hk.ne'
    · linarith
  refine ⟨hχ.1, fun φ => ?_⟩
  have := (hψ k).1.2 φ
  rw [(hψ k).2, mul_one] at this
  rw [heq, hNχ, mul_one]
  exact this

/-- The uniform density is not in the ensemble version of the shared densities either. -/
lemma psiSq_zero_not_mem_sharedEnsDens : dens occ4 (psiSq 0) ∉ SharedEnsDens H0sq occ4 := by
  rintro ⟨v, v', hv, hv', hnc⟩
  have hχ : IsGroundState (hamN H0sq occ4 fun _ => (0 : ℝ)) (psiSq 0) :=
    psiSq_ground (by simp) (by simp) (by simp)
  obtain ⟨c, hc⟩ := square_const_shared 0 hχ (weak_hk_ens hχ (psiSq_norm 0) hv)
  obtain ⟨c', hc'⟩ := square_const_shared 0 hχ (weak_hk_ens hχ (psiSq_norm 0) hv')
  exact hnc ⟨c' - c, fun i => by linarith [hc i, hc' i]⟩

/-- **The non-uniquely v-representable densities of Penz and van Leeuwen (ensembles, real states)
do not form a closed set** for two fermions on the square. -/
theorem square_sharedEnsDens_not_closed : ¬ IsClosed (SharedEnsDens H0sq occ4) := by
  intro hcl
  have hlim : Filter.Tendsto (fun k : ℕ => dens occ4 (psiSq (1 / ((k : ℝ) + 1))))
      Filter.atTop (nhds (dens occ4 (psiSq 0))) :=
    (continuous_dens_psiSq.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact psiSq_zero_not_mem_sharedEnsDens (hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall
    fun k => sharedDens_subset_sharedEnsDens _ _ (psiSq_mem_sharedDens (by positivity))))

/-- The uniform density is ensemble-v-representable (at `v = 0`), is produced by no two potentials
that differ by more than a constant, and is a limit of densities that are. -/
theorem square_uv_in_closure_nonuv :
    ((∃ v, dens occ4 (psiSq 0) ∈ EnsDens H0sq occ4 v) ∧
      dens occ4 (psiSq 0) ∉ SharedEnsDens H0sq occ4) ∧
    dens occ4 (psiSq 0) ∈ closure (SharedEnsDens H0sq occ4) := by
  refine ⟨⟨⟨fun _ => 0, dens_mem_ensDens (psiSq_ground (by simp) (by simp) (by simp))
    (psiSq_norm 0)⟩, psiSq_zero_not_mem_sharedEnsDens⟩, ?_⟩
  have hlim : Filter.Tendsto (fun k : ℕ => dens occ4 (psiSq (1 / ((k : ℝ) + 1))))
      Filter.atTop (nhds (dens occ4 (psiSq 0))) :=
    (continuous_dens_psiSq.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall
    fun k => sharedDens_subset_sharedEnsDens _ _ (psiSq_mem_sharedDens (by positivity)))

/-- **The uniquely v-representable densities are not relatively open** (two fermions on the square,
real ensembles): no open `U` cuts out, from the ensemble-v-representable densities, exactly those
produced by a single potential. (Densities satisfy `Σ ρ = 2`, so openness in `ℝ⁴` would be
vacuous; openness relative to a larger density domain containing these sets fails a fortiori.)
So the conjecture of Penz and van Leeuwen (J. Chem. Phys. 155, 244111 (2021)) that the uv
densities form an open set does not hold for this example. -/
theorem square_uvDens_not_relOpen :
    ¬ ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
      U ∩ {ρ | ∃ v, ρ ∈ EnsDens H0sq occ4 v} =
        {ρ | (∃ v, ρ ∈ EnsDens H0sq occ4 v) ∧ ρ ∉ SharedEnsDens H0sq occ4} := by
  rintro ⟨U, hU, hEq⟩
  obtain ⟨⟨hrep, hnot⟩, hcl⟩ := square_uv_in_closure_nonuv
  have h0 : dens occ4 (psiSq 0) ∈ U := by
    have : dens occ4 (psiSq 0) ∈ U ∩ {ρ | ∃ v, ρ ∈ EnsDens H0sq occ4 v} := by
      rw [hEq]; exact ⟨hrep, hnot⟩
    exact this.1
  obtain ⟨ρ, hρU, hρS⟩ := mem_closure_iff.1 hcl U hU h0
  have hrepρ : ∃ v, ρ ∈ EnsDens H0sq occ4 v := by
    obtain ⟨v, v', h, -, -⟩ := hρS; exact ⟨v, h⟩
  have : ρ ∈ U ∩ {ρ | ∃ v, ρ ∈ EnsDens H0sq occ4 v} := ⟨hρU, hrepρ⟩
  rw [hEq] at this
  exact this.2 hρS

end ensDens

section complexEns

variable {C V : Type*} [Fintype C] [Fintype V]

/-- `Re ⟨ψ, M ψ⟩` for a complex vector `ψ`. -/
noncomputable def qfC (M : Matrix C C ℂ) (ψ : C → ℂ) : ℝ := (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- `‖ψ‖²` for a complex vector `ψ`. -/
noncomputable def normSqC (ψ : C → ℂ) : ℝ := ∑ c, Complex.normSq (ψ c)

/-- `ψ` is a ground state of the complex matrix `M`: `ψ ≠ 0` minimises the Rayleigh quotient over
all complex vectors (written without division). Meant for Hermitian `M`; here it is used only for
real symmetric matrices viewed as complex ones. -/
def IsGroundStateC (M : Matrix C C ℂ) (ψ : C → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∀ φ : C → ℂ, qfC M ψ * normSqC φ ≤ qfC M φ * normSqC ψ

/-- Density of a complex state: `ρ_ψ(i) = Σ_c n_i(c) |ψ(c)|²`. -/
noncomputable def densC (n : V → C → ℝ) (ψ : C → ℂ) : V → ℝ :=
  fun i => ∑ c, n i c * Complex.normSq (ψ c)

/-- For a real matrix, `Re ⟨ψ, M ψ⟩` splits into the real and imaginary parts of `ψ`. -/
lemma qfC_map_ofReal (M : Matrix C C ℝ) (ψ : C → ℂ) :
    qfC (M.map ((↑) : ℝ → ℂ)) ψ = qf M (fun c => (ψ c).re) + qf M (fun c => (ψ c).im) := by
  simp only [qfC, qf, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply,
    Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma normSqC_eq (ψ : C → ℂ) :
    normSqC ψ = (fun c => (ψ c).re) ⬝ᵥ (fun c => (ψ c).re) +
      (fun c => (ψ c).im) ⬝ᵥ (fun c => (ψ c).im) := by
  simp only [normSqC, dotProduct, Complex.normSq_apply, ← Finset.sum_add_distrib]

omit [Fintype V] in
lemma densC_eq (n : V → C → ℝ) (ψ : C → ℂ) :
    densC n ψ = dens n (fun c => (ψ c).re) + dens n (fun c => (ψ c).im) := by
  funext i
  simp only [densC, dens, Pi.add_apply, Complex.normSq_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma qfC_ofReal (M : Matrix C C ℝ) (x : C → ℝ) :
    qfC (M.map ((↑) : ℝ → ℂ)) (fun c => (x c : ℂ)) = qf M x := by
  rw [qfC_map_ofReal]; simp [qf]

lemma normSqC_ofReal (x : C → ℝ) : normSqC (fun c => (x c : ℂ)) = x ⬝ᵥ x := by
  rw [normSqC_eq]; simp

omit [Fintype V] in
lemma densC_ofReal (n : V → C → ℝ) (x : C → ℝ) : densC n (fun c => (x c : ℂ)) = dens n x := by
  rw [densC_eq]; funext i; simp [dens]

lemma dotProduct_self_pos {x : C → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun c _ => mul_self_nonneg (x c))
    (fun h => hx (dotProduct_self_eq_zero.1 h.symm))

/-- A real ground state is a ground state over complex vectors too. -/
lemma isGroundStateC_ofReal {M : Matrix C C ℝ} {x : C → ℝ} (h : IsGroundState M x) :
    IsGroundStateC (M.map ((↑) : ℝ → ℂ)) (fun c => (x c : ℂ)) := by
  refine ⟨fun h0 => h.1 (funext fun c => by simpa using congrFun h0 c), fun φ => ?_⟩
  rw [qfC_ofReal, normSqC_ofReal, qfC_map_ofReal, normSqC_eq]
  have ha := h.2 (fun c => (φ c).re)
  have hb := h.2 (fun c => (φ c).im)
  linarith

/-- The real and imaginary parts of a complex ground state of a real matrix, when nonzero, are
real ground states. -/
lemma isGroundState_of_C {M : Matrix C C ℝ} {ψ : C → ℂ}
    (h : IsGroundStateC (M.map ((↑) : ℝ → ℂ)) ψ) {x : C → ℝ}
    (hx : x = (fun c => (ψ c).re) ∨ x = (fun c => (ψ c).im)) (hne : x ≠ 0) :
    IsGroundState M x := by
  set a : C → ℝ := fun c => (ψ c).re with ha_def
  set b : C → ℝ := fun c => (ψ c).im with hb_def
  have hQ : qfC (M.map ((↑) : ℝ → ℂ)) ψ = qf M a + qf M b := qfC_map_ofReal M ψ
  have hN : normSqC ψ = a ⬝ᵥ a + b ⬝ᵥ b := normSqC_eq ψ
  -- minimality against real test vectors
  have hreal : ∀ y : C → ℝ, (qf M a + qf M b) * (y ⬝ᵥ y) ≤ qf M y * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    intro y
    have := h.2 (fun c => (y c : ℂ))
    rwa [qfC_ofReal, normSqC_ofReal, hQ, hN] at this
  have hA := hreal a
  have hB := hreal b
  have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos hne
  have haa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun c _ => mul_self_nonneg (a c)
  have hbb : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun c _ => mul_self_nonneg (b c)
  -- the two inequalities sum to an equality, so each is one
  have hEx : (qf M a + qf M b) * (x ⬝ᵥ x) = qf M x * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    rcases hx with rfl | rfl <;> nlinarith
  have hNpos : 0 < a ⬝ᵥ a + b ⬝ᵥ b := by
    rcases hx with rfl | rfl <;> linarith
  refine ⟨hne, fun φ => ?_⟩
  have hφ := hreal φ
  have key : qf M x * (φ ⬝ᵥ φ) * (a ⬝ᵥ a + b ⬝ᵥ b) ≤
      qf M φ * (x ⬝ᵥ x) * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    have := mul_le_mul_of_nonneg_left hφ hxx.le
    calc qf M x * (φ ⬝ᵥ φ) * (a ⬝ᵥ a + b ⬝ᵥ b)
        = (qf M a + qf M b) * (x ⬝ᵥ x) * (φ ⬝ᵥ φ) := by rw [hEx]; ring
      _ = x ⬝ᵥ x * ((qf M a + qf M b) * (φ ⬝ᵥ φ)) := by ring
      _ ≤ x ⬝ᵥ x * (qf M φ * (a ⬝ᵥ a + b ⬝ᵥ b)) := this
      _ = qf M φ * (x ⬝ᵥ x) * (a ⬝ᵥ a + b ⬝ᵥ b) := by ring
  exact le_of_mul_le_mul_right key hNpos

omit [Fintype V] in
lemma dens_smul (n : V → C → ℝ) (s : ℝ) (x : C → ℝ) : dens n (s • x) = s ^ 2 • dens n x := by
  funext i
  simp only [dens, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

omit [Fintype V] in
/-- A nonzero real ground state, normalized. -/
lemma exists_normalized {M : Matrix C C ℝ} (n : V → C → ℝ) {z : C → ℝ} (hz : IsGroundState M z) :
    ∃ x, IsGroundState M x ∧ x ⬝ᵥ x = 1 ∧ (z ⬝ᵥ z) • dens n x = dens n z := by
  have hpos := dotProduct_self_pos hz.1
  have hs : Real.sqrt (z ⬝ᵥ z) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq := Real.sq_sqrt hpos.le
  refine ⟨(1 / Real.sqrt (z ⬝ᵥ z)) • z, isGroundState_smul hz (by positivity), ?_, ?_⟩
  · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    linarith
  · rw [dens_smul, smul_smul]
    have : z ⬝ᵥ z * (1 / Real.sqrt (z ⬝ᵥ z)) ^ 2 = 1 := by
      rw [div_pow, hsq]; field_simp
    rw [this, one_smul]

omit [Fintype V] in
/-- **A complex ground state of a real Hamiltonian has the density of a real ensemble**: with
`ψ = a + i b`, the parts `a`, `b` are real ground states (when nonzero) and
`|ψ|² = a² + b²`, so `ρ_ψ = ‖a‖² ρ_(a/‖a‖) + ‖b‖² ρ_(b/‖b‖)`. -/
lemma densC_eq_two_real {M : Matrix C C ℝ} (n : V → C → ℝ) {ψ : C → ℂ}
    (h : IsGroundStateC (M.map ((↑) : ℝ → ℂ)) ψ) (hN : normSqC ψ = 1) :
    ∃ (x y : C → ℝ) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ IsGroundState M x ∧ x ⬝ᵥ x = 1 ∧
      IsGroundState M y ∧ y ⬝ᵥ y = 1 ∧ densC n ψ = t • dens n x + (1 - t) • dens n y := by
  set a : C → ℝ := fun c => (ψ c).re with ha_def
  set b : C → ℝ := fun c => (ψ c).im with hb_def
  have hN' : a ⬝ᵥ a + b ⬝ᵥ b = 1 := by rw [← normSqC_eq, hN]
  have haa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun c _ => mul_self_nonneg (a c)
  have hbb : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun c _ => mul_self_nonneg (b c)
  -- some normalized real ground state exists (from whichever part is nonzero)
  obtain ⟨g, hg, hgN⟩ : ∃ g, IsGroundState M g ∧ g ⬝ᵥ g = 1 := by
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by
        rintro hb0; rw [ha0, hb0] at hN'; simp at hN'
      obtain ⟨x, hx, hxN, -⟩ := exists_normalized n (isGroundState_of_C h (Or.inr rfl) hb0)
      exact ⟨x, hx, hxN⟩
    · obtain ⟨x, hx, hxN, -⟩ := exists_normalized n (isGroundState_of_C h (Or.inl rfl) ha0)
      exact ⟨x, hx, hxN⟩
  have part : ∀ z : C → ℝ, (z = a ∨ z = b) →
      ∃ x, IsGroundState M x ∧ x ⬝ᵥ x = 1 ∧ (z ⬝ᵥ z) • dens n x = dens n z := by
    intro z hz
    by_cases hz0 : z = 0
    · refine ⟨g, hg, hgN, ?_⟩
      subst hz0; funext i; simp [dens]
    · exact exists_normalized n (isGroundState_of_C h hz hz0)
  obtain ⟨x, hx, hxN, hxd⟩ := part a (Or.inl rfl)
  obtain ⟨y, hy, hyN, hyd⟩ := part b (Or.inr rfl)
  refine ⟨x, y, a ⬝ᵥ a, haa, by linarith, hx, hxN, hy, hyN, ?_⟩
  rw [densC_eq, show 1 - a ⬝ᵥ a = b ⬝ᵥ b by linarith, hxd, hyd]

variable [DecidableEq C]

/-- Densities of ground-state ensembles of `H(v)` with complex states: convex combinations of the
densities of finitely many normalized complex ground states of `H(v)`, viewed as a complex matrix.
(A ground-state density matrix is such a combination, by its spectral decomposition; Penz and van
Leeuwen 2023, Eq. (2).) -/
def EnsDensC (H0 : Matrix C C ℝ) (n : V → C → ℝ) (v : V → ℝ) : Set (V → ℝ) :=
  {ρ | ∃ (m : ℕ) (w : Fin m → ℝ) (ψ : Fin m → C → ℂ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, IsGroundStateC ((hamN H0 n v).map ((↑) : ℝ → ℂ)) (ψ k) ∧ normSqC (ψ k) = 1) ∧
      ∑ k, w k • densC n (ψ k) = ρ}

/-- Densities of complex ground-state ensembles of two potentials that differ by more than a
constant: the non-uniquely v-representable densities of Penz and van Leeuwen, in their setting
(complex Hilbert space, real `H0`, ensembles). -/
def SharedEnsDensC (H0 : Matrix C C ℝ) (n : V → C → ℝ) : Set (V → ℝ) :=
  {ρ | ∃ v v' : V → ℝ, ρ ∈ EnsDensC H0 n v ∧ ρ ∈ EnsDensC H0 n v' ∧ ¬ ∃ k, ∀ i, v i - v' i = k}

/-- **Complex states give no new ensemble densities** for a real Hamiltonian. -/
theorem ensDensC_eq_ensDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) (v : V → ℝ) :
    EnsDensC H0 n v = EnsDens H0 n v := by
  ext ρ
  constructor
  · rintro ⟨m, w, ψ, hw, hw1, hψ, rfl⟩
    choose x y t ht0 ht1 hx hxN hy hyN hd using fun k => densC_eq_two_real n (hψ k).1 (hψ k).2
    refine ⟨m + m, Fin.append (fun k => w k * t k) (fun k => w k * (1 - t k)), Fin.append x y,
      ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; exact mul_nonneg (hw k) (ht0 k)
      · rw [Fin.append_right]; exact mul_nonneg (hw k) (sub_nonneg.2 (ht1 k))
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
      have hsplit : ∀ k, w k * t k + w k * (1 - t k) = w k := fun k => by ring
      simp only [hsplit, hw1]
    · intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Fin.append_left]; exact ⟨hx k, hxN k⟩
      · rw [Fin.append_right]; exact ⟨hy k, hyN k⟩
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hd k, smul_add, smul_smul, smul_smul, mul_smul, mul_smul]
  · rintro ⟨m, w, ψ, hw, hw1, hψ, rfl⟩
    refine ⟨m, w, fun k c => (ψ k c : ℂ), hw, hw1,
      fun k => ⟨isGroundStateC_ofReal (hψ k).1, by rw [normSqC_ofReal]; exact (hψ k).2⟩, ?_⟩
    simp only [densC_ofReal]

theorem sharedEnsDensC_eq_sharedEnsDens (H0 : Matrix C C ℝ) (n : V → C → ℝ) :
    SharedEnsDensC H0 n = SharedEnsDens H0 n := by
  simp only [SharedEnsDensC, SharedEnsDens, ensDensC_eq_ensDens]

end complexEns

/-- **The closedness statement of Corollary 10 of Penz and van Leeuwen (Phys. Rev. A 108, 032810
(2023)) does not hold, in their setting** (complex states, ensembles): the non-uniquely
v-representable densities of two fermions on the square do not form a closed set. (Closedness is
taken in `ℝ⁴`; since the density domain `P_{4,2}` is closed in `ℝ⁴` and contains the set, this is
the same as closedness in `P_{4,2}`.) This theorem does not concern the measure-zero statement of
that corollary. -/
theorem square_sharedEnsDensC_not_closed : ¬ IsClosed (SharedEnsDensC H0sq occ4) := by
  rw [sharedEnsDensC_eq_sharedEnsDens]
  exact square_sharedEnsDens_not_closed

/-- `square_uvDens_not_relOpen` with complex states. -/
theorem square_uvDensC_not_relOpen :
    ¬ ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧
      U ∩ {ρ | ∃ v, ρ ∈ EnsDensC H0sq occ4 v} =
        {ρ | (∃ v, ρ ∈ EnsDensC H0sq occ4 v) ∧ ρ ∉ SharedEnsDensC H0sq occ4} := by
  simp only [ensDensC_eq_ensDens, sharedEnsDensC_eq_sharedEnsDens]
  exact square_uvDens_not_relOpen

end DFT.Lattice.Genericity
