/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.ZhislinTrial

/-!
# Zhislin's binding inequality (H6)

`QM.Schrodinger.HVZ.ZhislinTrial` constructs the trial functions and bounds their energies.
This module applies those estimates to Schwartz approximants of a ground state.

Stage H6 of `docs/proposals/hvz-ground-state-2026-12.md`, no symmetry constraint. If the
`n`-electron molecule has a ground state (a minimiser of the quadratic form) and `Σ_k Z_k > n`, then
`E_{n+1} < E_n` (`molEnergy_succ_lt_of_minimizer`).

The trial function is `g_L(x_0) Φ(x_1, …, x_n)` with `Φ` a Schwartz approximant of the ground state
and `g_L` a bump on the annulus `L ≤ |r| ≤ 2L` (`tensorS`). The far electron sees the net charge
`Σ_k Z_k - n > 0` at distance `~L` and gains `-c/L`, while its kinetic energy is `O(1/L²)`. The
repulsion from the part of `Φ` near the far electron is bounded through Hardy's inequality by
`O(L²)` times the tail mass of `Φ`, which is small.

## Main results

* `tensorS`: the Schwartz function `x ↦ g(x_i) φ(x_{≠ i})`, and its kinetic density
  (`sum_norm_dB_tensorS_sq`).
* `molEnergy_succ_lt_of_minimizer`: **Zhislin's binding inequality**, given an `n`-electron ground
  state.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Schwartz approximants of a ground state -/

section Approx

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

private lemma norm_sq_eq_integral' {d : ℕ} (h : SpaceDHilbertSpace d) :
    ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  have h1 := inner_eq_integral_conj_mul h h
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : (fun x => (starRingEnd ℂ) (h x) * h x) = fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective (by push_cast; exact h1)

/-- **Schwartz approximants.** Every element of the domain of the closure is approximated by
Schwartz functions in norm and in the value of the quadratic form. -/
lemma exists_schwartz_approx (N : ℕ) (ψ : (molecule N R Z).hamiltonianOperator.closure.domain)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(Space (N * 3), ℂ), ‖schwartzIncl volume f - (ψ : SpaceDHilbertSpace (N * 3))‖ < ε ∧
      |kinForm f + potForm (molecule N R Z).potential f -
        (inner ℂ (ψ : SpaceDHilbertSpace (N * 3))
          ((molecule N R Z).hamiltonianOperator.closure ψ)).re| < ε := by
  have hQ := molecule_potential R Z N
  have hcl : (molecule N R Z).hamiltonianOperator.IsClosable :=
    ((molecule N R Z).coulombSumHamiltonian_isEssentiallySelfAdjoint _ hQ).isClosable
  have hmem : ((ψ : SpaceDHilbertSpace (N * 3)), (molecule N R Z).hamiltonianOperator.closure ψ) ∈
      (molecule N R Z).hamiltonianOperator.closure.graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨ψ, rfl, rfl⟩
  obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_closure_iff hcl).mp hmem
  have hform : Tendsto (fun k => (inner ℂ (u k : SpaceDHilbertSpace (N * 3))
      ((molecule N R Z).hamiltonianOperator (u k))).re) atTop
      (𝓝 (inner ℂ (ψ : SpaceDHilbertSpace (N * 3))
        ((molecule N R Z).hamiltonianOperator.closure ψ)).re) :=
    (Complex.continuous_re.tendsto _).comp (hu1.inner hu2)
  have hd : Tendsto (fun k => ‖(u k : SpaceDHilbertSpace (N * 3)) -
      (ψ : SpaceDHilbertSpace (N * 3))‖) atTop (𝓝 0) := by
    have := (hu1.sub_const (ψ : SpaceDHilbertSpace (N * 3))).norm
    simpa using this
  obtain ⟨k, hk1, hk2⟩ := ((hd.eventually (gt_mem_nhds hε)).and
    ((Metric.tendsto_nhds.mp hform) ε hε)).exists
  have hdom : (u k : SpaceDHilbertSpace (N * 3)) ∈
      (kineticOperator (Q := molecule N R Z)).domain := (u k).2.1
  rw [kineticOperator_domain] at hdom
  obtain ⟨f, hf⟩ := hdom
  have hf' : (schwartzIncl volume f : SpaceDHilbertSpace (N * 3)) =
      (u k : SpaceDHilbertSpace (N * 3)) := hf
  have hfu : (molecule N R Z).schwartzDom _ hQ f = u k := Subtype.ext hf
  refine ⟨f, by rw [hf']; exact hk1, ?_⟩
  rw [← (molecule N R Z).form_schwartz _ (molecule_m R Z N) hQ f, hfu, hf']
  rw [Real.dist_eq] at hk2
  exact hk2

/-- Tails of an `L²` function vanish. -/
lemma tendsto_tail {N : ℕ} (ψ : SpaceDHilbertSpace (N * 3)) (η : ℝ) (hη : 0 < η) (j : Fin N) :
    Tendsto (fun L : ℝ => ∫ z, if η * L < ‖pos j z‖ then ‖ψ z‖ ^ 2 else 0) atTop (𝓝 0) := by
  have hi : Integrable fun z => ‖ψ z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp ψ).aestronglyMeasurable).mp (Lp.memLp ψ)
  have hmeas : ∀ L : ℝ, AEStronglyMeasurable
      (fun z => if η * L < ‖pos j z‖ then ‖ψ z‖ ^ 2 else 0) volume := fun L =>
    (hi.aestronglyMeasurable.indicator (measurableSet_lt (measurable_const (a := η * L))
      ((contDiff_pos j).continuous.norm.measurable))).congr
      (ae_of_all _ fun z => by simp [Set.indicator_apply])
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun (L : ℝ) z => if η * L < ‖pos j z‖ then ‖ψ z‖ ^ 2 else 0) (f := fun _ => (0 : ℝ))
    (fun z => ‖ψ z‖ ^ 2) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun L => ae_of_all _ fun z => by split_ifs <;> simp) hi
    (ae_of_all _ fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (‖pos j z‖ / η)] with L hL
      rw [div_lt_iff₀ hη] at hL
      rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith)])
  simpa using h

/-- **Tails of approximants**: `∫_S |φ|² ≤ 2 ∫_S |ψ|² + 2 ‖φ - ψ‖²`. -/
lemma tail_le {N : ℕ} (f : 𝓢(Space (N * 3), ℂ)) (ψ : SpaceDHilbertSpace (N * 3))
    (S : Set (Space (N * 3))) (hS : MeasurableSet S) :
    ∫ z, S.indicator (fun z => ‖f z‖ ^ 2) z ≤
      2 * (∫ z, S.indicator (fun z => ‖ψ z‖ ^ 2) z) +
        2 * ‖schwartzIncl volume f - ψ‖ ^ 2 := by
  have hψ : Integrable fun z => ‖ψ z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp ψ).aestronglyMeasurable).mp (Lp.memLp ψ)
  set w := schwartzIncl volume f - ψ
  have hw : Integrable fun z => ‖w z‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
  have hae : ∀ᵐ z, (f z : ℂ) = ψ z + w z := by
    filter_upwards [Lp.coeFn_sub (schwartzIncl volume f) ψ, schwartzIncl_coe_ae f] with z h1 h2
    simp only [w, h1, Pi.sub_apply, h2]; ring
  rw [norm_sq_eq_integral' w, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hψ.indicator hS).const_mul 2) (hw.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
    (((hψ.indicator hS).const_mul 2).add (hw.const_mul 2)) ?_
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · filter_upwards [hae] with z hz
    have hpt : ‖f z‖ ^ 2 ≤ 2 * ‖ψ z‖ ^ 2 + 2 * ‖w z‖ ^ 2 := by
      rw [hz]
      have := norm_add_le (ψ z) (w z)
      nlinarith [norm_nonneg (ψ z), norm_nonneg (w z), norm_nonneg (ψ z + w z),
        sq_nonneg (‖ψ z‖ - ‖w z‖)]
    by_cases h : z ∈ S
    · simp only [Set.indicator_of_mem h]; exact hpt
    · simp only [Set.indicator_of_notMem h, mul_zero, zero_add]; positivity

end Approx

/-! ### Zhislin's binding inequality -/

/-- The arithmetic of the binding estimate, after scaling `A = L³ A₁`, `D = L D₁`, `t = 1/L`. -/
lemma binding_arith {E qn B Ab Db c K L T ε : ℝ} (hAb : 0 < Ab) (hDb : 0 ≤ Db) (hc : 0 < c)
    (hL : 1 ≤ L) (hq : qn < E + ε) (hB1 : |B - 1| ≤ 3 * ε)
    (hB2 : 1 / 2 ≤ B) (hLK : 16 * (Db / (2 * Ab) + K) / c ≤ L)
    (hT : T ≤ c * Ab / (32 * (Ab + Db))) (hε : ε * (1 + 3 * |E|) ≤ c / (32 * L)) :
    L ^ 3 * Ab * qn + 1 / 2 * (L * Db) * B + (-c / (4 * L) + K / L ^ 2) * (L ^ 3 * Ab * B) +
      (1 / L * (L ^ 3 * Ab) + 1 / (1 / L) * (L * Db)) * T < E * (L ^ 3 * Ab * B) := by
  have hL0 : 0 < L := by linarith
  have hX : 0 < L ^ 3 * Ab := by positivity
  have hdecomp : L ^ 3 * Ab * qn + 1 / 2 * (L * Db) * B + (-c / (4 * L) + K / L ^ 2) *
      (L ^ 3 * Ab * B) + (1 / L * (L ^ 3 * Ab) + 1 / (1 / L) * (L * Db)) * T =
      (L ^ 3 * Ab) * (qn + B * ((Db / (2 * Ab) + K) / L ^ 2) - B * (c / (4 * L)) +
        (Ab + Db) * T / (Ab * L)) := by
    field_simp; ring
  rw [hdecomp, show E * (L ^ 3 * Ab * B) = (L ^ 3 * Ab) * (E * B) by ring]
  refine mul_lt_mul_of_pos_left ?_ hX
  set u := c / L with hu
  have hu0 : 0 < u := by positivity
  have h1 : (Db / (2 * Ab) + K) / L ^ 2 ≤ u / 16 := by
    have : Db / (2 * Ab) + K ≤ c * L / 16 := by
      rw [div_le_iff₀ hc] at hLK; linarith
    rw [div_le_iff₀ (by positivity), hu]
    calc Db / (2 * Ab) + K ≤ c * L / 16 := this
      _ = c / L / 16 * L ^ 2 := by field_simp
  have h2 : (Ab + Db) * T / (Ab * L) ≤ u / 32 := by
    have hAD : 0 < Ab + Db := by linarith
    have : (Ab + Db) * T ≤ c * Ab / 32 := by
      have := mul_le_mul_of_nonneg_left hT hAD.le
      calc (Ab + Db) * T ≤ (Ab + Db) * (c * Ab / (32 * (Ab + Db))) := this
        _ = c * Ab / 32 := by field_simp
    rw [div_le_iff₀ (by positivity), hu]
    calc (Ab + Db) * T ≤ c * Ab / 32 := this
      _ = c / L / 32 * (Ab * L) := by field_simp
  have h3 : c / (4 * L) = u / 4 := by rw [hu]; field_simp
  have h4 : c / (32 * L) = u / 32 := by rw [hu]; field_simp
  have hB0 : 0 ≤ B := by linarith
  have hBu : B * ((Db / (2 * Ab) + K) / L ^ 2) ≤ B * (u / 16) :=
    mul_le_mul_of_nonneg_left h1 hB0
  have hBu2 : 1 / 2 * u ≤ B * u := mul_le_mul_of_nonneg_right hB2 hu0.le
  have hEB : E - |E| * (3 * ε) ≤ E * B := by
    have h := neg_abs_le (E * (B - 1))
    rw [abs_mul] at h
    have := mul_le_mul_of_nonneg_left hB1 (abs_nonneg E)
    have e : E * B = E + E * (B - 1) := by ring
    linarith
  have e1 : B * (u / 16) = B * u / 16 := by ring
  have e2 : B * (u / 4) = B * u / 4 := by ring
  have e3 : ε * (1 + 3 * |E|) = ε + |E| * (3 * ε) := by ring
  rw [h4] at hε
  rw [h3]
  linarith

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- **Zhislin's binding inequality** (H6, no symmetry), given a ground state: if the `n`-electron
molecule has a minimiser of its quadratic form and `Σ_k Z_k > n`, then `E_{n+1} < E_n`. -/
theorem molEnergy_succ_lt_of_minimizer (hZ : (n : ℝ) < ∑ k, Z k)
    (hmin : ∃ ψ : (molecule n R Z).hamiltonianOperator.closure.domain,
      ‖(ψ : SpaceDHilbertSpace (n * 3))‖ = 1 ∧
      (inner ℂ (ψ : SpaceDHilbertSpace (n * 3))
        ((molecule n R Z).hamiltonianOperator.closure ψ)).re = molEnergy n R Z) :
    molEnergy (n + 1) R Z < molEnergy n R Z := by
  obtain ⟨ψ, hψ1, hψE⟩ := hmin
  set E := molEnergy n R Z
  set c := netCharge Z n
  have hc : 0 < c := by simp only [c, netCharge]; linarith
  set η := nearFrac Z n
  have hη : 0 < η := nearFrac_pos hc
  set Ab := ∫ r, ‖bump1 r‖ ^ 2
  have hAb : 0 < Ab := integral_norm_bump1_sq_pos
  set Db := ∫ r, gradSqR bump1 r
  have hDb : 0 ≤ Db := integral_nonneg fun r => Finset.sum_nonneg fun α _ => by positivity
  set KN := 2 * ∑ k, |Z k| * ‖R k‖
  set τ₀ := c * Ab / (32 * (Ab + Db))
  have hAD : 0 < Ab + Db := by linarith
  have hτ₀ : 0 < τ₀ := by positivity
  set Tψ : ℝ → ℝ := fun L => ∑ j, ∫ z, if η * L < ‖pos j z‖ then
    ‖(ψ : SpaceDHilbertSpace (n * 3)) z‖ ^ 2 else 0
  have hTψ : Tendsto Tψ atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n))
      fun j _ => tendsto_tail (ψ : SpaceDHilbertSpace (n * 3)) η hη j
    simpa using this
  obtain ⟨L, hL1, hLρ, hLK, hLT⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (2 * ∑ k, ‖R k‖)).and ((eventually_ge_atTop (16 * (Db / (2 * Ab) + KN)
      / c)).and (hTψ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < τ₀ / 4)))))).exists
  have hL0 : 0 < L := by linarith
  have hρ : ∀ k, ‖R k‖ ≤ L / 2 := fun k => by
    have := Finset.single_le_sum (f := fun k => ‖R k‖) (fun k _ => norm_nonneg _)
      (Finset.mem_univ k)
    linarith
  -- the approximation tolerance
  set ε := min (1 / 8) (min (c / (32 * L * (1 + 3 * |E|))) (τ₀ / (4 * (n + 1))))
  have hε0 : 0 < ε := by
    have : 0 < 1 + 3 * |E| := by positivity
    have : (0 : ℝ) < n + 1 := by positivity
    simp only [ε]; positivity
  have hε8 : ε ≤ 1 / 8 := min_le_left _ _
  have hεc : ε * (1 + 3 * |E|) ≤ c / (32 * L) := by
    have h : ε ≤ c / (32 * L * (1 + 3 * |E|)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < 1 + 3 * |E| := by positivity
    calc ε * (1 + 3 * |E|) ≤ c / (32 * L * (1 + 3 * |E|)) * (1 + 3 * |E|) :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = c / (32 * L) := by field_simp
  have hετ : ε ≤ τ₀ / (4 * (n + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ, hφψ, hφq⟩ := exists_schwartz_approx R Z n ψ hε0
  rw [hψE] at hφq
  -- the norm of the approximant
  set B := ∫ z, ‖φ z‖ ^ 2
  have hB : B = ‖schwartzIncl volume φ‖ ^ 2 := (norm_schwartzIncl_sq φ).symm
  have hnorm : |‖schwartzIncl volume φ‖ - 1| < ε := by
    rw [← hψ1]
    exact (abs_norm_sub_norm_le _ _).trans_lt hφψ
  have hB1 : |B - 1| ≤ 3 * ε := by
    rw [hB]
    set a := ‖schwartzIncl volume φ‖
    have h1 : a - 1 < ε := (abs_lt.mp hnorm).2
    have h2 : -ε < a - 1 := (abs_lt.mp hnorm).1
    rw [abs_le]
    constructor <;> nlinarith
  have hB2 : 1 / 2 ≤ B := by
    rw [hB]
    have h2 : -ε < ‖schwartzIncl volume φ‖ - 1 := (abs_lt.mp hnorm).1
    nlinarith
  -- the tails of the approximant
  have htail : ∑ j, tailMass Z n L φ j ≤ τ₀ := by
    have hj : ∀ j, tailMass Z n L φ j ≤ 2 * (∫ z, if η * L < ‖pos j z‖ then
        ‖(ψ : SpaceDHilbertSpace (n * 3)) z‖ ^ 2 else 0) + 2 * ε ^ 2 := fun j => by
      have hS : MeasurableSet {z : Space (n * 3) | η * L < ‖pos j z‖} :=
        measurableSet_lt measurable_const (contDiff_pos j).continuous.norm.measurable
      have h := tail_le φ (ψ : SpaceDHilbertSpace (n * 3)) _ hS
      simp only [Set.indicator_apply, Set.mem_ofPred_eq] at h
      have hsq : ‖schwartzIncl volume φ - (ψ : SpaceDHilbertSpace (n * 3))‖ ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφψ.le 2
      unfold tailMass
      linarith
    calc ∑ j, tailMass Z n L φ j ≤ ∑ j : Fin n, (2 * (∫ z, if η * L < ‖pos j z‖ then
          ‖(ψ : SpaceDHilbertSpace (n * 3)) z‖ ^ 2 else 0) + 2 * ε ^ 2) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 2 * Tψ L + n * (2 * ε ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Tψ]
      _ ≤ τ₀ := by
          have h1 : 2 * Tψ L < τ₀ / 2 := by linarith
          have h2 : (n : ℝ) * (2 * ε ^ 2) ≤ τ₀ / 2 := by
            have hn : (0 : ℝ) ≤ n := n.cast_nonneg
            have hεε : ε ^ 2 ≤ ε := by nlinarith
            have : (n : ℝ) * ε ≤ τ₀ / 4 := by
              calc (n : ℝ) * ε ≤ (n + 1) * (τ₀ / (4 * (n + 1))) :=
                    mul_le_mul (by linarith) hετ hε0.le (by positivity)
                _ = τ₀ / 4 := by field_simp
            nlinarith
          linarith
  -- the trial function
  set g := bumpL hL0.ne'
  have hsupp : ∀ r, g r ≠ 0 → L < ‖r‖ ∧ ‖r‖ < 2 * L := fun r h => bumpL_ne_zero hL0 h
  have htrial := form_tensorS_le R Z hc g hL0 hsupp hρ φ (t := 1 / L) (by positivity)
  rw [integral_norm_bumpL_sq hL0, integral_gradSqR_bumpL hL0] at htrial
  have hlow := form_ge_molEnergy R Z (n + 1) (tensorS 0 g φ)
  rw [integral_norm_tensorS_sq, integral_norm_bumpL_sq hL0] at hlow
  have hqn : kinForm φ + potForm (molecule n R Z).potential φ < E + ε :=
    sub_lt_iff_lt_add'.mp (abs_lt.mp hφq).2
  have harith := binding_arith (E := E) (K := KN) hAb hDb hc hL1 hqn hB1 hB2 hLK htail hεc
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) hB2
  have hAB : 0 < L ^ 3 * Ab * B := by positivity
  have hfin : molEnergy (n + 1) R Z * (L ^ 3 * Ab * B) < E * (L ^ 3 * Ab * B) :=
    lt_of_le_of_lt hlow (lt_of_le_of_lt htrial harith)
  exact lt_of_mul_lt_mul_right hfin hAB.le

/-! ### No electrons: the base case -/

lemma form_zero_electrons (f : 𝓢(Space (0 * 3), ℂ)) :
    kinForm f + potForm (molecule 0 R Z).potential f = 0 := by
  simp [kinForm, potForm, molecule_potential_eq, molecularPotential]

lemma space_zero_subsingleton : Subsingleton (Space (0 * 3)) := by
  refine ⟨fun x y => ?_⟩
  refine Space.basis.toBasis.ext_elem fun b => ?_
  exact b.elim0

/-- The constant `1` on the one-point configuration space of no electrons. -/
noncomputable def constZero : 𝓢(Space (0 * 3), ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun _ => (1 : ℂ))
    (by
      have := space_zero_subsingleton
      exact HasCompactSupport.intro (K := Set.univ) Set.subsingleton_univ.isCompact
        fun x hx => absurd (Set.mem_univ x) hx)
    contDiff_const

/-- **The molecule with no electrons has a ground state**, with energy `0`. -/
theorem exists_minimizer_zero :
    ∃ ψ : (molecule 0 R Z).hamiltonianOperator.closure.domain,
      ‖(ψ : SpaceDHilbertSpace (0 * 3))‖ = 1 ∧
      (inner ℂ (ψ : SpaceDHilbertSpace (0 * 3))
        ((molecule 0 R Z).hamiltonianOperator.closure ψ)).re = molEnergy 0 R Z := by
  have hQ := molecule_potential R Z 0
  -- every vector of the domain has form value `0`
  have hzero : ∀ ψ : (molecule 0 R Z).hamiltonianOperator.closure.domain,
      (inner ℂ (ψ : SpaceDHilbertSpace (0 * 3))
        ((molecule 0 R Z).hamiltonianOperator.closure ψ)).re = 0 := by
    intro ψ
    by_contra h
    obtain ⟨f, -, hf⟩ := exists_schwartz_approx R Z 0 ψ (abs_pos.mpr h)
    rw [form_zero_electrons, zero_sub, abs_neg] at hf
    exact lt_irrefl _ hf
  -- a unit vector
  set v : SpaceDHilbertSpace (0 * 3) := schwartzIncl volume constZero
  have hv : v ≠ 0 := by
    intro h0
    have hn := norm_schwartzIncl_sq constZero
    rw [show schwartzIncl volume constZero = v from rfl, h0, norm_zero] at hn
    have hpos : 0 < ∫ x : Space (0 * 3), ‖constZero x‖ ^ 2 := by
      have hc : Continuous fun x : Space (0 * 3) => ‖constZero x‖ ^ 2 :=
        constZero.continuous.norm.pow 2
      rw [integral_pos_iff_support_of_nonneg (fun x => by positivity)
        (integrable_norm_sq_schwartz constZero)]
      refine (hc.isOpen_support).measure_pos volume ⟨0, ?_⟩
      simp [constZero]
    linarith [hn.symm ▸ hpos]
  have hmem : v ∈ (molecule 0 R Z).hamiltonianOperator.closure.domain :=
    (le_closure _).1 ((molecule 0 R Z).mem_hamiltonian_domain_schwartz _ hQ constZero)
  have hD : Dense ((molecule 0 R Z).hamiltonianOperator.closure.domain :
      Set (SpaceDHilbertSpace (0 * 3))) := by
    refine Dense.mono ?_ (SchwartzSubmodule.dense (d := 0 * 3) (μ := volume))
    intro x hx
    obtain ⟨f, rfl⟩ := hx
    exact (le_closure _).1 ((molecule 0 R Z).mem_hamiltonian_domain_schwartz _ hQ f)
  obtain ⟨ψ, hψ⟩ := (molecule 0 R Z).exists_unit_of_dense hD hv
  refine ⟨ψ, hψ, ?_⟩
  have hvals : (molecule 0 R Z).formValues = {0} := by
    ext e
    constructor
    · rintro ⟨φ, -, rfl⟩; exact hzero φ
    · intro he; rw [Set.mem_singleton_iff] at he; exact ⟨ψ, hψ, by rw [he, hzero]⟩
  rw [hzero, molEnergy, formEnergy, hvals, csInf_singleton]

/-- **Zhislin's binding inequality for one electron**: if `Σ_k Z_k > 0`, then `E_1 < E_0 = 0`. -/
theorem molEnergy_one_lt_zero (hZ : 0 < ∑ k, Z k) : molEnergy 1 R Z < molEnergy 0 R Z :=
  molEnergy_succ_lt_of_minimizer (n := 0) R Z (by simpa using hZ) (exists_minimizer_zero R Z)

end QM.Schrodinger.HVZ
