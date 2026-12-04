/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.Partition
import QM.Schrodinger.HVZ.Local
import ForMathlib.Analysis.InnerProductSpace.BottomSpectrum
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.EssentialSpectrum.Defs

/-!
# The lower HVZ inclusion and existence of molecular ground states (F1, H5)

Stages F1 and H5 of `docs/proposals/hvz-ground-state-2026-12.md`, without symmetry constraint.

* **F1** (`essSpectrum_subset_Ici`): the essential spectrum of the molecular Hamiltonian with
  `n + 1` electrons lies in `[E_n, ∞)`. A singular sequence for `λ` is replaced by Schwartz
  approximants. The variational HVZ lower bound (H3, `hvz_lower_bound`) splits their energy into an
  inner part, which tends to `0` by local compactness (H4,
  `tendsto_eLpNorm_indicator_of_weaklyNull_molecular`), and an outer part bounded by `E_n`.
* **H5** (`exists_ground_state`): if `E_{n+1} < E_n`, there is a normalised eigenfunction of the
  closure with eigenvalue `E_{n+1}`. Approximate eigenvectors at the bottom of the form have a
  weakly convergent subsequence, and its limit is nonzero because otherwise `E_{n+1}` would lie in
  the essential spectrum.

The essential spectrum is PhyslibAlpha's `essSpectrum`, defined by singular (Weyl) sequences.

## Main results

* `isSelfAdjoint_molecule`, `formValues_nonempty_molecule`.
* `essSpectrum_subset_Ici` (F1).
* `exists_ground_state` (H5).
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology
open scoped InnerProductSpace

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- The closure of the molecular Hamiltonian is self-adjoint. -/
lemma isSelfAdjoint_molecule (N : ℕ) :
    IsSelfAdjoint (molecule N R Z).hamiltonianOperator.closure :=
  molecularHamiltonian_isEssentiallySelfAdjoint (molecule N R Z) (R := R)
    (cN := fun (_ : Fin N) k => -Z k) (cE := fun _ _ => (1 : ℝ)) rfl

/-- Every element of the domain of the molecular Hamiltonian is a Schwartz function. -/
lemma exists_schwartz_of_mem_domain {N : ℕ} (x : (molecule N R Z).hamiltonianOperator.domain) :
    ∃ f : 𝓢(Space (N * 3), ℂ), (x : SpaceDHilbertSpace (N * 3)) = schwartzIncl volume f := by
  have hx := x.2.1
  rw [kineticOperator_domain] at hx
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, hf.symm⟩

/-- The domain of the molecular Hamiltonian is dense. -/
lemma dense_molecule_domain (N : ℕ) :
    Dense ((molecule N R Z).hamiltonianOperator.domain : Set (SpaceDHilbertSpace (N * 3))) := by
  refine (SchwartzSubmodule.dense (N * 3) volume).mono ?_
  rintro _ ⟨f, rfl⟩
  exact (molecule N R Z).mem_hamiltonian_domain_schwartz _ (molecule_potential R Z N) f

/-- `L²(ℝ^{3N})` has a nonzero vector. -/
lemma exists_ne_zero_HS (N : ℕ) : ∃ v : SpaceDHilbertSpace (N * 3), v ≠ 0 := by
  have hs : MeasurableSet (Metric.ball (0 : Space (N * 3)) 1) := measurableSet_ball
  have hpos : 0 < volume (Metric.ball (0 : Space (N * 3)) 1) := Metric.measure_ball_pos _ _ one_pos
  have hfin : volume (Metric.ball (0 : Space (N * 3)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨indicatorConstLp 2 hs hfin (1 : ℂ), fun h => ?_⟩
  have hn : ‖indicatorConstLp 2 hs hfin (1 : ℂ)‖ = _ :=
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
  rw [h, norm_zero, norm_one, one_mul, eq_comm] at hn
  have h0 : (volume (Metric.ball (0 : Space (N * 3)) 1)).toReal = 0 := by
    have := (Real.rpow_eq_zero_iff_of_nonneg measureReal_nonneg).mp hn
    exact this.1
  rw [ENNReal.toReal_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact hpos.ne' h0
  · exact hfin h0

lemma formValues_nonempty_molecule (N : ℕ) : (molecule N R Z).formValues.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne_zero_HS N
  exact formValues_nonempty (dense_molecule_domain R Z N) hv

lemma toReal_eLpNorm_two_sq {d : ℕ} {h : Space d → ℂ} (hh : MemLp h 2) :
    (eLpNorm h 2 volume).toReal ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ x, ‖h x‖ ^ (2 : ENNReal).toReal := integral_nonneg fun x => by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0]
  norm_num

/-- A cut-off `0 ≤ J ≤ 1` supported in a ball: if the restrictions of `φ_k` to the ball tend to
`0` in `L²`, then `∫ J² |f_k|² → 0`. -/
lemma tendsto_integral_cut {m : ℕ} {J : Space m → ℝ} (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) {rr : ℝ}
    (hrr : tsupport J ⊆ Metric.closedBall 0 rr) {f : ℕ → 𝓢(Space m, ℂ)}
    {φ : ℕ → SpaceDHilbertSpace m} (hφf : ∀ k, φ k = schwartzIncl volume (f k))
    (hloc : Tendsto (fun k => eLpNorm ((Metric.closedBall (0 : Space m) rr).indicator
      (φ k : Space m → ℂ)) 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, J y ^ 2 * ‖f k y‖ ^ 2) atTop (𝓝 0) := by
  set B := Metric.closedBall (0 : Space m) rr
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hint : ∀ k, MemLp (B.indicator (f k : Space m → ℂ)) 2 :=
    fun k => ((f k).memLp 2).indicator hB.nullMeasurableSet
  have hae : ∀ k, B.indicator (φ k : Space m → ℂ) =ᵐ[volume] B.indicator (f k : Space m → ℂ) :=
    fun k => by
      have h1 : (φ k : Space m → ℂ) =ᵐ[volume] (schwartzIncl volume (f k) : Space m → ℂ) := by
        rw [hφf k]
      filter_upwards [schwartzIncl_coe_ae (f k), h1] with y hy hy'
      simp only [Set.indicator]
      split_ifs <;> simp [hy', hy]
  have hl : Tendsto (fun k => (eLpNorm (B.indicator (f k : Space m → ℂ)) 2 volume).toReal ^ 2)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hloc
    have h' := h.pow 2
    simp only [ENNReal.toReal_zero, zero_pow two_ne_zero] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [eLpNorm_congr_ae (hae k)]
  refine squeeze_zero (fun k => integral_nonneg fun y => by positivity) (fun k => ?_) hl
  rw [toReal_eLpNorm_two_sq (hint k)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
    ((hint k).integrable_norm_pow two_ne_zero) (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ B
  · dsimp only
    rw [Set.indicator_of_mem hy]
    have := hJ01 y
    have hJ2 : J y ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (by positivity) hJ2
  · have hJ0 : J y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hrr h)
    simp [hJ0]

section F1

variable (n : ℕ)

local notation "Hn" => SpaceDQuantumSystem.hamiltonianOperator (Q := molecule (n + 1) R Z)
local notation "HSn" => SpaceDHilbertSpace ((n + 1) * 3)

/-- Local compactness transfers an exterior form bound on a Schwartz core to any singular
sequence admitting approximants in that core. -/
theorem threshold_le_of_singular {E lam : ℝ} (P : 𝓢(Space ((n + 1) * 3), ℂ) → Prop)
    (hlocal : ∀ {ε : ℝ}, 0 < ε →
      ∃ J : Space ((n + 1) * 3) → ℝ, J.HasTemperateGrowth ∧ HasCompactSupport J ∧
        (∀ x, 0 ≤ J x ∧ J x ≤ 1) ∧ ∀ f : 𝓢(Space ((n + 1) * 3), ℂ), P f →
          kinForm (cutMul J f) + potForm (molecule (n + 1) R Z).potential (cutMul J f) +
            E * (∫ x, (1 - J x ^ 2) * ‖f x‖ ^ 2) - ε * ∫ x, ‖f x‖ ^ 2 ≤
            kinForm f + potForm (molecule (n + 1) R Z).potential f)
    (ψ : ℕ → (Hn).closure.domain)
    (hnorm : Tendsto (fun k ↦ ‖(ψ k : HSn)‖) atTop (𝓝 1))
    (hweak : ∀ g : HSn, Tendsto (fun k ↦ ⟪g, (ψ k : HSn)⟫_ℂ) atTop (𝓝 0))
    (heig : Tendsto (fun k ↦ ‖(Hn).closure (ψ k) - (lam : ℂ) • (ψ k : HSn)‖) atTop (𝓝 0))
    (hap : ∀ k : ℕ, ∃ (x : (Hn).domain) (f : 𝓢(Space ((n + 1) * 3), ℂ)),
      (x : HSn) = schwartzIncl volume f ∧ P f ∧ ‖(x : HSn) - ψ k‖ < 1 / ((k : ℝ) + 1) ∧
      ‖Hn x - (Hn).closure (ψ k)‖ < 1 / ((k : ℝ) + 1)) : E ≤ lam := by
  by_contra! hlt
  have hQ := molecule_potential R Z (n + 1)
  choose x f hf hP hx1 hx2 using hap
  have hδ0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  set φ : ℕ → HSn := fun k => (x k : HSn)
  -- `φ_k` is again singular for `λ`
  have hφn : Tendsto (fun k => ‖φ k‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_dist hnorm ?_
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hδ0
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]; exact (hx1 k).le
  have hφw : ∀ g : HSn, Tendsto (fun k => ⟪g, φ k⟫_ℂ) atTop (𝓝 0) := by
    intro g
    have hd : Tendsto (fun k => ⟪g, φ k - (ψ k : HSn)⟫_ℂ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hx1 k).le (norm_nonneg _))) ?_
      simpa using hδ0.const_mul ‖g‖
    have := (hweak g).add hd
    simp only [zero_add] at this
    refine this.congr fun k => ?_
    rw [inner_sub_right]; ring
  have hφe : Tendsto (fun k => ‖Hn (x k) - (lam : ℂ) • φ k‖) atTop (𝓝 0) := by
    have hb : ∀ k, ‖Hn (x k) - (lam : ℂ) • φ k‖ ≤
        ‖(Hn).closure (ψ k) - (lam : ℂ) • (ψ k : HSn)‖ + (1 + |lam|) * (1 / ((k : ℝ) + 1)) := by
      intro k
      have e : Hn (x k) - (lam : ℂ) • φ k = ((Hn).closure (ψ k) - (lam : ℂ) • (ψ k : HSn)) +
          ((Hn (x k) - (Hn).closure (ψ k)) - (lam : ℂ) • (φ k - (ψ k : HSn))) := by
        rw [smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [hx2 k, hx1 k, abs_nonneg lam]
    refine squeeze_zero (fun k => norm_nonneg _) hb ?_
    simpa using heig.add (hδ0.const_mul (1 + |lam|))
  -- the closure agrees with `Hn` on `φ_k`
  have hφdom : ∀ k, φ k ∈ (Hn).closure.domain := fun k => (le_closure Hn).1 (x k).2
  have hclx : ∀ k, (Hn).closure ⟨φ k, hφdom k⟩ = Hn (x k) := fun k => ((le_closure Hn).2 rfl).symm
  -- bounds for local compactness
  obtain ⟨C1, hC1⟩ := hφn.bddAbove_range
  obtain ⟨C2, hC2⟩ := (hφe.add (hφn.const_mul |lam|)).bddAbove_range
  have hHb : ∀ k, ‖(Hn).closure ⟨φ k, hφdom k⟩‖ ≤ C2 := fun k => by
    rw [hclx]
    refine le_trans ?_ (hC2 ⟨k, rfl⟩)
    calc ‖Hn (x k)‖ = ‖(Hn (x k) - (lam : ℂ) • φ k) + (lam : ℂ) • φ k‖ := by rw [sub_add_cancel]
      _ ≤ ‖Hn (x k) - (lam : ℂ) • φ k‖ + |lam| * ‖φ k‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hnb : ∀ k, ‖φ k‖ ≤ C1 := fun k => hC1 ⟨k, rfl⟩
  -- the cut-off from H3
  set ε := (E - lam) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨J, hJt, hJc, hJ01, hH3⟩ := hlocal hε
  obtain ⟨rr, hrr⟩ := hJc.isCompact.isBounded.subset_closedBall 0
  set B := Metric.closedBall (0 : Space ((n + 1) * 3)) rr
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBf : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hloc := (molecule (n + 1) R Z).tendsto_eLpNorm_indicator_of_weaklyNull_molecular (R := R)
    (cN := fun (_ : Fin (n + 1)) k => -Z k) (cE := fun _ _ => (1 : ℝ)) rfl
    (molecule_m R Z (n + 1)) hφdom (C := max C1 C2) (fun k => ⟨(hnb k).trans (le_max_left _ _),
      (hHb k).trans (le_max_right _ _)⟩) hφw hB hBf
  -- the three scalar sequences
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℝ, a = fun k => ∫ y, J y ^ 2 * ‖f k y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℕ → ℝ, b = fun k => ∫ y, ‖f k y‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ → ℝ,
      q = fun k => kinForm (f k) + potForm (molecule (n + 1) R Z).potential (f k) := ⟨_, rfl⟩
  have hbφ : ∀ k, b k = ‖φ k‖ ^ 2 := fun k => by
    rw [hb_def]
    change _ = ‖(x k : HSn)‖ ^ 2
    rw [hf k, norm_schwartzIncl_sq]
  have hb1 : Tendsto b atTop (𝓝 1) := by
    have := hφn.pow 2
    simp only [one_pow] at this
    exact this.congr fun k => (hbφ k).symm
  have hqφ : ∀ k, q k = (⟪φ k, Hn (x k)⟫_ℂ).re := fun k => by
    have hxk : x k = (molecule (n + 1) R Z).schwartzDom _ hQ (f k) := Subtype.ext (hf k)
    have h := (molecule (n + 1) R Z).form_schwartz _ (molecule_m R Z (n + 1)) hQ (f k)
    rw [← hxk, ← hf k] at h
    rw [hq_def]
    exact h.symm
  have hq : Tendsto q atTop (𝓝 lam) := by
    have hdiff : ∀ k, |q k - lam * ‖φ k‖ ^ 2| ≤ ‖φ k‖ * ‖Hn (x k) - (lam : ℂ) • φ k‖ := by
      intro k
      have e : q k - lam * ‖φ k‖ ^ 2 = (⟪φ k, Hn (x k) - (lam : ℂ) • φ k⟫_ℂ).re := by
        rw [hqφ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
        congr 1
        simp [sq, Complex.mul_re]
      rw [e]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have h0 : Tendsto (fun k => q k - lam * ‖φ k‖ ^ 2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun k => abs_nonneg _) hdiff ?_
      simpa using hφn.mul hφe
    have h1 : Tendsto (fun k => lam * ‖φ k‖ ^ 2) atTop (𝓝 lam) := by
      simpa using (hφn.pow 2).const_mul lam
    simpa using h0.add h1
  have ha : Tendsto a atTop (𝓝 0) := by
    rw [ha_def]
    exact tendsto_integral_cut hJ01 hrr (f := f) (φ := φ) (fun k => hf k) hloc
  -- the bound for each `k`
  have hkey : ∀ k, molEnergy (n + 1) R Z * a k + E * (b k - a k) - ε * b k ≤
      q k := by
    intro k
    have h3 := hH3 (f k) (hP k)
    have h1 := form_ge_molEnergy R Z (n + 1) (cutMul J (f k))
    have hcm : ∫ y, ‖cutMul J (f k) y‖ ^ 2 = a k := by
      simp only [ha_def, norm_cutMul_sq hJt]
    have hsplit : ∫ y, (1 - J y ^ 2) * ‖f k y‖ ^ 2 = b k - a k := by
      have hi1 := integrable_norm_sq_schwartz (f k)
      have hi2 : Integrable fun y => J y ^ 2 * ‖f k y‖ ^ 2 := by
        have := integrable_norm_sq_schwartz (cutMul J (f k))
        simpa only [norm_cutMul_sq hJt] using this
      simp only [hb_def, ha_def, sub_mul, one_mul]
      exact integral_sub hi1 hi2
    have hbk : ∫ y, ‖f k y‖ ^ 2 = b k := by simp only [hb_def]
    rw [hcm] at h1
    rw [hsplit, hbk] at h3
    simp only [hq_def]
    linarith
  have hlim : Tendsto (fun k => molEnergy (n + 1) R Z * a k + E * (b k - a k) -
      ε * b k) atTop (𝓝 (E - ε)) := by
    have := ((ha.const_mul (molEnergy (n + 1) R Z)).add
      ((hb1.sub ha).const_mul (E))).sub (hb1.const_mul ε)
    simpa using this
  have := le_of_tendsto_of_tendsto' hlim hq hkey
  simp only [ε] at this
  linarith

/-- **F1: the lower HVZ inclusion.** The essential spectrum of the molecular Hamiltonian with
`n + 1` electrons lies in `[E_n, ∞)`. -/
theorem essSpectrum_subset_Ici :
    PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum
        (isSelfAdjoint_molecule R Z (n + 1)) ⊆ Set.Ici (molEnergy n R Z) := by
  intro lam hlam
  obtain ⟨ψ, hnorm, hweak, heig⟩ := hlam
  have hcl : (Hn).IsClosable :=
    (molecularHamiltonian_isEssentiallySelfAdjoint (molecule (n + 1) R Z) (R := R)
    (cN := fun (_ : Fin (n + 1)) k => -Z k) (cE := fun _ _ => (1 : ℝ)) rfl).isClosable
  apply threshold_le_of_singular R Z n (fun _ ↦ True) _ ψ hnorm hweak heig
  · intro k
    obtain ⟨u, h1, h2⟩ := (mem_graph_closure_iff hcl).mp ((Hn).closure.mem_graph (ψ k))
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm1, hm2⟩ := ((h1.eventually (Metric.ball_mem_nhds _ hδ)).and
      (h2.eventually (Metric.ball_mem_nhds _ hδ))).exists
    obtain ⟨f, hf⟩ := exists_schwartz_of_mem_domain R Z (u m)
    exact ⟨u m, f, hf, trivial, by rwa [dist_eq_norm] at hm1, by rwa [dist_eq_norm] at hm2⟩
  · intro ε hε
    obtain ⟨J, h1, h2, h3, h4⟩ := hvz_lower_bound R Z n hε
    exact ⟨J, h1, h2, h3, fun f _ ↦ h4 f⟩

end F1

/-- A variational bottom outside the Weyl essential spectrum is a normalized eigenvalue. -/
theorem exists_eigenvector_of_bottom_notMem_essSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : H →ₗ.[ℂ] H} (hSA : IsSelfAdjoint A) {E : ℝ}
    (hlower : ∀ u : A.domain, E * ‖(u : H)‖ ^ 2 ≤ (inner ℂ (u : H) (A u)).re)
    (hinf : ∀ ε > 0, ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ (inner ℂ (u : H) (A u)).re < E + ε)
    (hout : E ∉ PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum hSA) :
    ∃ u : A.domain, ‖(u : H)‖ = 1 ∧ A u = (E : ℂ) • (u : H) := by
  obtain ⟨φ, hφ1, hφe⟩ := ForMathlib.exists_approx_eigen_bottom hSA hlower hinf
  obtain ⟨sg, v, hsg, hconv, -⟩ := ForMathlib.exists_subseq_weak_tendsto
    (fun k => (φ k : H)) (R := 1) (fun k => (hφ1 k).le)
  have hφe' : Tendsto (fun k => ‖A (φ (sg k)) -
      (E : ℂ) • (φ (sg k) : H)‖) atTop (𝓝 0) := hφe.comp hsg.tendsto_atTop
  obtain ⟨hv, hHv⟩ := ForMathlib.mem_domain_of_weak_approx_eigen hSA (ψ := fun k => φ (sg k))
    hconv hφe'
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hout
    exact ⟨fun k ↦ φ (sg k), by simp [hφ1], fun g ↦ by simpa using hconv g, hφe'⟩
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • ⟨v, hv⟩, ?_, ?_⟩
  · simp only [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_norm]
    exact inv_mul_cancel₀ hvn.ne'
  · rw [LinearPMap.map_smul, hHv, Submodule.coe_smul, smul_comm]

/-- **H5: existence of a ground state.** If `E_{n+1} < E_n`, the closure of the molecular
Hamiltonian with `n + 1` electrons has a normalised eigenfunction with eigenvalue `E_{n+1}`. -/
theorem exists_ground_state (n : ℕ) (hbind : molEnergy (n + 1) R Z < molEnergy n R Z) :
    ∃ ψ : (molecule (n + 1) R Z).hamiltonianOperator.closure.domain,
      ‖(ψ : SpaceDHilbertSpace ((n + 1) * 3))‖ = 1 ∧
      (molecule (n + 1) R Z).hamiltonianOperator.closure ψ =
        (molEnergy (n + 1) R Z : ℂ) • (ψ : SpaceDHilbertSpace ((n + 1) * 3)) := by
  apply exists_eigenvector_of_bottom_notMem_essSpectrum (isSelfAdjoint_molecule R Z (n + 1))
    (formEnergy_mul_le (molecule_formValues_bddBelow R Z (n + 1)))
    (fun _ hε ↦ exists_form_lt (formValues_nonempty_molecule R Z (n + 1)) hε)
  exact fun h ↦ hbind.not_ge (essSpectrum_subset_Ici R Z n h)

end QM.Schrodinger.HVZ
