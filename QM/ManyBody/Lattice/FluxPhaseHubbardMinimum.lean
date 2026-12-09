/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseHubbardEnergy
import QM.ManyBody.Lattice.FluxPhaseHubbardPair
import QM.ManyBody.Lattice.FluxPhaseMirror

/-!
# Lieb's mirror flux minimum for the interacting Hubbard model

The half-filled ground energy is minimized over every hopping phase of the given
magnitudes. The two reflected copies use the original site-dependent interaction
at mirror partners. Its strength and sign are unrestricted.

## Main results

* `exists_hubbard_mirror_flux_minimum` gives a minimizing hopping and a normalized
  physical half-filled ground state, together with the canonical circuit products.
-/

namespace QM.ManyBody

open Matrix Complex Finset
open scoped MatrixOrder ComplexOrder

private abbrev Sites (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev State (n : ℕ) := Fock ((n + n) + (n + n))

/-- Normalized physical states with half of all spin orbitals occupied. -/
def HalfFilledTrial {M : ℕ} (Ψ : Fock (M + M)) : Prop :=
  Ψ ∈ numSector (M + M) M ∧ ‖Ψ‖ = 1

lemma halfFilledTrial_compact (M : ℕ) : IsCompact {Ψ : Fock (M + M) | HalfFilledTrial Ψ} := by
  have he : {Ψ : Fock (M + M) | HalfFilledTrial Ψ} =
      Metric.sphere 0 1 ∩ (numSector (M + M) M : Set (Fock (M + M))) := by
    ext x; simp [HalfFilledTrial, and_comm]
  rw [he]
  exact (isCompact_sphere _ _).inter_right (numSector _ _).isClosed_of_finiteDimensional

lemma halfFilledTrial_exists (M : ℕ) : ∃ Ψ : Fock (M + M), HalfFilledTrial Ψ := by
  let s := spinConf (univ : Finset (Fin M)) ∅
  refine ⟨PiLp.single 2 s (1 : ℂ), ?_, by simp [PiLp.norm_single]⟩
  rw [mem_numSector_iff]
  intro w hw
  have he : w = s := by
    by_contra h
    exact hw (by simp [PiLp.single_apply, h, Ne.symm h])
  simp [he, s, card_spinConf]

private lemma trace_norm_coordinates {M : ℕ} (Ψ : Fock (M + M)) :
    ((spatialCoordinates Ψ.ofLp)ᴴ * spatialCoordinates Ψ.ofLp).trace.re = ‖Ψ‖ ^ 2 := by
  rw [spatialCoordinates_inner]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ψ
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct, mul_comm, pow_two, Complex.mul_re] using congrArg Complex.re h

private lemma realize_trial {M : ℕ} {W : FockOp M} (hQ : Commute W numTot)
    (hn : (Wᴴ * W).trace.re = 1) :
    ∃ Ψ : Fock (M + M), HalfFilledTrial Ψ ∧ spatialCoordinates Ψ.ofLp = W := by
  obtain ⟨f, hf⟩ := spatialCoordinates_surjective W
  let Ψ : Fock (M + M) := WithLp.toLp 2 f
  have he : spatialCoordinates Ψ.ofLp = W := hf
  refine ⟨Ψ, ⟨(spatialCoordinates_charge Ψ).mp (he ▸ hQ), ?_⟩, he⟩
  have hh := trace_norm_coordinates Ψ
  rw [he, hn] at hh
  nlinarith [norm_nonneg Ψ]

variable {N : ℕ}

private lemma trace_reflect (A C : Sites N) (r : Fin N → ℂ) (U : Fin N → ℝ)
    (W : FockOp (N + N)) :
    let L := CFC.sqrt (W * Wᴴ)
    let R := CFC.sqrt (Wᴴ * W)
    let b := fun i => (‖r i‖ : ℂ)
    hubbardTraceEnergy A (-A) b U L + hubbardTraceEnergy (-C) C b U R ≤
      2 * hubbardTraceEnergy A C r U W := by
  let L := CFC.sqrt (W * Wᴴ)
  let R := CFC.sqrt (Wᴴ * W)
  let b := fun i => (‖r i‖ : ℂ)
  have hl : Lᴴ = L := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hls : L * L = W * Wᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose W).nonneg
  have hrs : R * R = Wᴴ * W := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg
  have hp (σ : Bool) (x : Fin N) :
      2 * (Wᴴ * cutPair W (mirrorOrbital σ x) (r x)).trace.re ≤
        (Lᴴ * cutPair L (mirrorOrbital σ x) (b x)).trace.re +
        (Rᴴ * cutPair R (mirrorOrbital σ x) (b x)).trace.re :=
    pairHopping_reflection W (cre (mirrorOrbital σ x)) (r x)
  have hs := Finset.sum_le_sum (s := (univ : Finset Bool)) (fun σ _ =>
    Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun x _ => hp σ x))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hl, hr] at hs
  change hubbardTraceEnergy A (-A) b U L + hubbardTraceEnergy (-C) C b U R ≤ _
  simp only [hubbardTraceEnergy, neg_neg, hl, hr, hls, hrs]
  linarith

/-- Two physical, normalized, half-filled reflected states bound the energy of any
physical trial state. The cut amplitudes may have arbitrary complex phases. -/
theorem hubbard_spatial_reflection (A C : Sites N) (ha : ∀ i, A i i = 0)
    (hc : ∀ i, C i i = 0) (r : Fin N → ℂ) (U : Fin N → ℝ)
    (Ψ : State N) (hΨ : HalfFilledTrial Ψ) :
    ∃ L R : State N, HalfFilledTrial L ∧ HalfFilledTrial R ∧
      spatialHubbardEnergy A (-A) (fun i => (‖r i‖ : ℂ)) U L +
        spatialHubbardEnergy (-C) C (fun i => (‖r i‖ : ℂ)) U R ≤
        2 * spatialHubbardEnergy A C r U Ψ := by
  let W := spatialCoordinates Ψ.ofLp
  let L := CFC.sqrt (W * Wᴴ)
  let R := CFC.sqrt (Wᴴ * W)
  have hq : Commute W numTot := (spatialCoordinates_charge Ψ).mpr hΨ.1
  obtain ⟨hql, hqr⟩ := spatialReflection_charge numTot_isHermitian hq
  have hn : (Wᴴ * W).trace.re = 1 := (trace_norm_coordinates Ψ).trans (by rw [hΨ.2, one_pow])
  have hl : Lᴴ = L := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hls : L * L = W * Wᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose W).nonneg
  have hrs : R * R = Wᴴ * W := CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self W).nonneg
  obtain ⟨Φ, hΦ, he⟩ := realize_trial (W := L) hql (by rw [hl, hls, trace_mul_comm]; exact hn)
  obtain ⟨Χ, hΧ, he'⟩ := realize_trial (W := R) hqr (by rw [hr, hrs]; exact hn)
  refine ⟨Φ, Χ, hΦ, hΧ, ?_⟩
  rw [spatialHubbard_expectation _ _ (by simp [ha]), spatialHubbard_expectation _ _ hc,
    spatialHubbard_expectation _ _ hc, he, he']
  exact trace_reflect A C r U W

private lemma continuous_trial_energy (r : Fin N → ℂ) (U : Fin N → ℝ) :
    Continuous fun p : Sites N × State N => spatialHubbardEnergy p.1 (-p.1) r U p.2 := by
  unfold spatialHubbardEnergy
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro w _
  apply Continuous.mul
  · fun_prop
  · simp only [mulVec, dotProduct]
    apply continuous_finsetSum
    intro v _
    apply Continuous.mul _ (by fun_prop)
    have half (e : Fin (N + N) → Fin ((N + N) + (N + N))) :
        Continuous fun T : Sites N => embeddedHubbard e T U w v := by
      simp only [embeddedHubbard, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      apply Continuous.add _ continuous_const
      apply continuous_finsetSum
      intro σ _
      apply continuous_finsetSum
      intro x _
      apply continuous_finsetSum
      intro y _
      exact (continuous_apply_apply x y).mul continuous_const
    exact ((half upM |>.comp continuous_fst).add
      ((half dnM).comp continuous_fst.neg)).add continuous_const


/-- At fixed hopping magnitudes, one physical half-filled Hubbard state and one
reflected hopping attain the energy minimum over all states and phases. A path
of length `d` on one half closes with winding sign `(-1) ^ d` across the mirror. -/
theorem exists_hubbard_mirror_flux_minimum (T : Sites N) (ht : T.IsHermitian) (hz : ∀ i, T i i = 0)
    (r : Fin N → ℂ) (U : Fin N → ℝ) :
    ∃ D ∈ hoppingModuli T, ∃ Ψ : State N, HalfFilledTrial Ψ ∧
      (∀ A ∈ hoppingModuli T, ∀ C ∈ hoppingModuli T, ∀ s : Fin N → ℂ,
        (∀ i, ‖s i‖ = ‖r i‖) → ∀ Φ : State N, HalfFilledTrial Φ →
          spatialHubbardEnergy D (-D) (fun i => (‖r i‖ : ℂ)) U Ψ ≤
            spatialHubbardEnergy A C s U Φ) ∧
      ∀ (d : ℕ) (p : Fin (d + 1) → Fin N), mirrorCircuitProduct (reflectedHop D r) p =
        (-1 : ℂ) ^ d * (‖r (p 0)‖ * ‖r (p (Fin.last d))‖ *
          ∏ k : Fin d, ‖D (p k.castSucc) (p k.succ)‖ ^ 2 : ℝ) := by
  let b := fun i => (‖r i‖ : ℂ)
  obtain ⟨X, hX⟩ := halfFilledTrial_exists (N + N)
  have hn : (hoppingModuli T ×ˢ {Φ : State N | HalfFilledTrial Φ}).Nonempty :=
    ⟨(T, X), ⟨ht, fun _ _ => rfl⟩, hX⟩
  obtain ⟨⟨D, Ψ⟩,⟨hD, hΨ⟩, hm⟩ :=
    ((isCompact_hoppingModuli T).prod (halfFilledTrial_compact (N + N))).exists_isMinOn hn
      (continuous_trial_energy b U).continuousOn
  refine ⟨D, hD, Ψ, hΨ, ?_, fun d p => mirror_circuit_product D hD.1 r p⟩
  intro A hA C hC s hs Φ hΦ
  have diag0 {B : Sites N} (h : B ∈ hoppingModuli T) (i) : B i i = 0 :=
    norm_eq_zero.mp (by rw [h.2, hz, norm_zero])
  obtain ⟨L, R, hL, hR, he⟩ := hubbard_spatial_reflection A C (diag0 hA) (diag0 hC) s U Φ hΦ
  have hnC : -C ∈ hoppingModuli T := ⟨hC.1.neg, fun i j => by simpa using hC.2 i j⟩
  have h₁ := hm (a := (A, L)) ⟨hA, hL⟩
  have h₂ := hm (a := (-C, R)) ⟨hnC, hR⟩
  change spatialHubbardEnergy D (-D) b U Ψ ≤ spatialHubbardEnergy A (-A) b U L at h₁
  change spatialHubbardEnergy D (-D) b U Ψ ≤ spatialHubbardEnergy (-C) (- -C) b U R at h₂
  rw [neg_neg] at h₂
  simp only [hs] at he
  change spatialHubbardEnergy A (-A) b U L + spatialHubbardEnergy (-C) C b U R ≤ _ at he
  linarith

end QM.ManyBody
