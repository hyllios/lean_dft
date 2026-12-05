/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.CellFilling
import DFT.Continuum.Torus.GroundState.DensityFormLimit
import DFT.Continuum.Torus.GroundState.SpinlessUniqueness

/-!
# Periodic spinless Kohn–Sham potential uniqueness

## Main results

* `spinless_filling_bound` bounds all normalized complex antisymmetric H¹ states.
* `spinless_ks_potential_unique` proves potential uniqueness modulo constants
  for two finite ground ensembles with the same physical density.
* `spinless_ks_mean_zero_unique` fixes the additive constant in the mean-zero gauge.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus SturmLiouville
open DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring
open scoped InnerProductSpace

/-- All particle marginals agree almost everywhere by antisymmetry. -/
theorem spinless_density_first {n : ℕ} (u : SpinlessState n) :
    totalDensity (fun _ : Unit => u.wave) =ᵐ[AddCircle.haarAddCircle] fun t =>
      (n + 1 : ℝ) * ∫ y, ‖u.wave (Fin.cons t y)‖ ^ 2 ∂torusMeasure (Fin n) := by
  let F (x : UnitAddTorus (Fin (n + 1))) := ‖u.wave x‖ ^ 2
  have inv (σ : Equiv.Perm (Fin (n + 1))) :
      (fun x => F (x ∘ σ)) =ᵐ[torusMeasure _] F := by
    filter_upwards [u.exchange σ] with x hx
    dsimp only [F]
    rw [hx, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  have equal (j : Fin (n + 1)) : coordMarginal j F =ᵐ[AddCircle.haarAddCircle]
      fun t => ∫ y, F (Fin.cons t y) ∂torusMeasure (Fin n) := by
    have H := coordMarginal_congr (0 : Fin (n + 1)) (inv j.cycleRange)
    filter_upwards [H] with t ht
    change (∫ y, F ((Fin.insertNth 0 t y) ∘ j.cycleRange) ∂torusMeasure (Fin n)) =
      ∫ y, F (Fin.insertNth 0 t y) ∂torusMeasure (Fin n) at ht
    change (∫ y, F (j.insertNth t y) ∂torusMeasure (Fin n)) = _
    simpa only [Fin.insertNth_zero', Fin.cons_comp_cycleRange] using ht
  filter_upwards [ae_all_iff.mpr equal] with t ht
  simp only [totalDensity, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ j : Fin (n + 1), coordMarginal j F t = _
  simp [ht, F]

/-- Fermionic filling on the full complex periodic form domain. -/
theorem spinless_filling_bound {n : ℕ} (v : RingDual)
    (φ : ℕ → periodicSpace) (lam : ℕ → ℝ) (b : HilbertBasis ℕ ℝ HL)
    (hJ : ∀ k, JE (φ k).val = b k) (hm : Monotone lam)
    (hb : ∀ g : periodicSpace, ∑ j ∈ Finset.range (n + 1), lam j * ⟪b j, JE g.val⟫_ℝ ^ 2 +
      lam (n + 1) * (‖JE g.val‖ ^ 2 - ∑ j ∈ Finset.range (n + 1), ⟪b j, JE g.val⟫_ℝ ^ 2) ≤
        ‖g.val.snd‖ ^ 2 + v (periodicProduct g g)) (u : SpinlessState n) :
    ∑ j ∈ Finset.range (n + 1), lam j ≤ u.energy v := by
  let d (j : Fin (n + 1)) := (u.regular (Pi.single j 1) (by simp)).choose
  have hd j : HasWeakDeriv j u.wave (d j) :=
    (hasWeakDerivMulti_single _ _ _).mp (u.regular (Pi.single j 1) (by simp)).choose_spec
  have cut M : MemWs 1 (boxWave u.wave M) :=
    memWs_one_of_partials fun j => ⟨_, boxPolynomial_weakDeriv (hd j) M⟩
  let T (M : ℕ) := ∑ j, ‖boxWave (d j) M‖ ^ 2
  have hT M : spinorKinetic (fun _ : Unit => boxWave u.wave M) (fun _ => cut M) = T M := by
    simp only [spinorKinetic, Fintype.sum_unique, T]
    apply Finset.sum_congr rfl
    intro j _
    have H := (hasWeakDerivMulti_single _ _ _).mp ((cut M) (Pi.single j 1) (by simp)).choose_spec
    rw [H.unique (boxPolynomial_weakDeriv (hd j) M)]
  have tlim : Tendsto T atTop (𝓝 (∑ j, ‖d j‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun j _ => (boxPolynomial_tendsto (d j)).norm.pow 2
  obtain ⟨K, hK⟩ := tlim.bddAbove_range
  obtain ⟨s, hs, hv⟩ := exists_subseq_density_potential_limit _ _ cut u.regular
    (boxPolynomial_tendsto u.wave) (fun M => (hT M).le.trans (hK (mem_range_self M)))
  have lim := le_of_tendsto_of_tendsto'
    ((((boxPolynomial_tendsto u.wave).norm.pow 2).const_mul
      (∑ j ∈ Finset.range (n + 1), lam j)).comp hs.tendsto_atTop)
    ((tlim.comp hs.tendsto_atTop).add (hv v))
    (fun k => box_filling v φ lam b hJ hm hb u d hd (s k) (cut _))
  simpa only [u.norm_one, one_pow, mul_one, SpinlessState.energy, SpinlessState.density,
    spinorKinetic, Fintype.sum_unique, d] using lim

/-- Two finite spinless ground ensembles with the same density determine the same
periodic H⁻¹ potential modulo an additive constant. -/
theorem spinless_ks_potential_unique {n m k : ℕ} (v w : RingDual)
    (u : Fin m → SpinlessState n) (z : Fin k → SpinlessState n)
    (p : Fin m → ℝ) (q : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hu : ∀ i, (u i).energy v = spinlessGroundEnergy n v)
    (hz : ∀ j, (z j).energy w = spinlessGroundEnergy n w)
    (hρ : (∑ i, p i • densityEmbedding (u i).density) =
      ∑ j, q j • densityEmbedding (z j).density) :
    ∃ c : ℝ, v - w = c • ringIntegral := by
  apply spinless_unique_of_filling_bound v w u z p q hp hq hp1 hq1 hu hz hρ
  let V := (2 : ℝ)⁻¹ • (v + w)
  obtain ⟨φ, lam, b, hm, _, hJ, hE, hb⟩ := exists_periodic_orbitals V
  refine ⟨φ, lam, b, hJ, fun j g => (orbitalForm_apply V _ _).trans (hE j g), fun g => ?_, ?_⟩
  · simpa only [orbitalForm_apply, real_inner_self_eq_norm_sq, Finset.range_zero,
      Finset.sum_empty, zero_add, sub_zero] using hb 0 g
  · have hmpos : 0 < m := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst m; simp at hp1
    let : Nonempty (SpinlessState n) := ⟨u ⟨0, hmpos⟩⟩
    rw [Fin.sum_univ_eq_sum_range]
    exact le_ciInf fun a => spinless_filling_bound V φ lam b hJ hm (hb _) a

/-- Fixing the value on the constant one test function fixes the potential uniquely. -/
theorem spinless_ks_mean_zero_unique {v w : RingDual}
    (h : ∃ c : ℝ, v - w = c • ringIntegral) (hv : v ringOne = 0) (hw : w ringOne = 0) :
    v = w := by
  obtain ⟨c, hc⟩ := h
  have H := congrArg (fun L : RingDual => L ringOne) hc
  change v ringOne - w ringOne = c * ringIntegral ringOne at H
  rw [hv, hw, ringIntegral_one, sub_zero, mul_one] at H
  exact sub_eq_zero.mp (by simpa [← H] using hc)

end DFT.Continuum.Torus.GroundState
