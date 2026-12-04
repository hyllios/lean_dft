/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.HVZ.WavePackets

/-!
# The HVZ theorem, upper inclusion (F2)

`QM.Schrodinger.HVZ.WavePackets` supplies the compact approximants and one-electron packets.
This module combines them into Weyl vectors and proves the upper inclusion.

Stage F2 of `docs/proposals/hvz-ground-state-2026-12.md`. For the molecule with `n + 1` electrons
(no symmetry, atomic units), every `λ ≥ E_n` lies in the essential spectrum of the closure of the
Hamiltonian (`hvz_upper`). The Weyl vectors are `Ψ(r, z) = g(r) Φ(z)`, where

* `Φ` is a compactly supported Schwartz approximate eigenvector of `H̄_n` at `E_n`
  (`exists_compact_approx_eigen`), from `ForMathlib.exists_approx_eigen_bottom`, the Schwartz
  core and the density of compactly supported Schwartz functions;
* `g(r) = L^{-3/2} e^{i k·r} h₀((r - a)/L)` is a wave packet of electron `0` with kinetic energy
  `|k|²/2 = λ - E_n`, spread over scale `L` and centred at `a = L² e₀`.

The kinetic defect of `g` is `O(1/L)`, the cross potential (attraction of electron `0` to the
nuclei, repulsion from the others) is `O(1/L²)` on the support, and the packets move to infinity,
so they are weakly null.

## Main results

* `laplacian_comp_symm_apply`, `laplacian_tensor`: the Laplacian under a linear isometry and of a
  tensor product.
* `hamiltonian_schwartz_ae`: `H f = -½Δf + V f` for Schwartz `f`.
* `hvz_upper`: **`[E_n, ∞) ⊆ σ_ess(H̄_{n+1})`**.
-/

open QM.Schrodinger.Kato QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

namespace QM.Schrodinger.HVZ

open MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap Constants Filter Topology Metric
open scoped InnerProductSpace Laplacian ComplexConjugate

/-! ### The Weyl vectors `Ψ(r, z) = g(r) Φ(z)` -/

section Weyl

variable {n : ℕ}

/-- `Ψ(x) = g(x₀) Φ(x_{≠0})` for a packet `g` of electron `0`. -/
noncomputable def weylFun (k a : R3) (L : ℝ) (Φ : Space (n * 3) → ℂ) (x : Space ((n + 1) * 3)) :
    ℂ :=
  packet k a L (pos 0 x) * Φ (restPos 0 x)

lemma weylFun_eq_comp (k a : R3) (L : ℝ) (Φ : Space (n * 3) → ℂ) :
    weylFun k a L Φ = (fun q : WithLp 2 (R3 × Space (n * 3)) =>
      packet k a L (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2) ∘ (splitEquiv 0).symm := by
  funext x; rfl

lemma contDiff_weylFun (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) : ContDiff ℝ (⊤ : ℕ∞) (weylFun k a L Φ) := by
  rw [weylFun_eq_comp]
  exact ((contDiff_packet k a L).comp (contDiff_fst.comp WithLp.contDiff_ofLp)).mul
    (hΦ.comp (contDiff_snd.comp WithLp.contDiff_ofLp)) |>.comp
    (splitEquiv 0).symm.toContinuousLinearEquiv.contDiff

lemma norm_le_pos_add_restPos (x : Space ((n + 1) * 3)) :
    ‖x‖ ≤ ‖pos 0 x‖ + ‖restPos 0 x‖ := by
  have h := norm_splitPos_sq 0 (pos 0 x) (restPos 0 x)
  rw [splitPos_pos_restPos] at h
  have := norm_nonneg (pos 0 x)
  have := norm_nonneg (restPos 0 x)
  nlinarith [norm_nonneg x]

lemma weylFun_ne_zero {k a : R3} {L : ℝ} (hL : 0 < L) {Φ : Space (n * 3) → ℂ} {rad : ℝ}
    (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) {x : Space ((n + 1) * 3)} (hx : weylFun k a L Φ x ≠ 0) :
    ‖pos 0 x - a‖ ≤ L ∧ ‖restPos 0 x‖ ≤ rad := by
  have h1 : packet k a L (pos 0 x) ≠ 0 := fun h => hx (by simp [weylFun, h])
  have h2 : Φ (restPos 0 x) ≠ 0 := fun h => hx (by simp [weylFun, h])
  exact ⟨packet_ne_zero hL h1, hρ _ h2⟩

lemma hasCompactSupport_weylFun (k a : R3) {L : ℝ} (hL : 0 < L) {Φ : Space (n * 3) → ℂ} {rad : ℝ}
    (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) : HasCompactSupport (weylFun k a L Φ) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (‖a‖ + L + rad)) fun x hx => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := weylFun_ne_zero hL hρ h
  apply hx
  rw [mem_closedBall, dist_zero_right]
  have := norm_le_pos_add_restPos x
  have := norm_le_norm_add_norm_sub' (pos 0 x) a
  linarith [norm_sub_rev (pos 0 x) a]

/-- **The Laplacian of the Weyl vector.** -/
lemma laplacian_weylFun (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (x : Space ((n + 1) * 3)) :
    (Δ (weylFun k a L Φ)) x = (Δ (packet k a L)) (pos 0 x) * Φ (restPos 0 x) +
      packet k a L (pos 0 x) * (Δ Φ) (restPos 0 x) := by
  have hF : ContDiff ℝ 2 (fun q : WithLp 2 (R3 × Space (n * 3)) =>
      packet k a L (WithLp.ofLp q).1 * Φ (WithLp.ofLp q).2) :=
    (((contDiff_packet k a L).comp (contDiff_fst.comp WithLp.contDiff_ofLp)).mul
      (hΦ.comp (contDiff_snd.comp WithLp.contDiff_ofLp))).of_le (by simp)
  have h := laplacian_comp_symm_apply (splitEquiv 0) hF ((splitEquiv 0).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply, ← weylFun_eq_comp] at h
  rw [h, laplacian_tensor ((contDiff_packet k a L).of_le (by simp)) (hΦ.of_le (by simp))]
  rfl

/-- Integrals of tensor products over the split coordinates. -/
lemma integral_tensor (f : R3 → ℝ) (g : Space (n * 3) → ℝ) :
    ∫ x, f (pos 0 x) * g (restPos 0 x) = (∫ r, f r) * ∫ z, g z := by
  rw [← (measurePreserving_splitPos 0).integral_comp (measurableEmbedding_splitPos 0)]
  simp only [pos_splitPos_self, restPos_splitPos]
  exact integral_prod_mul f g

lemma integrable_tensor {f : R3 → ℝ} {g : Space (n * 3) → ℝ} (hf : Integrable f)
    (hg : Integrable g) : Integrable fun x => f (pos 0 x) * g (restPos 0 x) := by
  refine ((measurePreserving_splitPos 0).integrable_comp_emb
    (measurableEmbedding_splitPos 0)).mp ?_
  have h := hf.mul_prod hg
  simp only [Function.comp_def, restPos_splitPos, pos_splitPos_self]
  exact h

end Weyl

/-! ### The defect of the Weyl vectors -/

section Defect

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) {n : ℕ}

/-- The `n`-electron eigenvalue defect `-½ΔΦ + V_n Φ - E_n Φ`. -/
noncomputable def eigDefect (Φ : Space (n * 3) → ℂ) (z : Space (n * 3))
    (E : ℝ := molEnergy n R Z) : ℂ :=
  -(1 / 2 : ℂ) * (Δ Φ) z + ((molecule n R Z).potential z : ℂ) * Φ z - (E : ℂ) * Φ z

/-- **The defect of the Weyl vector** splits into the kinetic defect of the packet, the eigenvalue
defect of `Φ` and the cross potential. -/
lemma weyl_defect_eq_at (E : ℝ) (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (x : Space ((n + 1) * 3)) :
    -(1 / 2 : ℂ) * (Δ (weylFun k a L Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L Φ x -
        ((E + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L Φ x =
      kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
        packet k a L (pos 0 x) * eigDefect R Z Φ (restPos 0 x) E +
        ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L Φ x := by
  rw [laplacian_weylFun k a L hΦ, molecule_potential_split R Z 0 x]
  simp only [weylFun, kinDefect, eigDefect]
  push_cast
  ring

/-- **The defect of the Weyl vector** splits into the kinetic defect of the packet, the eigenvalue
defect of `Φ` and the cross potential. -/
lemma weyl_defect_eq (k a : R3) (L : ℝ) {Φ : Space (n * 3) → ℂ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (x : Space ((n + 1) * 3)) :
    -(1 / 2 : ℂ) * (Δ (weylFun k a L Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L Φ x -
        ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L Φ x =
      kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
        packet k a L (pos 0 x) * eigDefect R Z Φ (restPos 0 x) +
        ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L Φ x :=
  weyl_defect_eq_at R Z (molEnergy n R Z) k a L hΦ x

/-- **The cross potential is small on the support** of a far-away Weyl vector. -/
lemma abs_cross_le {k a : R3} {L rad D : ℝ} (hL : 0 < L) (hrad : 0 ≤ rad)
    {Φ : Space (n * 3) → ℂ} (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) (hD : 0 < D)
    (hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖)) {x : Space ((n + 1) * 3)}
    (hx : weylFun k a L Φ x ≠ 0) :
    |nucOf R Z 0 x + repOf 0 x| ≤ (∑ k, |Z k| + n) / D := by
  obtain ⟨h1, h2⟩ := weylFun_ne_zero hL hρ hx
  have hR : ∀ k, ‖R k‖ ≤ ∑ k, ‖R k‖ := fun k =>
    Finset.single_le_sum (f := fun k => ‖R k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hnuc : |nucOf R Z 0 x| ≤ ∑ k, |Z k| / D := by
    unfold nucOf
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hd : D ≤ ‖pos 0 x - R k‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a (pos 0 x) (R k)
      have := norm_le_norm_add_norm_sub' a (R k)
      have := hR k
      linarith [norm_sub_rev a (pos 0 x)]
    rw [abs_div, abs_neg, abs_of_pos (hD.trans_le hd)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hD hd
  have hrep : |repOf 0 x| ≤ ∑ _j : Fin n, 1 / D := by
    rw [abs_of_nonneg (repOf_nonneg 0 x)]
    unfold repOf
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : ‖pos ((0 : Fin (n + 1)).succAbove j) x‖ ≤ rad := by
      rw [← pos_restPos]; exact (norm_pos_le j _).trans h2
    have hd : D ≤ ‖pos 0 x - pos ((0 : Fin (n + 1)).succAbove j) x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a (pos 0 x) (pos ((0 : Fin (n + 1)).succAbove j) x)
      have := norm_le_norm_add_norm_sub' a (pos ((0 : Fin (n + 1)).succAbove j) x)
      have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => norm_nonneg (R k))
      linarith [norm_sub_rev a (pos 0 x)]
    exact div_le_div_of_nonneg_left zero_le_one hD hd
  calc |nucOf R Z 0 x + repOf 0 x| ≤ |nucOf R Z 0 x| + |repOf 0 x| := abs_add_le _ _
    _ ≤ ∑ k, |Z k| / D + ∑ _j : Fin n, 1 / D := add_le_add hnuc hrep
    _ = (∑ k, |Z k| + n) / D := by
        rw [← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div, add_div]

lemma continuous_laplacian_R3 {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℂ _).continuous.comp
      (hf.continuous_iteratedFDeriv (m := 2) (by simp))

lemma integrable_kinDefect_sq (k a : R3) {L : ℝ} (hL : 1 ≤ L) :
    Integrable fun r => ‖kinDefect k a L r‖ ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hc : Continuous (kinDefect k a L) := by
    unfold kinDefect
    exact (continuous_const.mul (continuous_laplacian_R3 (contDiff_packet k a L))).sub
      (continuous_const.mul (contDiff_packet k a L).continuous)
  refine ((integrable_packetBound_affine_sq k a hL0).const_mul ((L ^ 3)⁻¹ * (L⁻¹) ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h := norm_kinDefect_le k a hL r
  have e : (L ^ (-(3 / 2 : ℝ))) ^ 2 = (L ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
    norm_num
  calc ‖kinDefect k a L r‖ ^ 2 ≤ (L ^ (-(3 / 2 : ℝ)) * L⁻¹ * packetBound k (L⁻¹ • (r - a))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, mul_pow, e]

lemma integrable_packet_sq (k a : R3) {L : ℝ} (hL : 0 < L) :
    Integrable fun r => ‖packet k a L r‖ ^ 2 := by
  refine Continuous.integrable_of_hasCompactSupport ((contDiff_packet k a L).continuous.norm.pow 2)
    (HasCompactSupport.intro (isCompact_closedBall a L) fun r hr => ?_)
  rw [mem_closedBall, dist_eq_norm, not_le] at hr
  by_contra h
  have := packet_ne_zero (k := k) (a := a) (r := r) hL (fun h0 => h (by rw [h0]; simp))
  linarith

lemma sq_add₃_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- **The `L²` defect of the Weyl vector.** -/
lemma integral_weyl_defect_le_at (E : ℝ) (k a : R3) {L rad D : ℝ} (hL : 1 ≤ L) (hrad : 0 ≤ rad)
    {Φ : 𝓢(Space (n * 3), ℂ)} (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) (hΦ1 : ∫ z, ‖Φ z‖ ^ 2 = 1)
    (hΦe : Integrable fun z => ‖eigDefect R Z (⇑Φ) z E‖ ^ 2) (hD : 0 < D)
    (hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖)) :
    ∫ x, ‖-(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
        ((E + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ^ 2 ≤
      3 * ((∫ r, ‖kinDefect k a L r‖ ^ 2) + (∫ z, ‖eigDefect R Z (⇑Φ) z E‖ ^ 2) +
        ((∑ k, |Z k| + n) / D) ^ 2) := by
  have hL0 : 0 < L := by linarith
  set S := (∑ k, |Z k| + n) / D
  have hS : 0 ≤ S := by positivity
  have hΦs := integrable_norm_sq_schwartz Φ
  obtain ⟨g, hg⟩ : ∃ g : Space ((n + 1) * 3) → ℝ, g = fun x =>
      3 * (‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 +
        ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖ ^ 2 +
        S ^ 2 * (‖packet k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2)) := ⟨_, rfl⟩
  have hA : Integrable fun x : Space ((n + 1) * 3) =>
      ‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 :=
    integrable_tensor (f := fun r => ‖kinDefect k a L r‖ ^ 2) (g := fun z => ‖Φ z‖ ^ 2)
      (integrable_kinDefect_sq k a hL) hΦs
  have hB : Integrable fun x : Space ((n + 1) * 3) =>
      ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖ ^ 2 :=
    integrable_tensor (f := fun r => ‖packet k a L r‖ ^ 2)
      (g := fun z => ‖eigDefect R Z (⇑Φ) z E‖ ^ 2) (integrable_packet_sq k a hL0) hΦe
  have hC : Integrable fun x : Space ((n + 1) * 3) =>
      S ^ 2 * (‖packet k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2) :=
    (integrable_tensor (f := fun r => ‖packet k a L r‖ ^ 2) (g := fun z => ‖Φ z‖ ^ 2)
      (integrable_packet_sq k a hL0) hΦs).const_mul _
  have hAB : Integrable fun x : Space ((n + 1) * 3) =>
      ‖kinDefect k a L (pos 0 x)‖ ^ 2 * ‖Φ (restPos 0 x)‖ ^ 2 +
        ‖packet k a L (pos 0 x)‖ ^ 2 * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖ ^ 2 := hA.add hB
  have hgi : Integrable g := by rw [hg]; exact (hAB.add hC).const_mul 3
  have hpt : ∀ x, ‖-(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
      ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
      ((E + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ^ 2 ≤ g x := fun x => by
    rw [weyl_defect_eq_at R Z E k a L (Φ.smooth ⊤) x]
    have hC : ‖((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ≤
        S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖) := by
      by_cases h0 : weylFun k a L ⇑Φ x = 0
      · rw [h0, mul_zero, norm_zero]; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, weylFun, norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_cross_le R Z hL0 hrad hρ hD hDle h0) (by positivity)
    have h3 := norm_add₃_le (a := kinDefect k a L (pos 0 x) * Φ (restPos 0 x))
      (b := packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x) E)
      (c := ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    rw [norm_mul, norm_mul] at h3
    have hsq := sq_add₃_le (‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖)
      (‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖)
      (S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖))
    have h0 := norm_nonneg (kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
      packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x) E +
      ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    have hC0 := norm_nonneg (((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x)
    have hle : ‖kinDefect k a L (pos 0 x) * Φ (restPos 0 x) +
        packet k a L (pos 0 x) * eigDefect R Z (⇑Φ) (restPos 0 x) E +
        ((nucOf R Z 0 x + repOf 0 x : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ≤
        ‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖ +
          ‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖ +
          S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖) := by linarith
    calc _ ≤ (‖kinDefect k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖ +
          ‖packet k a L (pos 0 x)‖ * ‖eigDefect R Z (⇑Φ) (restPos 0 x) E‖ +
          S * (‖packet k a L (pos 0 x)‖ * ‖Φ (restPos 0 x)‖)) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ ≤ _ := hsq
      _ = g x := by rw [hg]; ring
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hgi
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  have e1 := integral_tensor (n := n) (fun r => ‖kinDefect k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2)
  have e2 := integral_tensor (n := n) (fun r => ‖packet k a L r‖ ^ 2)
    (fun z => ‖eigDefect R Z (⇑Φ) z E‖ ^ 2)
  have eT := integral_tensor (n := n) (fun r => ‖packet k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2)
  rw [hg, integral_const_mul, integral_add hAB hC, integral_add hA hB, integral_const_mul, e1, e2,
    eT,
    integral_norm_packet_sq k a hL0, hΦ1]
  ring

/-- **The `L²` defect of the Weyl vector.** -/
lemma integral_weyl_defect_le (k a : R3) {L rad D : ℝ} (hL : 1 ≤ L) (hrad : 0 ≤ rad)
    {Φ : 𝓢(Space (n * 3), ℂ)} (hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad) (hΦ1 : ∫ z, ‖Φ z‖ ^ 2 = 1)
    (hΦe : Integrable fun z => ‖eigDefect R Z (⇑Φ) z‖ ^ 2) (hD : 0 < D)
    (hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖)) :
    ∫ x, ‖-(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
        ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
        ((molEnergy n R Z + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x‖ ^ 2 ≤
      3 * ((∫ r, ‖kinDefect k a L r‖ ^ 2) + (∫ z, ‖eigDefect R Z (⇑Φ) z‖ ^ 2) +
        ((∑ k, |Z k| + n) / D) ^ 2) :=
  integral_weyl_defect_le_at R Z (molEnergy n R Z) k a hL hrad hρ hΦ1 hΦe hD hDle

end Defect

/-! ### The upper HVZ inclusion -/

section Main

variable {K : ℕ} (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)

/-- **One Weyl vector.** For `λ ≥ E_n` and every `m` there is a normalised Schwartz `Ψ` of `n + 1`
electrons with `‖(H - λ) Ψ‖ ≤ 3/(m + 1)`, supported in `‖x‖ > m`. -/
theorem exists_separated_weyl_vector (n : ℕ) {E lam : ℝ} (hlam : E ≤ lam) (m : ℕ)
    (Φ : 𝓢(Space (n * 3), ℂ)) (hΦc : HasCompactSupport (⇑Φ)) (hΦ1 : ∫ z, ‖Φ z‖ ^ 2 = 1)
    (hΦei : Integrable fun z ↦ ‖eigDefect R Z Φ z E‖ ^ 2)
    (hΦe : (∫ z, ‖eigDefect R Z Φ z E‖ ^ 2) ≤ (1 / ((m : ℝ) + 1)) ^ 2) :
    ∃ Ψ : 𝓢(Space ((n + 1) * 3), ℂ), ∫ x, ‖Ψ x‖ ^ 2 = 1 ∧
      ‖(molecule (n + 1) R Z).hamiltonianOperator ((molecule (n + 1) R Z).schwartzDom _
        (molecule_potential R Z (n + 1)) Ψ) - (lam : ℂ) • schwartzIncl volume Ψ‖ ≤
        3 / ((m : ℝ) + 1) ∧ (∀ x, Ψ x ≠ 0 → (m : ℝ) < ‖x‖) ∧
        (∀ x, Ψ x ≠ 0 → ∀ j : Fin n, ‖pos j.succ x‖ < ‖pos (0 : Fin (n + 1)) x‖) ∧
        ∃ (k a : R3) (L : ℝ), ∀ x, Ψ x = weylFun k a L (⇑Φ) x := by
  set Q := molecule (n + 1) R Z
  have hQ := molecule_potential R Z (n + 1)
  have hm := molecule_m R Z (n + 1)
  -- the momentum
  set κ := lam - E
  have hκ : 0 ≤ κ := by simp only [κ]; linarith
  set k : R3 := Real.sqrt (2 * κ) • basis3 0
  have hk : ‖k‖ ^ 2 / 2 = κ := by
    have h1 : ‖basis3 0‖ = 1 := (basis3).orthonormal.1 0
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  have hlamE : lam = E + ‖k‖ ^ 2 / 2 := by rw [hk]; simp only [κ]; ring
  -- the bound state of `n` electrons
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨rad0, hrad0⟩ := hΦc.isCompact.isBounded.subset_closedBall 0
  set rad := max rad0 0
  have hrad : 0 ≤ rad := le_max_right _ _
  have hρ : ∀ z, Φ z ≠ 0 → ‖z‖ ≤ rad := fun z hz => by
    have := hrad0 (subset_tsupport _ hz)
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  -- the scale `L`
  set C := ∫ s, packetBound k s ^ 2
  set M := rad + ∑ k, ‖R k‖
  set B := (∑ k, |Z k| + n) / δ + M + m + 1
  have hC : Tendsto (fun L : ℝ => (L⁻¹) ^ 2 * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.pow 2).mul_const C
  obtain ⟨L, hL1, hLC, hLB, hL2⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_order.1 hC).2 (δ ^ 2) (by positivity)).and
      ((eventually_ge_atTop (B + 1)).and (eventually_ge_atTop 2)))).exists
  have hL0 : 0 < L := by linarith
  have hLL : B ≤ L ^ 2 - L := by nlinarith
  set a : R3 := (L ^ 2) • basis3 0
  have ha : ‖a‖ = L ^ 2 := by
    have h1 : ‖basis3 0‖ = 1 := (basis3).orthonormal.1 0
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set D := L ^ 2 - L - M
  have hnum : 0 ≤ ∑ k, |Z k| + n := by positivity
  have hD : (∑ k, |Z k| + n) / δ + m + 1 ≤ D := by simp only [D, B] at hLL ⊢; linarith
  have hD0 : 0 < D := by
    have : 0 ≤ (∑ k, |Z k| + n) / δ := by positivity
    linarith
  have hDle : D ≤ ‖a‖ - L - (rad + ∑ k, ‖R k‖) := by rw [ha]
  have hS : (∑ k, |Z k| + n) / D ≤ δ := by
    rw [div_le_iff₀ hD0]
    have h1 : (∑ k, |Z k| + n) / δ * δ = ∑ k, |Z k| + n := div_mul_cancel₀ _ hδ.ne'
    have h2 : (∑ k, |Z k| + n) / δ ≤ D := by linarith
    nlinarith
  -- the Weyl vector
  have hcs := hasCompactSupport_weylFun k a hL0 hρ
  have hsm := contDiff_weylFun k a L (Φ.smooth ⊤)
  set Ψ : 𝓢(Space ((n + 1) * 3), ℂ) := hcs.toSchwartzMap hsm
  have hΨ : ∀ x, Ψ x = weylFun k a L (⇑Φ) x := fun x => rfl
  refine ⟨Ψ, ?_, ?_, ?_, ?_, k, a, L, hΨ⟩
  · simp_rw [hΨ, weylFun, norm_mul, mul_pow]
    rw [integral_tensor (fun r => ‖packet k a L r‖ ^ 2) (fun z => ‖Φ z‖ ^ 2),
      integral_norm_packet_sq k a hL0, hΦ1, one_mul]
  · have hae : (⇑(Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ) - (lam : ℂ) • schwartzIncl volume Ψ)
        : Space ((n + 1) * 3) → ℂ) =ᵐ[volume] fun x =>
        -(1 / 2 : ℂ) * (Δ (weylFun k a L ⇑Φ)) x +
          ((molecule (n + 1) R Z).potential x : ℂ) * weylFun k a L ⇑Φ x -
          ((E + ‖k‖ ^ 2 / 2 : ℝ) : ℂ) * weylFun k a L ⇑Φ x := by
      filter_upwards [Lp.coeFn_sub (Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ))
        ((lam : ℂ) • schwartzIncl volume Ψ), Lp.coeFn_smul (lam : ℂ) (schwartzIncl volume Ψ),
        Q.hamiltonian_schwartz_ae _ hm hQ Ψ, schwartzIncl_coe_ae Ψ] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, ← hlamE]
      rfl
    have hsq : ‖Q.hamiltonianOperator (Q.schwartzDom _ hQ Ψ) -
        (lam : ℂ) • schwartzIncl volume Ψ‖ ^ 2 ≤ (3 * δ) ^ 2 := by
      rw [norm_sq_eq_integral,
        integral_congr_ae (hae.mono fun x hx => by simp only at hx; rw [hx])]
      refine (integral_weyl_defect_le_at R Z E k a hL1 hrad hρ hΦ1 hΦei hD0 hDle).trans ?_
      have h1 := (integral_kinDefect_le k a hL1).trans hLC.le
      have h2 : ((∑ k, |Z k| + n) / D) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hS 2
      have h4 : ∫ z, ‖eigDefect R Z (⇑Φ) z E‖ ^ 2 ≤ δ ^ 2 := hΦe
      have h5 : (3 * δ) ^ 2 = 9 * δ ^ 2 := by ring
      rw [h5]
      linarith
    have h3 : 3 * δ = 3 / ((m : ℝ) + 1) := by simp only [δ]; ring
    rw [← h3]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · intro x hx
    obtain ⟨h1, -⟩ := weylFun_ne_zero hL0 hρ hx
    have h2 := norm_pos_le (0 : Fin (n + 1)) x
    have h3 := norm_le_norm_add_norm_sub' a (pos 0 x)
    rw [ha, norm_sub_rev] at h3
    have : (m : ℝ) + 1 ≤ B := by
      have : 0 ≤ (∑ k, |Z k| + n) / δ := by positivity
      simp only [B, M]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => norm_nonneg (R k)]
    linarith

  · intro x hx j
    obtain ⟨hp, hrest⟩ := weylFun_ne_zero hL0 hρ hx
    have hj := norm_pos_le j (restPos (0 : Fin (n + 1)) x)
    simp only [pos_restPos, Fin.succAbove_zero] at hj
    have hat := norm_le_norm_add_norm_sub' a (pos 0 x)
    rw [ha, norm_sub_rev] at hat
    have hRn : 0 ≤ ∑ k, ‖R k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [D, M] at hD0
    linarith

/-- **One Weyl vector.** For `λ ≥ E_n` and every `m` there is a normalised Schwartz `Ψ` of `n + 1`
electrons with `‖(H - λ) Ψ‖ ≤ 3/(m + 1)`, supported in `‖x‖ > m`. -/
theorem exists_weyl_vector (n : ℕ) {lam : ℝ} (hlam : molEnergy n R Z ≤ lam) (m : ℕ) :
    ∃ Ψ : 𝓢(Space ((n + 1) * 3), ℂ), ∫ x, ‖Ψ x‖ ^ 2 = 1 ∧
      ‖(molecule (n + 1) R Z).hamiltonianOperator ((molecule (n + 1) R Z).schwartzDom _
        (molecule_potential R Z (n + 1)) Ψ) - (lam : ℂ) • schwartzIncl volume Ψ‖ ≤
        3 / ((m : ℝ) + 1) ∧ ∀ x, Ψ x ≠ 0 → (m : ℝ) < ‖x‖ := by
  obtain ⟨Φ, hc, h1, hi, he⟩ := exists_compact_approx_eigen R Z n
    (by positivity : 0 < 1 / ((m : ℝ) + 1))
  obtain ⟨Ψ, hn, hd, hs, -⟩ := exists_separated_weyl_vector R Z n hlam m Φ hc h1 hi he
  exact ⟨Ψ, hn, hd, hs⟩

/-- A normalized sequence of Schwartz functions whose supports escape every ball is weakly null. -/
theorem weaklyNull_of_escaping_support {d : ℕ} (Ψ : ℕ → 𝓢(Space d, ℂ))
    (hnorm : ∀ m, ‖schwartzIncl volume (Ψ m)‖ = 1)
    (hΨs : ∀ m x, Ψ m x ≠ 0 → (m : ℝ) < ‖x‖) :
    ∀ g : SpaceDHilbertSpace d, Tendsto (fun m ↦ ⟪g, schwartzIncl volume (Ψ m)⟫_ℂ)
      atTop (𝓝 0) := by
  refine tendsto_inner_of_schwartz (C := 1) (fun m => (hnorm m).le) fun η => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η', hη'c, hη'U⟩ := (SchwartzMap.dense_hasCompactSupport (E := Space d)
    (F := ℂ)).exists_mem_open (isOpen_ball.preimage (schwartzIncl volume).continuous)
    ⟨η, (mem_ball_self hε : schwartzIncl volume η ∈ ball (schwartzIncl volume η) ε)⟩
  have hη'U' : ‖schwartzIncl volume η' - schwartzIncl volume η‖ < ε := by
    have : dist (schwartzIncl volume η') (schwartzIncl volume η) < ε := hη'U
    rwa [dist_eq_norm] at this
  obtain ⟨R0, hR0⟩ := hη'c.isCompact.isBounded.subset_closedBall 0
  refine ⟨⌈R0⌉₊, fun m hm => ?_⟩
  have hzero : ⟪schwartzIncl volume η', schwartzIncl volume (Ψ m)⟫_ℂ = 0 := by
    rw [inner_schwartzIncl_eq_integral]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [schwartzIncl_coe_ae (Ψ m)] with x hx
    rw [hx]
    by_cases h0 : Ψ m x = 0
    · simp [h0]
    have hx1 := hΨs m x h0
    have hx2 : η' x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := hR0 h
      rw [mem_closedBall, dist_zero_right] at this
      have : (⌈R0⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
      linarith [Nat.le_ceil R0]
    simp [hx2]
  have e : ⟪schwartzIncl volume η, schwartzIncl volume (Ψ m)⟫_ℂ =
      ⟪schwartzIncl volume η - schwartzIncl volume η', schwartzIncl volume (Ψ m)⟫_ℂ := by
    rw [inner_sub_left, hzero, sub_zero]
  rw [dist_zero_right, e]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [hnorm, mul_one, norm_sub_rev]
  exact hη'U'

/-- **F2: the upper HVZ inclusion.** For the molecule with `n + 1` electrons, every `λ ≥ E_n` is
in the essential spectrum of the Hamiltonian. -/
theorem hvz_upper (n : ℕ) {lam : ℝ} (hlam : molEnergy n R Z ≤ lam) :
    lam ∈ PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum
      (isSelfAdjoint_molecule R Z (n + 1)) := by
  have hQ := molecule_potential R Z (n + 1)
  choose Ψ hΨ1 hΨe hΨs using exists_weyl_vector R Z n hlam
  have hmem : ∀ m, schwartzIncl volume (Ψ m) ∈
      (molecule (n + 1) R Z).hamiltonianOperator.closure.domain := fun m =>
    (LinearPMap.le_closure _).1 ((molecule (n + 1) R Z).mem_hamiltonian_domain_schwartz _ hQ (Ψ m))
  have hnorm : ∀ m, ‖schwartzIncl volume (Ψ m)‖ = 1 := fun m => by
    have := norm_schwartzIncl_sq (Ψ m)
    rw [hΨ1] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.mem_essSpectrum_of_seq _ lam
    (fun m => schwartzIncl volume (Ψ m)) hmem ?_ ?_ ?_
  · simp_rw [hnorm]; exact tendsto_const_nhds
  · exact weaklyNull_of_escaping_support Ψ hnorm hΨs
  · have hcl : ∀ m, (molecule (n + 1) R Z).hamiltonianOperator.closure
        ⟨schwartzIncl volume (Ψ m), hmem m⟩ = (molecule (n + 1) R Z).hamiltonianOperator
          ((molecule (n + 1) R Z).schwartzDom _ hQ (Ψ m)) := fun m =>
      ((LinearPMap.le_closure _).2 rfl).symm
    simp_rw [hcl]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => hΨe m) ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (3 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    ring

end Main

end QM.Schrodinger.HVZ
