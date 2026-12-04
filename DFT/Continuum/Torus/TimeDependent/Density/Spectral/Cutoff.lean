/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Pilot

/-!
# Spectral cutoffs for the interacting torus Hamiltonian

## Main results

For a sector eigenbasis at unshifted energies, the inclusive cutoffs are finite-rank orthogonal
projections, converge strongly, preserve the Hamiltonian graph, and satisfy the total-momentum
weighted range estimate of Lemma 3.6. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set Topology
open scoped InnerProductSpace lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

private theorem cutoff_coefficients (L : ℝ) (x : exchangeSector N D fermionic) :
    ⇑(b.energyProjection E hf L x).val =
      ∑ i ∈ (hf L).toFinset, (b.repr x i) • (⇑(b i).val : Wf N D) := by
  rw [b.energyProjection_apply E hf]
  let coeff : exchangeSector N D fermionic →ₗ[ℂ] Wf N D :=
    { toFun := fun z => z.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change coeff (∑ i ∈ (hf L).toFinset, b.repr x i • b i) = _
  simp only [map_sum, map_smul]
  rfl

private theorem cutoff_hs_smul {a : Wf N D} (c : ℂ) (ha : MemHsN 2 a) :
    MemHsN 2 (c • a) ∧ normHsSqN 2 (c • a) = ‖c‖ ^ 2 * normHsSqN 2 a := by
  have hw (p) : (1 + kSqN p ^ 2) * ‖(c • a) p‖ ^ 2 =
      ‖c‖ ^ 2 * ((1 + kSqN p ^ 2) * ‖a p‖ ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    ring
  refine ⟨(ha.mul_left _).congr fun p => (hw p).symm, ?_⟩
  rw [normHsSqN, tsum_congr hw, tsum_mul_left, normHsSqN]

private theorem cutoff_hs_add {a d : Wf N D} (ha : MemHsN 2 a) (hd : MemHsN 2 d) :
    MemHsN 2 (a + d) ∧ normHsSqN 2 (a + d) ≤ 2 * normHsSqN 2 a + 2 * normHsSqN 2 d := by
  obtain ⟨hn, heq⟩ := cutoff_hs_smul (-1) hd
  simpa using And.intro (ne_memHsN_sub ha hn) (ne_normHsSqN_sub_le ha hn |>.trans_eq
    (by rw [heq]; simp))

private theorem cutoff_sum_control {J : Type*} (S : Finset J) (v : J → Wf N D)
    (hv : ∀ i ∈ S, MemHsN 2 (v i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : J → ℂ) (A : ℝ), (∀ i ∈ S, ‖c i‖ ≤ A) →
      MemHsN 2 (∑ i ∈ S, c i • v i) ∧
      normHsSqN 2 (∑ i ∈ S, c i • v i) ≤ C * A ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ A _ => by simp [MemHsN, normHsSqN, sq_nonneg A]⟩
  | @insert i S hi ih =>
    obtain ⟨C, hC, hb⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    have hvi := hv i (Finset.mem_insert_self i S)
    refine ⟨2 * normHsSqN 2 (v i) + 2 * C, by
      have := ne_normHsSqN_nonneg 2 (v i); positivity, ?_⟩
    intro c A hA
    obtain ⟨hm, hnorm⟩ := hb c A (fun j hj => hA j (Finset.mem_insert_of_mem hj))
    obtain ⟨hi', heq⟩ := cutoff_hs_smul (c i) hvi
    obtain ⟨hadd, hle⟩ := cutoff_hs_add hi' hm
    rw [Finset.sum_insert hi]
    refine ⟨hadd, hle.trans ?_⟩
    rw [heq]
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hA i (Finset.mem_insert_self i S)) 2)
      (ne_normHsSqN_nonneg 2 (v i))
    nlinarith

private theorem cutoff_ham_sum (hV : VeeAssumption Vee) {J : Type*} (S : Finset J)
    (v : J → Wf N D) (hv : ∀ i ∈ S, MemHsN 2 (v i)) :
    hamAct Vee 0 (∑ i ∈ S, v i) = ∑ i ∈ S, hamAct Vee 0 (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hamAct_smul Vee 0 (0 : ℂ) (0 : Wf N D)
  | @insert i S hi ih =>
    have hvS j hj := hv j (Finset.mem_insert_of_mem hj)
    obtain ⟨_, _, hb⟩ := cutoff_sum_control S v hvS
    have hm : MemHsN 2 (∑ j ∈ S, v j) := by
      simpa using (hb (fun _ => 1) 1 (by simp)).1
    have hn := (cutoff_hs_smul (-1) hm).1
    have heq := ne_ham0_sub hV (hv i (Finset.mem_insert_self _ _)) hn
    rw [hamAct_smul] at heq
    simpa [Finset.sum_insert hi, ih hvS] using heq

private theorem cutoff_inner (x y : exchangeSector N D fermionic) :
    inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

/-- Unshifted energy cutoffs are finite-rank orthogonal projections converging strongly to one. -/
theorem spectralCutoff_projection :
    (∀ L, (b.energyProjection E hf L).IsSymmetricProjection ∧
      FiniteDimensional ℂ (b.energyProjection E hf L).range) ∧
    ∀ x, Tendsto (fun L => b.energyProjection E hf L x) atTop (𝓝 x) := by
  constructor
  · intro L
    let := b.finiteDimensional_energySubspace E L (hf L)
    change (b.energySubspace E L).starProjection.IsSymmetricProjection ∧ _
    refine ⟨(b.energySubspace E L).isSymmetricProjection_starProjection, ?_⟩
    change FiniteDimensional ℂ (b.energySubspace E L).starProjection.range
    rw [Submodule.range_starProjection]
    infer_instance
  · exact b.tendsto_energyProjection E hf

include he in
/-- The image lies in the H² domain and the cutoff commutes with H₀ on that domain. -/
theorem spectralCutoff_graph (hV : VeeAssumption Vee) (L : ℝ) :
    (∀ x, MemHsN 2 (b.energyProjection E hf L x).val) ∧
    ∀ x y : exchangeSector N D fermionic, MemHsN 2 x.val → hamAct Vee 0 x.val = y.val →
      hamAct Vee 0 (b.energyProjection E hf L x).val = (b.energyProjection E hf L y).val := by
  classical
  let S := (hf L).toFinset
  let v (i : ι) : Wf N D := (b i).val
  have hv i : MemHsN 2 (v i) := (he i).1
  obtain ⟨_, _, hb⟩ := cutoff_sum_control S v (fun i _ => hv i)
  have hcoeff (x : exchangeSector N D fermionic) (i : ι) : ‖b.repr x i‖ ≤ ‖x‖ := by
    rw [b.repr_apply_apply]
    simpa [b.orthonormal.1] using norm_inner_le_norm (𝕜 := ℂ) (b i) x
  constructor
  · intro x
    rw [cutoff_coefficients]
    exact (hb (b.repr x) ‖x‖ (fun i _ => hcoeff x i)).1
  · intro x y hx hy
    rw [cutoff_coefficients, cutoff_coefficients, cutoff_ham_sum hV _ _
      (fun i _ => (cutoff_hs_smul _ (hv i)).1)]
    apply Finset.sum_congr rfl
    intro i _
    have h : innerN (b i).val y.val = (E i : ℂ) * innerN (b i).val x.val := by
      rw [← hy, ne_ham0_sym hV (he i).1 hx, (he i).2, ne_inner_smul_left, Complex.conj_ofReal]
    rw [hamAct_smul, (he i).2, smul_smul, b.repr_apply_apply, b.repr_apply_apply,
      cutoff_inner, cutoff_inner, h, mul_comm]

/-- A kinetic-energy bound for each nonzero total-momentum slice of one eigenvector. -/
private theorem eigenvector_totalMom_bounded (hV : VeeAssumption Vee) {ψ : Wf N D}
    (hψ : MemHsN 2 ψ) {energy : ℝ} (hEig : hamAct Vee 0 ψ = (energy : ℂ) • ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ψ p ≠ 0 → kSq (totalMom p) ≤ B := by
  classical
  obtain ⟨C, hC, hVb⟩ := ne_veeAct_bound (N := N) hV
  let B := (N : ℝ) * (2 * (energy + (2 + C)))
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro p hp
  let q := totalMom p
  let g (q' : Mom D) : ℝ := if q' = q then 1 else 0
  let u := rgMul g ψ
  have hu : MemHsN 2 u :=
    (rg_rgMul_weighted (G := 1) (g := g) (fun q' => by simp [g]; split <;> norm_num)
      (w := fun p => 1 + kSqN p ^ 2) (fun p => by positivity) hψ).1
  have hup : u p ≠ 0 := by simpa [u, rgMul, g, q] using hp
  have hu0 : 0 < normL2SqN u :=
    (sq_pos_of_pos (norm_pos_iff.mpr hup)).trans_le
      (hu.memL2N.le_tsum p (fun j _ => sq_nonneg _))
  have heu : hamAct Vee 0 u = (energy : ℂ) • u := by
    have h := rg_hamK_rgMul Vee 0 g ψ
    simpa only [hamK, Complex.ofReal_zero, zero_smul, add_zero, hEig, rgMul_smul, u] using h
  have hupper := (ne_klmn hC hVb hu).2
  rw [heu, ne_inner_smul_right, ne_inner_self, ← Complex.ofReal_mul, Complex.ofReal_re] at hupper
  have hu1 := (ne_memHsN_one hu).1
  have hpt (j : Fin N → Mom D) :
      kSq q * ‖u j‖ ^ 2 ≤ N * ((1 + kSqN j ^ 1) * ‖u j‖ ^ 2) := by
    by_cases h : totalMom j = q
    · rw [← mul_assoc, pow_one]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← h]
      exact (kSq_totalMom_le j).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    · simp [u, rgMul, g, h]
  have hlower := (hu.memL2N.mul_left (kSq q)).tsum_le_tsum hpt (hu1.mul_left (N : ℝ))
  rw [tsum_mul_left, tsum_mul_left] at hlower
  change kSq q * normL2SqN u ≤ N * normHsSqN 1 u at hlower
  have hq : kSq q * normL2SqN u ≤ B * normL2SqN u := by
    refine hlower.trans ((mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg N)).trans_eq ?_)
    dsimp [B]
    ring
  exact ((le_of_mul_le_mul_right hq hu0)).trans (le_max_right _ _)

/-- Weighting the total momentum of an eigenvector preserves its H² domain. -/
private theorem eigenvector_weighted_h2 (hV : VeeAssumption Vee) {ψ : Wf N D}
    (hψ : MemHsN 2 ψ) {energy : ℝ} (hEig : hamAct Vee 0 ψ = (energy : ℂ) • ψ) (s : ℝ) (hs : 0 ≤ s) :
    MemHsN 2 (rgMul (fun q => (1 + kSq q) ^ (s / 2)) ψ) := by
  obtain ⟨B, hB, hb⟩ := eigenvector_totalMom_bounded hV hψ hEig
  let G := (1 + B) ^ (s / 2)
  let g (q : Mom D) := (1 + kSq q) ^ (s / 2)
  have hnonneg (q : Mom D) : 0 ≤ g q := by
    exact Real.rpow_nonneg (by linarith [kSq_nonneg q]) _
  have hG : 0 ≤ G := Real.rpow_nonneg (by linarith) _
  have hcap (q : Mom D) : |min (g q) G| ≤ G := by
    rw [abs_of_nonneg (le_min (hnonneg q) hG)]
    exact min_le_right _ _
  have heq : rgMul g ψ = rgMul (fun q => min (g q) G) ψ := by
    funext p
    by_cases h : ψ p = 0
    · simp [rgMul, h]
    · have hle : g (totalMom p) ≤ G :=
        Real.rpow_le_rpow (by linarith [kSq_nonneg (totalMom p)]) (by linarith [hb p h])
          (by positivity)
      simp [rgMul, min_eq_left hle]
  change MemHsN 2 (rgMul g ψ)
  rw [heq]
  exact (rg_rgMul_weighted hcap (w := fun p => 1 + kSqN p ^ 2) (fun p => by positivity) hψ).1

include he in
/-- The full H² norm after weighting the *total* momentum is bounded on each finite cutoff. -/
theorem spectralCutoff_weighted_range (hV : VeeAssumption Vee) (L s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (b.energyProjection E hf L).range,
      let Φ := rgMul (fun q => (1 + kSq q) ^ (s / 2)) x.val
      MemHsN 2 Φ ∧ normHsSqN 2 Φ ≤ C * ‖x‖ ^ 2 := by
  classical
  let S := (hf L).toFinset
  let g (q : Mom D) := (1 + kSq q) ^ (s / 2)
  let v (i : ι) : Wf N D := rgMul g (b i).val
  have hv (i : ι) : MemHsN 2 (v i) := eigenvector_weighted_h2 hV (he i).1 (he i).2 s hs
  obtain ⟨C, hC, hctrl⟩ := cutoff_sum_control S v (fun i _ => hv i)
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hfix : b.energyProjection E hf L x = x := by
    let := b.finiteDimensional_energySubspace E L (hf L)
    change x ∈ (b.energySubspace E L).starProjection.range at hx
    rw [Submodule.range_starProjection] at hx
    exact (b.energySubspace E L).starProjection_eq_self_iff.mpr hx
  have hweighted : rgMul g x.val = ∑ i ∈ S, b.repr x i • v i := by
    let M : Wf N D →ₗ[ℂ] Wf N D :=
      { toFun := rgMul g
        map_add' := fun u w => by funext p; simp [rgMul, mul_add]
        map_smul' := fun c u => rgMul_smul g c u }
    have hrepr := cutoff_coefficients b E hf L x
    rw [hfix] at hrepr
    change M (⇑x.val) = _
    rw [hrepr, map_sum]
    simp only [map_smul]
    rfl
  change MemHsN 2 (rgMul g x.val) ∧ normHsSqN 2 (rgMul g x.val) ≤ C * ‖x‖ ^ 2
  rw [hweighted]
  apply hctrl (b.repr x) ‖x‖
  intro i _
  rw [b.repr_apply_apply]
  simpa [b.orthonormal.1] using norm_inner_le_norm (𝕜 := ℂ) (b i) x

end DFT.Continuum.Torus.TimeDependent.Density
