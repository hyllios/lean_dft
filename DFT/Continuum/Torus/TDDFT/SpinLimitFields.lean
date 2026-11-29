/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpinFeedbackDifference
import DFT.Continuum.Torus.TDDFT.SpinCutoffField
import DFT.Continuum.Torus.TDDFT.SpinCompactness
import DFT.Continuum.Torus.TDDFT.SpinReproduction
import ForMathlib.Analysis.Fourier.TorusSobolevWeakLimit

/-!
# The limit of finite-spin feedback fields

The shared field is an elliptic solution of the summed source. Its L²
stability identifies the Bochner weak H² limit of the genuine cutoff fields.
-/

namespace DFT.Continuum.Torus.TDDFT

open Set Filter MeasureTheory Topology
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

private theorem limit_coeff {α : Type*} {l : Filter α} {f : α → Fn D} {g : Fn D}
    (hm : ∀ᶠ i in l, MemL2 (f i - g))
    (hc : Tendsto (fun i => normL2Sq (f i - g)) l (𝓝 0)) (q : Mom D) :
    Tendsto (fun i => f i q) l (𝓝 (g q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := hc.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hm] with i hi
  exact Real.le_sqrt_of_sq_le (hi.le_tsum q fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1400000 in -- Combine the finite spin trace and the Bochner weak limit.
/-- The self-consistent field of a compact finite-spin limit inherits the
time-integrated H² bound of the physical, jointly coupled approximants. -/
theorem spin_limit_fields {v : Fn D} (hD : D ≤ 3) (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T τ c B : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    (hτ : τ ∈ Ioc 0 T) (hB : 0 ≤ B) (x : ℕ → ℝ → (Fin N → σ) → Wf N D)
    (y : ℝ → (Fin N → σ) → Wf N D) (V : ℕ → ℝ → Fn D) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hx : ∀ n i, ∀ t ∈ Icc 0 τ, MemH12 (x n t i) ∧ normH12Sq (x n t i) ≤ B ∧ MemHsN 2 (x n t i))
    (hy : ∀ i, OrbitalCompactLimit τ B B (fun n s => x n s i) φ (fun t => y t i))
    (hV : ∀ n, ∀ t ∈ Icc 0 τ, IsSpinVPsi v (ρ t) (ρ'' t) (x n t) (V n t))
    (A : ℕ → ℝ → Fn D) (hA : ∀ n, ∀ t ∈ Icc 0 τ, A n t = V n t - ∑ i, divCurrent (x n t i) - ρ' t)
    (ha : ∀ n, ∀ t ∈ Icc 0 τ, MemHs 2 (A n t))
    (hc : ∀ n q, ContinuousOn (fun t => A n t q) (Icc 0 τ))
    (hi : ∀ n, IntervalIntegrable (fun t => normHsSq 2 (A n t)) volume 0 τ)
    (hb : ∀ n, (∫ t in (0 : ℝ)..τ, normHsSq 2 (A n t)) ≤ B) :
    let Z := fun t => spinEllipticField v (ρ t) (ρ'' t) (y t)
    let W := spinNlsPot Z ρ' y
    (∀ t ∈ Icc 0 τ, IsReal (Z t) ∧ IsSpinVPsi v (ρ t) (ρ'' t) (y t) (Z t)) ∧
      (∀ t ∈ Icc 0 τ, MemL2 (W t)) ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
      (∀ t ∈ Icc 0 τ, Tendsto (fun n => normL2Sq (A (φ n) t - W t)) atTop (𝓝 0)) ∧
      (∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (A n t) ≤ M) ∧
      BddHs 2 Z τ ∧ (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ B := by
  classical
  let Z (t : ℝ) := spinEllipticField v (ρ t) (ρ'' t) (y t)
  let W := spinNlsPot Z ρ' y
  let P (t : ℝ) (a : (Fin N → σ) → Wf N D) := spinEllipticField v (ρ t) (ρ'' t) a
  let U (t : ℝ) (a : (Fin N → σ) → Wf N D) := P t a - ∑ i, divCurrent (a i) - ρ' t
  have heq (t : ℝ) : W t = U t (y t) := by
    simp only [W,spinNlsPot,Z,U,P,Finset.sum_neg_distrib]; abel
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hys i t (ht : t ∈ Icc 0 τ) : MemH12 (y t i) ∧ normH12Sq (y t i) ≤ B ∧ MemHsN 2 (y t i) :=
    ⟨((hy i).mixed t ht).1,((hy i).mixed t ht).2,((hy i).h2 t ht).1⟩
  have hZ t (ht : t ∈ Icc 0 τ) := spinEllipticField_spec hD hv d (y t) (fun i => (hys i t ht).1) (sub ht)
  obtain ⟨K,hK,hstab⟩ := spin_feedback_difference (σ := σ) (N := N) hD hv d hB
  obtain ⟨M,hM,hbound⟩ := spin_cutoff_field_bounds (σ := σ) (N := N) hD hv d.lower_pos
    d.trajectory d.positive hB
  have hρ := d.trajectory.2.2.1
  obtain ⟨R,hR⟩ := hρ.bdd
  have hbZ (t : ℝ) (ht : t ∈ Icc 0 τ) := hbound t (sub ht) (y t) (Z t)
    (fun i => ⟨(hys i t ht).1,(hys i t ht).2.1⟩) (hZ t ht).2
  have hZbound : BddHs 2 Z τ := by
    refine ⟨2*M+2*R,fun t ht => ⟨(hZ t ht).2.1,?_⟩⟩
    have he : Z t - (Z t - ρ' t) = ρ' t := by abel
    have h := tsum_weighted_le (a := Z t) (b := Z t - ρ' t)
      (fun p => by positivity [kSq_nonneg p]) (hZ t ht).2.1
      ((hZ t ht).2.1.sub (hρ.1 t (sub ht))) (by rw [he]; exact hρ.1 t (sub ht))
    rw [he] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hbZ t ht).1 zero_le_two)
      (mul_le_mul_of_nonneg_left (hR t (sub ht)).2 zero_le_two))
  have hmU t (ht : t ∈ Icc 0 T) a (ham : ∀ i, MemH12 (a i)) : MemL2 (U t a) := by
    obtain ⟨_,_,hj⟩ := du_divCurrent_bound (N := N) hD
    have hm : MemL2 (∑ i, divCurrent (a i)) := by
      suffices hh : ∀ S : Finset (Fin N → σ), MemL2 (∑ i ∈ S, divCurrent (a i)) from hh _
      intro S
      induction S using Finset.induction_on with
      | empty => simp [MemL2]
      | insert i S hi ih => simpa only [Finset.sum_insert hi] using qb_memL2_add (hj _ (ham i)).1.memL2 ih
    exact qb_memL2_sub (qb_memL2_sub (spinEllipticField_spec hD hv d a ham ht).2.1.memL2 hm)
      (hρ.1 t ht).memL2
  have hmW t (ht : t ∈ Icc 0 τ) : MemL2 (W t) := heq t ▸ hmU t (sub ht) _ (fun i => (hys i t ht).1)
  have hAuniform (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) : normL2Sq (A n t) ≤ M := by
    rw [hA n t ht]
    convert (hbound t (sub ht) (x n t) (V n t)
      (fun i => ⟨(hx n i t ht).1,(hx n i t ht).2.1⟩) (hV n t ht)).2 using 1
    congr 1
    abel
  have hconv (t : ℝ) (ht : t ∈ Icc 0 τ) :
      Tendsto (fun n => normL2Sq (A (φ n) t - W t)) atTop (𝓝 0) := by
    have hs (i : Fin N → σ) : Tendsto (fun n => normH11Sq (x (φ n) t i-y t i)) atTop (𝓝 0) := by
      apply tendsto_order.2
      exact ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (normH11Sq_nonneg' _),
        fun ε hε => ((hy i).uniform ε hε).mono fun _ h => h t ht⟩
    have hl := (tendsto_finsetSum Finset.univ (fun i _ => hs i)).const_mul K
    simp only [Finset.sum_const_zero,mul_zero] at hl
    apply squeeze_zero (fun _ => nx_normL2Sq_nonneg _) _ hl
    intro n
    rw [hA _ _ ht,heq]
    exact (hstab t (sub ht) _ _ _ _ (fun i => hx (φ n) i t ht) (fun i => hys i t ht)
      (hV (φ n) t ht) (hZ t ht).2).2
  have hcont t (ht : t ∈ Icc 0 τ) :
      Tendsto (fun s => normL2Sq (W s - W t)) (𝓝[Icc 0 τ] t) (𝓝 0) := by
    let z := y t
    let E (s : ℝ) := P s z
    have hz i := (hys i t ht).1
    have hcE := spin_field_continuous hD hv d.lower_pos d.trajectory d.positive hτ
      (fun _ => z) (V := E) (fun i => ⟨fun _ _ => hz i, fun _ _ => by
        simpa [normH12Sq] using (tendsto_const_nhds (x := (0 : ℝ)))⟩)
      (fun s hs => (spinEllipticField_spec hD hv d z hz (sub hs)).2)
    have hdata := (hρ.2 t (sub ht)).mono_left (nhdsWithin_mono t sub)
    have htime := ((hcE.2 t ht).const_mul 2).add (hdata.const_mul 2)
    simp only [mul_zero,add_zero] at htime
    have hr : Tendsto (fun s => normL2Sq (U s z-U t z)) (𝓝[Icc 0 τ] t) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) _ htime
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hh : U s z - U t z = (E s-E t) - (ρ' s-ρ' t) := by dsimp only [U,E]; abel
      rw [hh]
      have he := (hcE.1 s hs).sub (hcE.1 t ht)
      have hρ' := (hρ.1 s (sub hs)).sub (hρ.1 t (sub ht))
      exact (nx_normL2Sq_sub_le2 he.memL2 hρ'.memL2).trans
        (add_le_add (mul_le_mul_of_nonneg_left (nx_normL2Sq_le_H2 he) zero_le_two)
          (mul_le_mul_of_nonneg_left (nx_normL2Sq_le_H2 hρ') zero_le_two))
    have hl := ((tendsto_finsetSum Finset.univ (fun i _ => (hy i).continuous_mixed t ht)).const_mul K).const_mul 2
    have hh := hl.add (hr.const_mul 2)
    simp only [Finset.sum_const_zero,mul_zero,add_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) _ hh
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [heq s,heq t]
    have he := spinEllipticField_spec hD hv d z hz (sub hs)
    have hdiff := hstab s (sub hs) (y s) z _ _ (fun i => hys i s hs) (fun i => hys i t ht)
      (hZ s hs).2 he.2
    have hmid := qb_memL2_sub (hmU s (sub hs) z hz) (hmU t (sub ht) z hz)
    exact (nx_normL2Sq_sub_le hdiff.1 hmid).trans (add_le_add
      (mul_le_mul_of_nonneg_left hdiff.2 zero_le_two) le_rfl)
  obtain ⟨_, _, w, _, _, _, hid, hnorm⟩ := spectral_potential_weak_subsequence hτ.1.le
    (A := fun n => A (φ n)) (W := W) (fun n => ha (φ n)) (fun n => hc (φ n)) (fun t ht q =>
      limit_coeff (hφ.tendsto_atTop.eventually (Eventually.of_forall fun n =>
        qb_memL2_sub (ha n t ht).memL2 (hmW t ht))) (hconv t ht) q)
    (fun q => ⟨√M, fun n t ht => Real.le_sqrt_of_sq_le
      (((ha (φ n) t ht).memL2.le_tsum q fun _ _ => sq_nonneg _).trans (hAuniform (φ n) t ht))⟩)
    (fun n => hi (φ n)) (fun n => hb (φ n))
  have hboundW := weak_potential_H2_bound (W := W) hτ.1.le w hid hnorm
  exact ⟨hZ,hmW,hcont,hconv,⟨M,hM,hAuniform⟩,hZbound,hboundW⟩

end DFT.Continuum.Torus.TDDFT
