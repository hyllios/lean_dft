/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffInitial
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinExistence
import DFT.Continuum.Torus.TimeDependent.Density.Spin.GalerkinTime
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffUniform
import DFT.Continuum.Torus.TimeDependent.Density.Spin.Compactness

/-!
# An actual spin cutoff sequence on one common time interval

## Main results

* `spin_galerkin_family` constructs the family with its compactness witness,
  shared field equation and time-integrated H² bound.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Topology MeasureTheory

variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The prelimit data of the entangled spin inverse construction. Every
cutoff uses the canonical feedback and the same plane waves on all spin labels. -/
structure SpinPlaneFamily (v : Fn D) (ρ ρ' ρ'' : ℝ → Fn D) (T τ B : ℝ) (fermi : Bool)
    (f : (Fin N → σ) → Wf N D)
    (ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n))
    (V W : ℕ → ℝ → Fn D) (φ : ℕ → ℕ) (y : ℝ → (Fin N → σ) → Wf N D) : Prop where
  strictMono : StrictMono φ
  initial_mode : ∀ i p, Tendsto (fun n => spinPlaneOrb ψ n 0 i p) atTop (𝓝 (f i p))
  normalized : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∑ i, normL2SqN (spinPlaneOrb ψ n t i) = 1
  exchange : ∀ n, ∀ t ∈ Icc 0 T, SpinExchange fermi (spinPlaneOrb ψ n t)
  ode : ∀ n i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ n i)
    (nxLin v (nxS n) (W n t) (ψ n i t)) (Icc 0 T) t
  rhs_continuous : ∀ n i, ContinuousOn (fun t => nxLin v (nxS n) (W n t) (ψ n i t)) (Icc 0 T)
  elliptic : ∀ n, ∀ t ∈ Icc 0 τ, IsReal (V n t) ∧
    IsSpinVPsi v (ρ t) (ρ'' t) (spinPlaneOrb ψ n t) (V n t)
  feedback : ∀ n, ∀ t ∈ Icc 0 τ, W n t = V n t - spinPlaneCurrent ψ n t - ρ' t
  field : ∀ n, ContHs 2 (W n) τ
  field_coeff : ∀ n q, ContinuousOn (fun t => W n t q) (Icc 0 τ)
  state : ∀ n i, ∀ t ∈ Icc 0 τ,
    MemH12 (spinPlaneOrb ψ n t i) ∧ normH12Sq (spinPlaneOrb ψ n t i) ≤ B ∧
    MemHsN 2 (spinPlaneOrb ψ n t i) ∧ normHsSqN 2 (spinPlaneOrb ψ n t i) ≤ B
  lipschitz : ∀ n i, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
    normL2SqN (spinPlaneOrb ψ n t i - spinPlaneOrb ψ n s i) ≤ B * |t-s|^2
  field_bound : ∀ n, ∀ t ∈ Icc 0 τ, normL2Sq (W n t) ≤ B
  integrable : ∀ n, IntervalIntegrable (fun t => normHsSq 2 (W n t)) volume 0 τ
  integrated : ∀ n, (∫ t in (0:ℝ)..τ, normHsSq 2 (W n t)) ≤ B
  current_bound : ∀ n, (∫ t in (0:ℝ)..τ, normHsSq 2 (spinPlaneCurrent ψ n t)) ≤ B
  compact : ∀ i, OrbitalCompactLimit τ B B (fun n t => spinPlaneOrb ψ n t i) φ (fun t => y t i)

/-- Common projected evolution of the normalized spinor on a cofinal tail.
At finitely many earlier cutoffs one may use the zero initial vector. -/
theorem spin_galerkin_family (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (d : SpinFieldData ρ ρ' ρ'' T c)
    {fermi : Bool} (f : (Fin N → σ) → Wf N D) (hs : SpinExchange fermi f)
    (h₂ : ∀ i, MemHsN 2 (f i)) (hm : ∀ i, MemH12 (f i))
    (h₁ : ∑ i, normL2SqN (f i) = 1) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ (0 : ℝ), ∃ (ψ : (n : ℕ) → (Fin N → σ) → ℝ → NxE (nxS (N := N) (D := D) n))
      (V W : ℕ → ℝ → Fn D) (φ : ℕ → ℕ) (y : ℝ → (Fin N → σ) → Wf N D),
      SpinPlaneFamily v ρ ρ' ρ'' T τ B fermi f ψ V W φ y := by
  classical
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (spinCutoffInitial_bounds hs h₂ hm h₁)
  let a n : SpinCutoffSpace (Fin N → σ) (nxS (N := N) (D := D) n) :=
    if m₀ ≤ n then spinCutoffInitial n f else 0
  have zeroExt (n : ℕ) (i : Fin N → σ) :
      spinCutoffExt (nxS (N := N) (D := D) n) 0 i = 0 := by
    ext p; by_cases h : p ∈ nxS n <;> simp [spinCutoffExt,nxExt,h]
  have hae n : SpinExchange fermi (spinCutoffExt (nxS n) (a n)) := by
    by_cases hn : m₀ ≤ n
    · simpa only [a,ite_eq_left hn] using (hm₀ n hn).2.2.1
    · simp only [a,ite_eq_right hn]
      intro π i p
      rw [zeroExt,zeroExt]; simp
  have hunit n : ‖a n‖ ≤ 1 := by
    by_cases hn : m₀ ≤ n
    · simpa only [a,ite_eq_left hn] using (hm₀ n hn).2.1.le
    · simp [a,hn]
  let I₀ := 4 * ∑ i, (normHsSqN 2 (f i)+normH12Sq (f i))
  have him i : 0 ≤ normHsSqN 2 (f i)+normH12Sq (f i) :=
    add_nonneg (ne_normHsSqN_nonneg _ _) (normH12Sq_nonneg' (hm i))
  have hI₀ : 0 ≤ I₀ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => him i)
  have hi n i : normHsSqN 2 (spinCutoffExt (nxS n) (a n) i) ≤ I₀ ∧
      normH12Sq (spinCutoffExt (nxS n) (a n) i) ≤ I₀ := by
    by_cases hn : m₀ ≤ n
    · obtain ⟨hx,hy⟩ := (hm₀ n hn).2.2.2 i
      have hsum := Finset.single_le_sum (s := Finset.univ)
        (fun i _ => him i) (Finset.mem_univ i)
      simp only [a,ite_eq_left hn,I₀]
      have hHs := (le_add_of_nonneg_right (normH12Sq_nonneg' (hm i))).trans hsum
      have hH12 := (le_add_of_nonneg_left (ne_normHsSqN_nonneg 2 (f i))).trans hsum
      exact ⟨hx.trans (mul_le_mul_of_nonneg_left hHs (by norm_num)),
        hy.trans (mul_le_mul_of_nonneg_left hH12 (by norm_num))⟩
    · simp only [a,ite_eq_right hn,zeroExt]
      simpa [normHsSqN,normH12Sq] using And.intro hI₀ hI₀
  choose z hinit hode hvel hnorm hsym _ using fun n =>
    spin_galerkin_exists hD hv d (nxS n) (nx_permInv_nxS n) (a n) (hae n)
  let ψ n i t := z n t i
  let x := spinPlaneOrb ψ
  let V n t := spinEllipticField v (ρ t) (ρ'' t) (x n t)
  let W n t := spinCutoffField v ρ ρ' ρ'' T (nxS n) t (z n t)
  have hsp n t i : NxSupp (nxS n) (x n t i) := nx_supp_ext _
  have hfield n t (ht : t ∈ Icc 0 T) := spinEllipticField_spec hD hv d (x n t)
    (fun i => (hsp n t i).memH12) ht
  have hW n t (ht : t ∈ Icc 0 T) : W n t = V n t - spinPlaneCurrent ψ n t - ρ' t := by
    simp only [W,V,spinCutoffField,nx_clamp_of_mem ht]
    rfl
  have hd n i t (ht : t ∈ Icc 0 T) : HasDerivWithinAt (ψ n i)
      (nxLin v (nxS n) (W n t) (ψ n i t)) (Icc 0 T) t := spin_cutoff_component i (hode n t ht)
  have zeroOrb n i : x n 0 i = spinCutoffExt (nxS n) (a n) i := by
    change nxExt (nxS n) (z n 0 i) = _
    rw [hinit]
    rfl
  have hm' n t (ht : t ∈ Icc 0 T) i : normL2SqN (x n t i) ≤ 1 := by
    rw [show normL2SqN (x n t i) = ‖z n t i‖^2 from (nx_norm_sq _).symm]
    have h := (PiLp.norm_apply_le (z n t) i).trans ((hnorm n t ht).le.trans (hunit n))
    simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨τ,hτ,B,hB,hb⟩ := spin_cutoff_uniform hD hv d.time_pos d.lower_pos d.trajectory d.positive
    hI₀ ψ V W fermi (fun n i => by
      change normHsSqN 2 (x n 0 i) ≤ I₀ ∧ normH12Sq (x n 0 i) ≤ I₀
      rw [zeroOrb]; exact hi n i) hm' hsym (fun n t ht =>
      ⟨(hfield n t ht).2,
        (hfield n t ht).1.sub ((InD.isReal_deriv d.time_pos d.trajectory d.real t ht).1),
        (hW n t ht).trans (sub_right_comm _ _ _)⟩) hd
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have time n := spin_cutoff_time_regular hD hv d hτ (nxS n) (z n)
    (fun t ht => ((hode n t (hsub ht)).mono hsub).continuousWithinAt)
  obtain ⟨φ,hφ,hy⟩ := spin_compactness (fun _ : Fin N → σ => B) (fun _ => B) (fun i n t => x n t i)
    (fun i n t ht => ⟨(hsp n t i).memHsN 2,((hb n).1 t ht).2 i |>.1⟩)
    (fun i n t ht => ⟨(hsp n t i).memH12,((hb n).1 t ht).2 i |>.2⟩) (fun i n => (hb n).2.1 i)
  choose y hy using hy
  refine ⟨τ,hτ,B,hB,ψ,V,W,φ,(fun t i => y i t),hφ,?_,?_,hsym,hd,?_,
    fun n t ht => hfield n t (hsub ht),fun n t ht => hW n t (hsub ht),fun n => (time n).2,?_,
    fun n i t ht => ⟨(hsp n t i).memH12,(((hb n).1 t ht).2 i).2,
      (hsp n t i).memHsN 2,(((hb n).1 t ht).2 i).1⟩,
    fun n => (hb n).2.1,fun n t ht => ((hb n).1 t ht).1,
    fun n => (time n).2.integrable_sq hτ.1.le,
    fun n => ((hb n).2.2 ((time n).1.integrable_sq hτ.1.le)).2 ((time n).2.integrable_sq hτ.1.le),
    fun n => ((hb n).2.2 ((time n).1.integrable_sq hτ.1.le)).1,hy⟩
  · intro i p
    apply ((spinCutoffInitial_converges h₂ hm h₁).2 i).2.2 p |>.congr'
    filter_upwards [eventually_ge_atTop m₀] with n hn
    rw [show spinPlaneOrb ψ n 0 i = spinCutoffExt _ (a n) i from zeroOrb n i]
    simp only [a,ite_eq_left hn]
  · filter_upwards [eventually_ge_atTop m₀] with n hn
    intro t ht
    have hnorm' : ‖z n t‖ = 1 := by rw [hnorm n t ht]; simp only [a,ite_eq_left hn,(hm₀ n hn).2.1]
    rw [← one_pow 2, ← hnorm',PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => (nx_norm_sq _).symm
  · intro n i
    let pr := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N → σ => NxE (nxS (N := N) (D := D) n)) i
    exact pr.continuous.comp_continuousOn (hvel n)
  · intro n q t ht
    exact tendsto_coeff (by filter_upwards [self_mem_nhdsWithin] with u hu
                            exact ((time n).2.1 u hu).sub ((time n).2.1 t ht)) ((time n).2.2 t ht) q

end DFT.Continuum.Torus.TimeDependent.Density
