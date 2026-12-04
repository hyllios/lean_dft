/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.CutoffFamily
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Compactness
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of the coupled ring trajectories

The wavefunction converges uniformly in the mixed H¹₁ norm. On the very same
subsequence both the uniform vector potential and the displacement converge uniformly.
The limiting initial state is obtained by strong convergence of the normalized
spectral projections.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Metric Filter Topology ForMathlib
open scoped BoundedContinuousFunction

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable {b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite} {w : Fn 1} {u : ℝ → Inputs}
variable {x₀ : exchangeSector N 1 fermionic} {a₀ τ C : ℝ}

private theorem CutoffFamily.coordinate_compact (f : CutoffFamily b E hf w u x₀ a₀ τ C)
    (hτ : 0 ≤ τ) (hC : 0 ≤ C) (l : ℕ → ℕ) :
    ∃ (σ : ℕ → ℕ) (v : ℝ → ℝ × ℝ), StrictMono σ ∧ ContinuousOn v (Icc 0 τ) ∧
      TendstoUniformlyOn (fun m t => (f.z (l (σ m)) t).2) v atTop (Icc 0 τ) := by
  classical
  let I := Icc (0 : ℝ) τ
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let c m t := (f.z (l m) t).2
  have hder m t (ht : t ∈ I) := ((f.flow (l m)).circulation t ht).prodMk ((f.flow (l m)).shift t ht)
  have hc m : ContinuousOn (c m) I := fun t ht => (hder m t ht).continuousWithinAt
  have lip m (s : I) (t : I) : dist (c m s) (c m t) ≤ C * dist s t := by
    have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C) (hder m)
      (fun t ht => max_le (f.velocity (l m) t ht).2.1 (f.velocity (l m) t ht).2.2)
      (convex_Icc 0 τ) t.prop s.prop
    simpa only [dist_eq_norm, Subtype.dist_eq] using k
  let F (m : ℕ) : I →ᵇ (ℝ × ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => c m t, continuousOn_iff_continuous_domRestrict.mp (hc m)⟩
  let A := range F
  have K : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (a₀,0) (C*τ))
      (isCompact_closedBall _ _)
    · intro g t hg
      obtain ⟨m, rfl⟩ := hg
      have b := lip m t ⟨0, left_mem_Icc.mpr hτ⟩
      have hi : c m 0 = (a₀,0) := congrArg Prod.snd (f.initial (l m))
      have d : dist t (⟨0,left_mem_Icc.mpr hτ⟩ : I) = (t : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.prop.1]
      change dist (c m t) (c m 0) ≤ _ at b
      rw [hi, d] at b
      exact b.trans (mul_le_mul_of_nonneg_left t.prop.2 hC)
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε/(C+1), by positivity, fun y hy i => ?_⟩
      obtain ⟨_, ⟨m, rfl⟩⟩ := i
      have q := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hy
      have lt : C * dist y x < ε := by nlinarith only [q, (dist_nonneg : 0 ≤ dist y x)]
      change dist (c m x) (c m y) < ε
      rw [dist_comm]
      exact (lip m y x).trans_lt lt
  obtain ⟨g, _, σ, hσ, lim⟩ := K.tendsto_subseq (x := F)
    (fun m => subset_closure (mem_range_self m))
  let v t := if h : t ∈ I then g ⟨t,h⟩ else 0
  have hv (x : I) : v x = g x := dite_eq_left x.prop
  have vc : ContinuousOn v I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact g.continuous.congr fun x => (hv x).symm
  refine ⟨σ, v, hσ, vc, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp lim) ε hε] with m hm t ht
  change dist (v t) (F (σ m) ⟨t,ht⟩) < ε
  rw [hv ⟨t,ht⟩, dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (⟨t,ht⟩ : I)).trans_lt hm

/-- A simultaneous strong limit of the state, circulation and displacement, with the
initial values and the unweighted and mixed Sobolev bounds of the approximations. -/
structure CutoffLimit (f : CutoffFamily b E hf w u x₀ a₀ τ C) where
  σ : ℕ → ℕ
  increasing : StrictMono σ
  state : ℝ → exchangeSector N 1 fermionic
  coord : ℝ → ℝ × ℝ
  strong : ∀ t ∈ Icc 0 τ, Tendsto (fun m => (f.z (σ m) t).1.val) atTop (𝓝 (state t))
  uniform : ∀ ε > 0, ∀ᶠ m in atTop, ∀ t ∈ Icc 0 τ,
    normH11Sq (⇑(f.z (σ m) t).1.val.val - ⇑(state t).val) < ε
  state_cont : ∀ t ∈ Icc 0 τ, Tendsto (fun s => normH11Sq (⇑(state s).val - ⇑(state t).val))
    (𝓝[Icc 0 τ] t) (𝓝 0)
  coord_cont : ContinuousOn coord (Icc 0 τ)
  coord_limit : TendstoUniformlyOn (fun m t => (f.z (σ m) t).2) coord atTop (Icc 0 τ)
  initial : state 0 = x₀ ∧ coord 0 = (a₀,0)
  normalized : ∀ t ∈ Icc 0 τ, ‖state t‖ = 1
  h2 : ∀ t ∈ Icc 0 τ, MemHsN 2 (state t).val ∧ normHsSqN 2 (state t).val ≤ C
  mixed : ∀ t ∈ Icc 0 τ, MemH12 (state t).val ∧ normH12Sq (state t).val ≤ C

set_option maxHeartbeats 900000 in -- Extract the joint subsequence in nested spectral subtypes.
/-- A uniformly bounded family of actual cutoff solutions has a joint limit. -/
theorem CutoffFamily.exists_limit (f : CutoffFamily b E hf w u x₀ a₀ τ C)
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
    (hw : VeeAssumption w) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (h₀ : ‖x₀‖ = 1) :
    Nonempty (CutoffLimit f) := by
  let z m t := (f.z m t).1.val
  have dom m := (spectral_current_control b E hf (f.L m) he (by decide) hw).choose_spec.2
  have h2 m t (ht : t ∈ Icc 0 τ) := And.intro (dom m (f.z m t).1).1 (f.norms m t ht).2
  have hm m t (ht : t ∈ Icc 0 τ) : MemH12 (z m t).val ∧ normH12Sq (z m t).val ≤ C := by
    refine ⟨(dom m (f.z m t).1).2.1, ?_⟩
    have h := (f.norms m t ht).1
    change 1+normH12Sq (z m t).val + (f.z m t).2.1^2 ≤ C at h
    linarith [sq_nonneg (f.z m t).2.1]
  have lip m s (hs : s ∈ Icc 0 τ) t (ht : t ∈ Icc 0 τ) :
      normL2SqN (⇑(z m t).val - ⇑(z m s).val) ≤ C^2 * |t-s|^2 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := C) (f.flow m).state
      (fun r hr => (f.velocity m r hr).1) (convex_Icc 0 τ) hs ht
    have eqn : ‖(z m t).val - (z m s).val‖ ^ 2 = normL2SqN (⇑(z m t).val - ⇑(z m s).val) := by
      simpa [normL2SqN] using
        lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((z m t).val - (z m s).val)
    rw [← eqn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨l, x, hl, hs, hu, hc, hx, hy⟩ := spectral_state_compactness z h2 hm lip
  obtain ⟨k, v, hk, hvc, hv⟩ := f.coordinate_compact hτ hC l
  let σ := l ∘ k
  have strong t (ht : t ∈ Icc 0 τ) := (hs t ht).comp hk.tendsto_atTop
  have hσ := hl.comp hk
  have t0 : 0 ∈ Icc 0 τ := left_mem_Icc.mpr hτ
  have p := ((spectralCutoff_projection b E hf).2 x₀).comp (f.cofinal.comp hσ.tendsto_atTop)
  have inv := p.norm.inv₀ (by simp [h₀])
  have init := inv.smul p
  rw [h₀, inv_one, one_smul] at init
  have xzero : Tendsto (fun m => z (σ m) 0) atTop (𝓝 x₀) := init.congr fun m => by
    change _ = (f.z (σ m) 0).1.val
    rw [f.initial]
    rfl
  have azero : Tendsto (fun m => (f.z (σ m) 0).2) atTop (𝓝 (a₀,0)) :=
    tendsto_const_nhds.congr fun m => (congrArg Prod.snd (f.initial (σ m))).symm
  refine ⟨⟨σ, hσ, x, v, strong, fun ε hε => hk.tendsto_atTop.eventually (hu ε hε),
    hc, hvc, hv, ⟨tendsto_nhds_unique (strong 0 t0) xzero,
      tendsto_nhds_unique (hv.tendsto_at t0) azero⟩, ?_, hx, hy⟩⟩
  intro t ht
  exact tendsto_nhds_unique (strong t ht).norm
    (tendsto_const_nhds.congr fun m => (f.normalized (σ m) t ht).symm)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
