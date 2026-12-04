/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.Integrated

/-!
# Strong dynamics in the moving frame

The uniform integrated bound passes to the identified scalar potential. The
limiting penalized Schrödinger equation therefore holds strongly in L².
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Set Filter Topology ForMathlib MeasureTheory UnitAddTorus

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ι : Type}
variable {b : HilbertBasis ι ℂ (exchangeSector N 1 fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite} {w : Fn 1} {u : ℝ → Inputs}
variable {x₀ : exchangeSector N 1 fermionic} {a₀ τ C : ℝ}
variable {f : CutoffFamily b E hf w u x₀ a₀ τ C}
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct w 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hw : VeeAssumption w) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C)
variable (hu : ∀ t ∈ Icc 0 τ, (u t).Regular c B)
variable (hn : ContHs 4 (fun t => (u t).n) τ) (hj : ContHs 3 (fun t => (u t).J) τ)
variable (ht : ContHs 1 (fun t => (u t).Jt) τ)

include he hw hc hB hC hu hn hj ht in
/-- Time continuity of the limiting scalar in L² and of the real circulation rate. -/
theorem CutoffLimit.feedback_continuous (d : CutoffLimit f) (t : ℝ) (hi : t ∈ Icc 0 τ) :
    Tendsto (fun s => normL2Sq (d.scalar s - d.scalar t)) (𝓝[Icc 0 τ] t) (𝓝 0) ∧
      ContinuousWithinAt d.rate (Icc 0 τ) t := by
  have indexed := d.indexed he hw hc hB hC hu hn hj ht
  have aB t (hi : t ∈ Icc 0 τ) : (d.coord t).1^2 ≤ C := by
    have lim := ((continuous_fst.tendsto (d.coord t)).comp (d.coord_limit.tendsto_at hi)).pow 2
    apply le_of_tendsto lim (Eventually.of_forall fun m => ?_)
    let p := f.z (d.σ m) t
    have q := (f.norms (d.σ m) t hi).1
    change 1+normH12Sq p.1.val.val+p.2.1^2 ≤ C at q
    change p.2.1^2 ≤ C
    linarith [normH12Sq_nonneg' (indexed.approx_h12 m t hi).1]
  have both := feedback_time_continuous (x := fun s => ⇑(d.state s).val)
    (a := fun s => (d.coord s).1) (d := fun s => (d.coord s).2) hw hc hB hC hu hn hj ht
    d.coord_cont.fst d.coord_cont.snd
    (fun s hs => ⟨aB s hs, (d.mixed s hs).1, (d.h2 s hs).1, (d.mixed s hs).2⟩) d.state_cont t hi
  refine ⟨squeeze_zero (fun _ => nx_normL2Sq_nonneg _)
    (fun _ => le_add_of_nonneg_left (sq_nonneg _)) both, ?_⟩
  have sq : Tendsto (fun s => (d.rate s - d.rate t)^2) (𝓝[Icc 0 τ] t) (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (nx_normL2Sq_nonneg _)) both
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero] using sq.sqrt

include he hw hc hB hC hu in
private theorem CutoffLimit.scalar_limit (d : CutoffLimit f) (t : ℝ) (hti : t ∈ Icc 0 τ) :
    Tendsto (fun m => normL2Sq (f.scalar (d.σ m) t - d.scalar t)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun r hr => Eventually.of_forall fun _ => hr.trans_le (nx_normL2Sq_nonneg _), ?_⟩
  intro ε hε
  filter_upwards [d.uniform_fields hw he hc hB hC hu ε hε] with m hm
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (hm t hti)

private theorem coefficient_limit {α : Type*} {l : Filter α} {g : α → Fn 1} {v : Fn 1}
    (hg : ∀ᶠ i in l, MemL2 (g i)) (hv : MemL2 v)
    (hl : Tendsto (fun i => normL2Sq (g i-v)) l (𝓝 0)) (q : Mom 1) :
    Tendsto (fun i => g i q) l (𝓝 (v q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by simpa using hl.sqrt)
  filter_upwards [hg] with i hi
  exact Real.le_sqrt_of_sq_le ((qb_memL2_sub hi hv).le_tsum q fun j _ => sq_nonneg _)

set_option maxHeartbeats 1000000 in -- Identify the strong field on dependent cutoff subspaces.
include he hw hc hB hC hu hn hj ht in
/-- The identified scalar multiplier is continuous in L², square-integrable in time
in H², and produces an actual strong many-body solution in the translated frame. -/
theorem CutoffLimit.strong_flow (d : CutoffLimit f) (hτ : 0 < τ) (h₀ : MemHsN 2 x₀.val) :
    let W := d.scalar
    let Φ := fun t => ((d.state t).val : Wf N 1)
    (∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s-W t)) (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      InClass Φ τ ∧ IsSolution w W x₀.val τ Φ := by
  let W := d.scalar
  let V m := f.scalar (d.σ m)
  have indexed := d.indexed he hw hc hB hC hu hn hj ht
  obtain ⟨U, hU, size⟩ := scalar_rate_size (N := N) (M := C) hw hc hB
  have fields m t (hi : t ∈ Icc 0 τ) := size _ _ _
    ((hu t hi).translate (f.z (d.σ m) t).2.2) (indexed.approx_h12 m t hi).1
    (f.norms (d.σ m) t hi).1
  have wm t (hi : t ∈ Icc 0 τ) : MemL2 (W t) :=
    ((hu t hi).translate (d.coord t).2).scalar_memL2 hw hc hB _ (d.mixed t hi).1
  have cont t (hi : t ∈ Icc 0 τ) := (d.feedback_continuous he hw hc hB hC hu hn hj ht t hi).1
  have conv := d.scalar_limit he hw hc hB hC hu
  obtain ⟨R, _, integ⟩ := f.scalar_integrated he hw hc hB hC hu hn hj ht hτ.le
  have fatou := spectral_H2_fatou (W := W) (A := V) hτ.le
    (fun m => (integ (d.σ m)).1)
    (fun t hti => coefficient_limit (Eventually.of_forall fun m => (fields m t hti).1) (wm t hti) (conv t hti))
    (fun q => (show ContinuousOn (fun t => W t q) (Icc 0 τ) from fun t hti =>
      coefficient_limit (g := W) (l := 𝓝[Icc 0 τ] t) (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact wm s hs)
        (wm t hti) (cont t hti) q).aestronglyMeasurable
      measurableSet_Icc)
    (fun m => (integ (d.σ m)).2.1) (fun m => (integ (d.σ m)).2.2)
  have strong := spectral_indexed_flow_weak_solution he (by decide) hw ⟨hτ, le_rfl⟩ h₀ indexed
    W (fun m t hi => (fields m t hi).1) ⟨U, hU, fun m t hi => (fields m t hi).2.1⟩
    wm cont conv fatou.1 fatou.2.1
  exact ⟨cont, fatou.1, fatou.2.1, strong.2.2⟩

/-- Local strong existence for the penalized ring system from the original laboratory
histories and a normalized moving-frame initial state. The spectral basis, the
cutoffs and the subsequence are all internal to the proof. -/
theorem Data.penalized_flow {ψ₀ : State N} {J n n' n'' : ℝ → Field} {T c : ℝ}
    (hd : Data fermionic ψ₀ J n n' n'' T c) (hw : VeeAssumption w)
    (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val) (hx₂ : MemHsN 2 x₀.val)
    (hunit : ‖x₀‖ = 1) (a₀ : ℝ) :
    ∃ Jt : ℝ → Field, ContHs 1 (fun t => mFourierCoeff (Jt t)) T ∧
      HasDerivHs 1 (fun t => mFourierCoeff (J t)) (fun t => mFourierCoeff (Jt t)) T ∧
      ∃ τ ∈ Ioc 0 T, ∃ x : ℝ → exchangeSector N 1 fermionic, ∃ p : ℝ → ℝ × ℝ,
        let i := fun t => (Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t))
          (mFourierCoeff (Jt t))).translate (p t).2
        let W := fun t => (i t).scalar w (p t).1 (x t).val
        let Φ := fun t => ((x t).val : Wf N 1)
        x 0 = x₀ ∧ p 0 = (a₀,0) ∧ (∀ t ∈ Icc 0 τ, ‖x t‖ = 1) ∧
          ContinuousOn (fun t => (i t).rate w (p t).1 (x t).val) (Icc 0 τ) ∧
          (∀ t ∈ Icc 0 τ, HasDerivWithinAt p ((i t).rate w (p t).1 (x t).val, -2*(p t).1)
            (Icc 0 τ) t) ∧
          (∀ t ∈ Icc 0 τ, Tendsto (fun s => normL2Sq (W s-W t)) (𝓝[Icc 0 τ] t) (𝓝 0)) ∧
          (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
          IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
          InClass Φ τ ∧ IsSolution w W x₀.val τ Φ := by
  obtain ⟨ι, b, E, he, hf⟩ := exists_sector_hamiltonian_basis (N := N) hw fermionic
  obtain ⟨Jt, jt, deriv, B, hB, reg, τ, hτ, C, hC, ⟨f⟩⟩ :=
    hd.cutoff_family b E hf he hw x₀ hx hx₂ hunit a₀
  obtain ⟨d⟩ := f.exists_limit he hw hτ.1.le hC hunit
  have sub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have restrict {s : ℕ} {g : ℝ → Fn 1} (hg : ContHs s g T) : ContHs s g τ :=
    ⟨fun t ht => hg.1 t (sub ht), fun t ht => (hg.2 t (sub ht)).mono_left (nhdsWithin_mono t sub)⟩
  exact ⟨Jt, jt, deriv, τ, hτ, d.state, d.coord, d.initial.1, d.initial.2, d.normalized,
    fun t ht => (d.feedback_continuous he hw hd.c_pos hB hC (fun s hs => reg s (sub hs))
      (restrict hd.density_reg.1) (restrict hd.current_cont) (restrict jt) t ht).2,
    d.coordinate_equations hw he hd.c_pos hB hC (fun t ht => reg t (sub ht)),
    d.strong_flow he hw hd.c_pos hB hC (fun t ht => reg t (sub ht)) (restrict hd.density_reg.1)
      (restrict hd.current_cont) (restrict jt) hτ.1 hx₂⟩

end DFT.Continuum.Torus.TimeDependent.Current.Ring
