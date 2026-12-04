/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Representability
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.CoulombRegularity

/-!
# Operator domains, the density norm and the range of reproducing fields

## Main results

* `sector_hamiltonian_adjoint_graph` identifies the full adjoint graph on the exchange sector.
* `density_norm_attained` identifies the supremum in Definition 2.5 with a maximum.
* `reproducing_eqOn_iff` states the local one-to-one correspondence in Remark 2.10.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter Complex
open scoped Topology

variable {D N : ℕ} [NeZero N] {Vee : Fn D} {fermionic : Bool}

local notation3 "S" => ↥(exchangeSector N D fermionic)

/-- The domain and action of the adjoint equal the H² graph of the Hamiltonian, with
no prior regularity assumption on the adjoint graph pair. -/
theorem sector_hamiltonian_adjoint_graph (hv : VeeAssumption Vee) (x y : S) :
    (MemHsN 2 x.val ∧ hamAct Vee 0 x.val = y.val) ↔
      ∀ u v : S, MemHsN 2 u.val → hamAct Vee 0 u.val = v.val →
        inner ℂ v x = inner ℂ u y := by
  obtain ⟨ι,b,E,he,_⟩ := exists_sector_hamiltonian_basis (N := N) hv fermionic
  constructor
  · rintro ⟨hx,hy⟩ u v hu hvel
    have h := ne_ham0_sym hv hu hx
    rw [hy,hvel] at h
    change inner ℂ v.val x.val = inner ℂ u.val y.val
    simpa only [lp.inner_eq_tsum, RCLike.inner_apply', innerN] using h.symm
  · intro h
    apply (spectral_hamiltonian_graph_iff b E he hv x y).2
    intro i
    have hv' : hamAct Vee 0 (b i).val = ((E i : ℂ) • b i : S).val := (he i).2
    have hi := h (b i) ((E i : ℂ) • b i) (he i).1 hv'
    simpa only [b.repr_apply_apply, inner_smul_left, Complex.conj_ofReal] using hi.symm

private theorem cont_norm {s : ℕ} {f : ℝ → Fn D} {T : ℝ} (hf : ContHs s f T) :
    ContinuousOn (fun t => normHsSq s (f t)) (Icc 0 T) := by
  obtain ⟨A,hA⟩ := hf.bdd
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (hf.2 t ht).sqrt.mul_const (√(4*A))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa only [Real.sqrt_zero, zero_mul] using h)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.norm_eq_abs]
  have hw (m : Mom D) : 0 ≤ 1 + kSq m ^ s := by have := kSq_nonneg m; positivity
  exact (rg_sq_diff hw (hf.1 u hu) (hf.1 t ht)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2 * normHsSq s (f u) +
      2 * normHsSq s (f t) ≤ 4*A by linarith [(hA u hu).2, (hA t ht).2])) (Real.sqrt_nonneg _))

/-- The exact sum in the density norm has a maximizer, including on a singleton interval. -/
theorem density_norm_attained {ρ ρ' ρ'' : ℝ → Fn D} {T : ℝ} (hT : 0 ≤ T)
    (hd : InD ρ ρ' ρ'' T) :
    let f := fun t => √(normHsSq 4 (ρ t)) + √(normHsSq 2 (ρ' t)) + √(normL2Sq (ρ'' t))
    ∃ t ∈ Icc 0 T, (∀ u ∈ Icc 0 T, f u ≤ f t) ∧ sSup (f '' Icc 0 T) = f t := by
  let f := fun t => √(normHsSq 4 (ρ t)) + √(normHsSq 2 (ρ' t)) + √(normL2Sq (ρ'' t))
  have h0 : ContinuousOn (fun t => normL2Sq (ρ'' t)) (Icc 0 T) := by
    have h := (cont_norm hd.2.2.2.2).div_const 2
    simpa only [vc_normHsSq_zero, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using h
  have hc : ContinuousOn f (Icc 0 T) :=
    ((cont_norm hd.1).sqrt.add (cont_norm hd.2.2.1).sqrt).add h0.sqrt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,left_mem_Icc.mpr hT⟩ hc
  have hm' : ∀ u ∈ Icc 0 T, f u ≤ f t := fun u hu => hm hu
  exact ⟨t, ht, hm', (show IsGreatest (f '' Icc 0 T) (f t) from
    ⟨⟨t,ht,rfl⟩, fun _ ⟨u,hu,he⟩ => he ▸ hm' u hu⟩).csSup_eq⟩

/-- On a common interval the admissible reproducing fields agree exactly when their
densities do. A density outside that interval is immaterial. -/
theorem reproducing_eqOn_iff (hD : D ≤ 3) (hv : VeeAssumption Vee) {f : Wf N D}
    {ρ ρ' ρ'' η : ℝ → Fn D} {T c τ : ℝ} (hτ : τ ∈ Ioc 0 T)
    (data : DensityData N fermionic f ρ ρ' ρ'' T c)
    {V W : ℝ → Fn D} (hV : AdmissiblePot V τ) (hW : AdmissiblePot W τ)
    (rV : Reproduces Vee V f ρ τ) (rW : Reproduces Vee W f η τ) :
    EqOn V W (Icc 0 τ) ↔ EqOn ρ η (Icc 0 τ) := by
  obtain ⟨x,hx,dx⟩ := rV
  obtain ⟨y,hy,dy⟩ := rW
  constructor
  · intro he t ht
    have hx' := hx.congr (fun u hu => he hu)
    have hxy := direct_solution_unique hD hv hW.1 hx' hy t ht
    rw [← dx t ht, ← dy t ht, hxy]
  · intro he t ht
    have dy' := fun u hu => (dy u hu).trans (he hu).symm
    have nx := isNLSV_of_reproduces hD hv data hτ hV hx dx
    have ny := isNLSV_of_reproduces hD hv data hτ hW hy dy'
    have hs := eq_of_isNLSV hD hv data hτ nx ny (fun u hu => ⟨dx u hu, dy' u hu⟩) t ht
    have p := (ny.2.2.1 t ht).2
    rw [← hs] at p
    exact paper_aux_isVPsi_unique hD data ⟨ht.1, ht.2.trans hτ.2⟩ (nx.2.2.1 t ht).2 p

/-- The cusp exclusion only needs different one-sided slopes of a physical density
at the origin, directly covering a nonzero linear radial cusp plus a higher-order term. -/
theorem distinct_cusp_slopes_not_memH4 (hD : D ≤ 3) {f : Fn D} (a : Fin D) {l r : ℝ}
    (hne : l ≠ r)
    (hl : HasDerivWithinAt (fun t : ℝ => (pointValue f (Pi.single a t)).re) l (Iic 0) 0)
    (hr : HasDerivWithinAt (fun t : ℝ => (pointValue f (Pi.single a t)).re) r (Ici 0) 0) :
    ¬MemHs 4 f := by
  intro hf
  have hd := (Complex.reCLM.differentiableAt.comp 0 (memH4_differentiable_axis hD hf a 0)).hasDerivAt
  exact hne (((uniqueDiffWithinAt_Iic 0).eq_deriv _ hl hd.hasDerivWithinAt).trans
    ((uniqueDiffWithinAt_Ici 0).eq_deriv _ hr hd.hasDerivWithinAt).symm)

end DFT.Continuum.Torus.TimeDependent.Density
