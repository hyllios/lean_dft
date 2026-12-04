/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GraphEnergy

/-!
# The closed Hamiltonian graph in the energy representation

## Main results

The coefficient domain of the interacting Hamiltonian is its diagonal graph in any physical
Hilbert eigenbasis. Integrating an integrable pair of graph components preserves the graph,
and continuity of both components implies H² continuity.
All statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Set MeasureTheory Topology
open scoped lp InnerProductSpace

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hv : VeeAssumption Vee)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include hv in
/-- The Hamiltonian image of an H² sector state belongs to the same coefficient Hilbert space. -/
theorem spectral_hamiltonian_image (x : S) (hx : MemHsN 2 x.val) :
    ∃ y : S, hamAct Vee 0 x.val = y.val := by
  obtain ⟨_, _, hB⟩ := ne_ham0_bound (N := N) hv
  let a := hamAct Vee 0 x.val
  have hm : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [MemL2N] using (hB _ hx).1
  have hs : IsSymm fermionic a := by
    simpa only [hamK, ofReal_zero, zero_smul, add_zero] using rg_isSymm_hamK hv 0 x.prop
  exact ⟨⟨⟨a, hm⟩, hs⟩, rfl⟩

omit [NeZero N] in
private theorem dynamics_inner (x y : S) : inner ℂ x y = innerN x.val y.val := by
  change inner ℂ x.val y.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

include he hv in
private theorem dynamics_coeff (x y : S) (hx : MemHsN 2 x.val) (hy : hamAct Vee 0 x.val = y.val)
    (i : ι) : b.repr y i = (E i : ℂ) * b.repr x i := by
  rw [b.repr_apply_apply, b.repr_apply_apply, dynamics_inner, dynamics_inner, ← hy,
    ne_ham0_sym hv (he i).1 hx, (he i).2, ne_inner_smul_left, Complex.conj_ofReal]

include he hv in
/-- The full H² graph is precisely the diagonal eigenbasis graph, for all sector vectors. -/
theorem spectral_hamiltonian_graph_iff (x y : S) :
    MemHsN 2 x.val ∧ hamAct Vee 0 x.val = y.val ↔
      ∀ i, b.repr y i = (E i : ℂ) * b.repr x i := by
  classical
  refine ⟨fun h => dynamics_coeff b E he hv x y h.1 h.2, fun h => ?_⟩
  obtain ⟨k, R, _, _, _, _, _, hR⟩ := exists_sector_resolvent (N := N) hv fermionic
  have hshift (u : S) (i : ι) :
      b.repr u i = ((E i : ℂ) + (k : ℂ)) * b.repr (R u) i := by
    obtain ⟨h2, hk⟩ := hR u
    have h0 : hamAct Vee 0 (R u).val = ⇑(u - (k : ℂ) • R u).val := eq_sub_of_add_eq hk
    have hi := dynamics_coeff b E he hv (R u) _ h2 h0 i
    simp only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hi
    linear_combination hi
  let u := y + (k : ℂ) • x
  have hu : R u = x := by
    apply b.repr.injective
    apply lp.ext
    funext i
    have hne : (E i : ℂ) + (k : ℂ) ≠ 0 := by
      intro hz
      have hh := hshift (b i) i
      simp [hz, b.repr_self, lp.single_apply] at hh
    apply mul_left_cancel₀ hne
    rw [← hshift]
    simp only [u, map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, h i, add_mul]
  obtain ⟨hm, hk⟩ := hR u
  rw [hu] at hm hk
  exact ⟨hm, add_right_cancel (show hamAct Vee 0 x.val + (k : ℂ) • (x.val : Wf N D) =
    (y.val : Wf N D) + (k : ℂ) • (x.val : Wf N D) from hk)⟩

include he hv in
/-- Bochner integration preserves the graph when the state and its Hamiltonian image are
separately integrable and lie in the graph almost everywhere. -/
theorem spectral_hamiltonian_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → S} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, MemHsN 2 (f t).val ∧ hamAct Vee 0 (f t).val = (g t).val) :
    MemHsN 2 (∫ t, f t ∂μ).val ∧ hamAct Vee 0 (∫ t, f t ∂μ).val = (∫ t, g t ∂μ).val := by
  apply (spectral_hamiltonian_graph_iff b E he hv _ _).2
  intro i
  let v := (innerSL ℂ (b i)).restrictScalars ℝ
  have hval (z : S) : v z = b.repr z i := (b.repr_apply_apply z i).symm
  rw [← hval, ← hval, ← v.integral_comp_comm hf, ← v.integral_comp_comm hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  simpa only [hval] using (spectral_hamiltonian_graph_iff b E he hv _ _).1 ht i

include hv in
/-- Continuity of both graph components on a time interval implies H² continuity there. -/
theorem spectral_graph_contHs {T : ℝ} {f g : ℝ → S}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, MemHsN 2 (f t).val ∧ hamAct Vee 0 (f t).val = (g t).val) :
    ContHsN 2 (fun t => (f t).val) T := by
  obtain ⟨C, _, hC⟩ := spectralGraph_h2_le (N := N) hv 0
  refine ⟨fun t ht => (h t ht).1, fun t ht => ?_⟩
  have hconv {u : ℝ → S} (hu : ContinuousOn u (Icc 0 T)) :
      Tendsto (fun r => ‖u r - u t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hu t ht)).pow 2
  have hn (x : S) : normL2SqN x.val = ‖x‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x.val).symm
  have hlim := ((hconv hg).add (hconv hf)).const_mul C
  simp only [add_zero, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg _ _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  let a := ((f r).val : Wf N D) - ((f t).val : Wf N D)
  have h2 := ne_memHsN_sub (h r hr).1 (h t ht).1
  have hy : hamK Vee 0 a = ⇑(g r - g t).val := by
    simp only [a, hamK, ofReal_zero, zero_smul, add_zero, ne_ham0_sub hv (h r hr).1 (h t ht).1,
      (h r hr).2, (h t ht).2]
    rfl
  exact (hC a h2).trans_eq (by rw [hy, hn (g r - g t), ← hn (f r - f t)]; rfl)

end DFT.Continuum.Torus.TimeDependent.Density
