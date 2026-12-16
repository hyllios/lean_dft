/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import ForMathlib.Analysis.Matrix.InverseResidue
import Mathlib.Analysis.Analytic.Constructions

/-!
# Cancellation of matrix response poles in several charge channels

All tests use punctured limits in squared frequency. The two inverse
residues agree precisely when the nullspaces and the derivative forms
restricted to them agree. The matrices need no common eigenbasis.

## Main results

* `removable_iff` and `pole_iff` give complementary tests at a regular frequency.
* `pole_with_regular_reference` treats an invertible Kohn–Sham response.
-/

@[expose] public section

namespace DFT.Lattice.KohnSham.MatrixResponse

open Matrix Matrix.InverseResidue Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : ℝ → Matrix ι ι ℝ} {x : ℝ}

/-- The analytic hypotheses at the test frequency. -/
structure Regular (A : ℝ → Matrix ι ι ℝ) (x : ℝ) : Prop where
  analytic : AnalyticAt ℝ A x
  symmetric : (A x).IsSymm
  simple : NondegenerateOnKer (A x) (deriv A x)

/-- A is the interacting response and B is the reference response. -/
def kernel (A B : ℝ → Matrix ι ι ℝ) (z : ℝ) := (B z)⁻¹ - (A z)⁻¹

/-- A nonzero matrix residue with respect to squared frequency. -/
def IsPole (K : ℝ → Matrix ι ι ℝ) (x : ℝ) : Prop :=
  ∃ R ≠ (0 : Matrix ι ι ℝ), Tendsto (fun z => (z - x) • K z) (𝓝[≠] x) (𝓝 R)

/-- An analytic continuation of the scaled kernel. Both inverses are
genuine inverses throughout some punctured neighbourhood. -/
theorem comparison (ha : Regular A x) (hb : Regular B x) :
    ∃ G : ℝ → Matrix ι ι ℝ, AnalyticAt ℝ G x ∧
      (G x = 0 ↔ SameData (A x) (deriv A x) (B x) (deriv B x)) ∧
      ∀ᶠ z in 𝓝[≠] x, IsUnit (A z) ∧ IsUnit (B z) ∧ G z = (z - x) • kernel A B z := by
  obtain ⟨U, hu, su, eu⟩ := extension ha.analytic ha.symmetric ha.simple
  obtain ⟨V, hv, sv, ev⟩ := extension hb.analytic hb.symmetric hb.simple
  refine ⟨fun z => V z - U z, hv.sub hu, ?_, ?_⟩
  · rw [sub_eq_zero, eq_comm]
    exact same_iff su sv ha.simple hb.simple
  filter_upwards [eu, ev] with z h k
  exact ⟨h.1, k.1, by rw [h.2, k.2, kernel, smul_sub]⟩

omit [DecidableEq ι] in
/-- Test the pole and the finite limit from a single analytic extension. -/
theorem scaled_test {G K : ℝ → Matrix ι ι ℝ} (hg : AnalyticAt ℝ G x)
    (he : ∀ᶠ z in 𝓝[≠] x, G z = (z - x) • K z) :
    (IsPole K x ↔ G x ≠ 0) ∧ ((∃ L, Tendsto K (𝓝[≠] x) (𝓝 L)) ↔ G x = 0) := by
  have ht : Tendsto (fun z => (z - x) • K z) (𝓝[≠] x) (𝓝 (G x)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  refine ⟨⟨?_, fun h => ⟨_, h, ht⟩⟩, ?_, ?_⟩
  · rintro ⟨R, hr, h⟩
    rwa [← tendsto_nhds_unique h ht]
  · rintro ⟨L, hl⟩
    have hd : Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 x)).sub_const x |>.mono_left
        (nhdsWithin_le_nhds (s := {x}ᶜ))
    exact (tendsto_nhds_unique ht (hd.smul hl)).trans (zero_smul _ _)
  intro h
  refine ⟨dslope G x x, ((hg.dslope x).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hez hn
  apply smul_right_injective _ (sub_ne_zero.mpr (show z ≠ x from hn))
  dsimp only
  rw [sub_smul_dslope, h, sub_zero, hez]

/-- Equal zero positions alone do not guarantee cancellation. -/
theorem pole_iff (ha : Regular A x) (hb : Regular B x) :
    IsPole (kernel A B) x ↔ ¬ SameData (A x) (deriv A x) (B x) (deriv B x) := by
  obtain ⟨G, hg, hz, he⟩ := comparison ha hb
  exact (scaled_test hg (he.mono fun _ h => h.2.2)).1.trans (not_congr hz)

theorem removable_iff (ha : Regular A x) (hb : Regular B x) :
    (∃ L, Tendsto (kernel A B) (𝓝[≠] x) (𝓝 L)) ↔
      SameData (A x) (deriv A x) (B x) (deriv B x) := by
  obtain ⟨G, hg, hz, he⟩ := comparison ha hb
  exact (scaled_test hg (he.mono fun _ h => h.2.2)).2.trans hz

/-- With an invertible reference every loss of rank produces a pole. -/
theorem pole_with_regular_reference (ha : Regular A x) (hb : Regular B x)
    (hi : (B x).det ≠ 0) : IsPole (kernel A B) x ↔ (A x).det = 0 := by
  have zero {M : Matrix ι ι ℝ} (hm : M.det ≠ 0) {v} (h : M *ᵥ v = 0) : v = 0 :=
    by_contra fun hn => hm (exists_mulVec_eq_zero_iff.mp ⟨v, hn, h⟩)
  rw [pole_iff ha hb]
  constructor
  · intro hn
    by_contra hm
    apply hn
    constructor
    · intro v
      exact ⟨fun h => by rw [zero hm h, mulVec_zero], fun h => by rw [zero hi h, mulVec_zero]⟩
    intro u v hu _
    rw [zero hm hu, zero_dotProduct, zero_dotProduct]
  intro hm hs
  obtain ⟨v, hn, hv⟩ := exists_mulVec_eq_zero_iff.mpr hm
  exact hn (zero hi ((hs.1 v).mp hv))

end
end DFT.Lattice.KohnSham.MatrixResponse
