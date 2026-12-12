/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.Wilson
import QM.Schrodinger.Kato.Steiner
import QM.Schrodinger.HVZ.FermionicFormBound
import ForMathlib.Analysis.BesselBootstrap

/-!
# Wilson reconstruction for bound one-electron molecules

## Main results

* `oneElectron_ground_density` supplies the Wilson hypotheses for the pointwise density
  of every normalized ground orbital at negative electronic energy.
-/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato
open MeasureTheory Filter ForMathlib LinearPMap
open scoped ComplexConjugate Convolution SchwartzMap

namespace DFT.Continuum.Coulomb

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)
local notation "Q" => molecule 1 R Z
local notation "H" => SpaceDHilbertSpace (1 * 3)
local notation "E₀" => molEnergy 1 R Z

private theorem attractive [NeZero K] (hZ : ∀ k, 0 < Z k) :
    ∀ᵐ x ∂volume, 0 < -(Q).potential x := by
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} := ⟨fun p =>
    (lt_irrefl p.1.1) ((Subsingleton.elim p.1.2 p.1.1) ▸ p.2)⟩
  filter_upwards [ae_regPt_molTerms (N := 1) R Z] with x hx
  have hn : pos (0 : Fin 1) x ≠ R 0 := hx (.inl (0, 0))
  simp only [molecule_potential_eq, molecularPotential, Fin.sum_univ_one, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, neg_div, Finset.sum_neg_distrib, neg_neg]
  exact Finset.sum_pos' (fun k _ => div_nonneg (hZ k).le (norm_nonneg _))
    ⟨0, Finset.mem_univ _, div_pos (hZ _) (norm_pos_iff.mpr (sub_ne_zero.mpr hn))⟩

private theorem kinetic_split (b : (Q).kineticSA.domain) :
    ∃ (hb : (b : H) ∈ (Q).hamiltonianOperator.closure.domain)
      (hv : (b : H) ∈ (Q).potentialOperator.domain),
      (Q).hamiltonianOperator.closure ⟨b, hb⟩ = (Q).kineticSA b + (Q).potentialOperator ⟨b, hv⟩ := by
  have hk : (b : H) ∈ (Q).kineticOperator.closure.domain := by
    rw [(Q).kineticOperator_closure_eq]; exact b.property
  have h2 := hk
  rw [kineticOperator_closure_domain] at h2
  have hv := mem_molecularPotential_domain R Z (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) h2)
  have hb : (b : H) ∈ (Q).hamiltonianOperator.closure.domain := by
    rw [(Q).molecularHamiltonian_closure_domain (molecule_potential_eq R Z 1)]; exact h2
  refine ⟨hb, hv, ?_⟩
  have hH := essSA_molecule R Z 1
  have hV := (Q).potentialOperator_isSelfAdjoint (by rw [molecule_potential R Z 1]; exact (measurable_coulombSum _).aestronglyMeasurable)
  have adj {A : H →ₗ.[ℂ] H} (h : A.IsEssentiallySelfAdjoint) : A.adjoint = A.closure := by
    rw [← h.isUnbounded.adjoint_closure_eq_adjoint]; exact LinearPMap.isSelfAdjoint_def.mp h
  have hle := LinearPMap.adjoint_add_le_add_adjoint (Q).kineticOperator (Q).potentialOperator hH.hasDenseDomain
  change (Q).kineticOperator.adjoint + (Q).potentialOperator.adjoint ≤ (Q).hamiltonianOperator.adjoint at hle
  rw [adj (Q).kineticOperator_isEssentiallySelfAdjoint, (Q).kineticOperator_closure_eq,
    LinearPMap.isSelfAdjoint_def.mp hV, adj hH] at hle
  exact (hle.2 (x := ⟨(b : H), b.property, hv⟩) (y := ⟨b, hb⟩) rfl).symm

private theorem kinetic_nonneg (b : (Q).kineticSA.domain) : 0 ≤ (inner ℂ (b : H) ((Q).kineticSA b)).re := by
  have hk : (b : H) ∈ (Q).kineticOperator.closure.domain := by
    rw [(Q).kineticOperator_closure_eq]; exact b.property
  have h2 := hk
  rw [kineticOperator_closure_domain] at h2
  have h := formKinetic_eq_expectation Q rfl (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) h2) hk
  have he : 0 ≤ formKinetic (SobolevSubmodule.antitone _ (by norm_num : (1 : ℝ) ≤ 2) h2) := by
    unfold formKinetic; positivity
  rw [h] at he
  have hle := le_of_eq (Q).kineticOperator_closure_eq
  have heq := hle.2 (x := ⟨(b : H), hk⟩) (y := b) rfl
  rwa [heq] at he

/-- The free resolvent applied to the absolute source majorizes the absolute
orbital. Its integral kernel makes the majorant continuous and positive. -/
private theorem resolvent_majorant {e : ℝ} (he : e < 0) (p b : (Q).kineticSA.domain)
    (f g : H) (hp : (Q).kineticSA p - (e : ℂ) • (p : H) = f)
    (hb : (Q).kineticSA b - (e : ℂ) • (b : H) = g)
    (hg : ∀ᵐ y ∂volume, g y = (‖f y‖ : ℂ)) (hf : ¬ (f : Space 3 → ℂ) =ᵐ[volume] 0) :
    ∃ c : Space 3 → ℝ, Continuous c ∧ (∀ x, 0 < c x) ∧
      (∀ᵐ x ∂volume, (b : H) x = (c x : ℂ)) ∧ ∀ᵐ x ∂volume, ‖(p : H) x‖ ≤ c x := by
  let k := besselKernel (E := Space 3) (-e)
  let c := (fun y => ‖f y‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] k
  have hd : 3 ≤ Module.finrank ℝ (Space 3) := by simp [Space.finrank_eq_dim]
  have hk := memLp_besselKernel (E := Space 3) (neg_pos.mpr he) hd (q := 2) (by norm_num)
    (by norm_num [dimR, Space.finrank_eq_dim])
  have hk2 : MemLp k 2 := by simpa [k] using hk
  have repr (a : (Q).kineticSA.domain) (s : H) (hs : (Q).kineticSA a - (e : ℂ) • (a : H) = s) :
      (a.val : Space 3 → ℂ) =ᵐ[volume]
        (besselKernelC (-e) ⋆[ContinuousLinearMap.mul ℂ ℂ] (s : Space 3 → ℂ)) := by
    apply ae_eq_besselConv_of_weak (neg_pos.mpr he) (Lp.memLp _) (Lp.memLp _)
    intro η
    have hh := (Q).integral_besselOp_eq_of_mem_kineticSA rfl a.property (-e) η
    rw [← hs]
    simpa only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg] using hh
  have cdef (x) : c x = ∫ y, ‖f y‖ * k (x - y) := rfl
  refine ⟨c, continuous_convolution_of_holderConjugate _ Real.HolderConjugate.two_two
    (by simpa using (Lp.memLp f).norm) hk, ?_, ?_, ?_⟩
  · intro x
    have hi := (Lp.memLp f).norm.integrable_mul
      (hk2.comp_measurePreserving (volume.measurePreserving_sub_left x))
    have hpos : ∀ᵐ y ∂volume, 0 < k (x - y) := by
      filter_upwards [Measure.ae_ne volume x] with y hy using
        besselKernel_pos (neg_pos.mpr he) hd (sub_ne_zero.mpr hy.symm)
    have hnn : 0 ≤ᵐ[volume] fun y => ‖f y‖ * k (x - y) :=
      hpos.mono fun y hy => mul_nonneg (norm_nonneg _) hy.le
    rw [cdef]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun hz => hf ?_
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm
    filter_upwards [hpos, hzero] with y hy hy0
    exact norm_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hy.ne')
  · filter_upwards [repr b g hb] with x hx
    rw [hx, besselConv_eq_integral, cdef, ← integral_complex_ofReal]
    exact integral_congr_ae (hg.mono fun y hy => by simp [hy, k, besselKernelC, mul_comm])
  · filter_upwards [repr p f hp] with x hx
    rw [hx, besselConv_eq_integral, cdef]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with y
    simp [besselKernelC, k, abs_of_nonneg (besselKernel_nonneg _ _), mul_comm]

private theorem ground_orbital_pos [NeZero K] (hZ : ∀ k, 0 < Z k) (he : E₀ < 0)
    (p : (Q).hamiltonianOperator.closure.domain) (hp : (Q).hamiltonianOperator.closure p = (E₀ : ℂ) • (p : H))
    (hn : ‖(p : H)‖ = 1) {u : Space 3 → ℂ} (hu : Continuous u) (hpu : (p.val : Space 3 → ℂ) =ᵐ[volume] u) :
    ∀ x, 0 < ‖u x‖ := by
  obtain ⟨hT, -⟩ := (Q).mem_kineticSA_domain_of_coulombSum _ (molecule_potential R Z 1) p.property
  let a : (Q).kineticSA.domain := ⟨p.val, hT⟩
  obtain ⟨_, hv, hsplit⟩ := kinetic_split R Z a
  let f : H := -((Q).potentialOperator ⟨p.val, hv⟩)
  have ha : (Q).kineticSA a - (E₀ : ℂ) • (a : H) = f := by
    change (Q).hamiltonianOperator.closure p = _ at hsplit
    rw [← hp, hsplit]; dsimp [f]; abel
  have hw := attractive R Z hZ
  have hf : ∀ᵐ x ∂volume, f x = ((-(Q).potential x : ℝ) : ℂ) * (p : H) x := by
    filter_upwards [Lp.coeFn_neg ((Q).potentialOperator ⟨p.val, hv⟩),
      mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ (Q).potential) ⟨p.val, hv⟩]
      with x hx hy
    change f x = -(((Q).potentialOperator ⟨p.val, hv⟩ : H) x) at hx
    change (((Q).potentialOperator ⟨p.val, hv⟩ : H) x) = ((Q).potential x : ℂ) * (p : H) x at hy
    rw [hx, hy]; simp
  have hfn : ¬ (f : Space 3 → ℂ) =ᵐ[volume] 0 := by
    intro hz
    have h0 : (p : H) = 0 := by
      apply Lp.ext
      filter_upwards [hf, hz, hw, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Space 3)))] with x hx h0 hW hz'
      rw [hz']; exact (mul_eq_zero.mp (hx.symm.trans h0)).resolve_left (by exact_mod_cast hW.ne')
    simp [h0] at hn
  -- Apply the free resolvent at the ground energy to the absolute source.
  let g := ((Lp.memLp f).norm.ofReal (K := ℂ)).toLp _
  have hg : ∀ᵐ y ∂volume, g y = (‖f y‖ : ℂ) := MemLp.coeFn_toLp _
  obtain ⟨b, hb⟩ := exists_sub_smul_eq (Q).kineticSA_isSelfAdjoint
    (E := 0) (fun z => by simpa using kinetic_nonneg R Z z) he g
  obtain ⟨c, hc, hcpos, hbc, hac⟩ := resolvent_majorant R Z he a b f g ha hb hg hfn
  obtain ⟨hdom, hbV, hHb⟩ := kinetic_split R Z b
  let Vb : H := (Q).potentialOperator ⟨(b : H), hbV⟩
  let d : H := -(g + Vb)
  have hlow := formEnergy_mul_le (molecule_formValues_bddBelow R Z 1) ⟨(b : H), hdom⟩
  change E₀ * ‖(b : H)‖ ^ 2 ≤ _ at hlow
  have hd : (E₀ : ℂ) • (b : H) - (Q).hamiltonianOperator.closure ⟨(b : H), hdom⟩ = d := by
    change _ = -(g + (Q).potentialOperator ⟨(b : H), hbV⟩)
    rw [hHb, ← hb]; abel
  have hsign : (inner ℂ (b : H) d).re ≤ 0 := by
    rw [← hd, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simpa [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_pow] using sub_nonpos.mpr hlow
  -- Its Rayleigh bound gives a nonpositive integral with nonnegative integrand.
  let j := fun x => (inner ℂ ((b : H) x) (d x)).re
  have hj : Integrable j := (L2.integrable_inner (𝕜 := ℂ) (b : H) d).re
  have hjx : ∀ᵐ x ∂volume, j x = (-(Q).potential x) * c x * (c x - ‖(p : H) x‖) := by
    filter_upwards [Lp.coeFn_neg (g + Vb), Lp.coeFn_add g Vb, hbc, hg, hf, hw,
      mulOperator_apply_ae (μ := volume) (f := Complex.ofReal ∘ (Q).potential) ⟨(b : H), hbV⟩]
      with x hd' hs hbx hgx hfx hW hV
    change d x = -((g + Vb) x) at hd'
    change Vb x = ((Q).potential x : ℂ) * (b : H) x at hV
    change (g + Vb) x = g x + Vb x at hs
    simp only [j, RCLike.inner_apply, hd', hs, hV, hbx, hgx, hfx, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, Complex.conj_ofReal]
    simp [Complex.mul_re]; ring
  have hnn : 0 ≤ᵐ[volume] j := by
    filter_upwards [hjx, hw, hac] with x hx hW hle
    rw [hx]; exact mul_nonneg (mul_nonneg hW.le (hcpos x).le) (sub_nonneg.mpr hle)
  have hint : ∫ x, j x = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    change (∫ x, (inner ℂ ((b : H) x) (d x)).re) ≤ 0
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (b : H) d)).le.trans hsign
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hj).mp hint
  have heq : (fun x => ‖u x‖) =ᵐ[volume] c := by
    filter_upwards [hz, hjx, hw, hpu] with x hx hval hW hu'
    have h := (mul_eq_zero.mp (hval.symm.trans hx)).resolve_left (mul_pos hW (hcpos x)).ne'
    rw [← hu']; exact (sub_eq_zero.mp h).symm
  have hall := Measure.eq_of_ae_eq heq hu.norm hc
  intro x
  exact (congrFun hall x).symm ▸ hcpos x

/-- For every normalized ground orbital of the bound, clamped one-electron molecule,
its continuous representative has a Coulombic density in Wilson's sense. -/
theorem oneElectron_ground_density [NeZero K] (hR : Function.Injective R)
    (hZ : ∀ k, 0 < Z k) (he : E₀ < 0) (p : (Q).hamiltonianOperator.closure.domain)
    (hp : (Q).hamiltonianOperator.closure p = (E₀ : ℂ) • (p : H)) (hn : ‖(p : H)‖ = 1) :
    ∃ u : Space 3 → ℂ, Continuous u ∧ (p.val : Space 3 → ℂ) =ᵐ[volume] u ∧
      IsCoulombicDensity (oneDensity (N := 1) u) 1 R Z := by
  obtain ⟨u, hu, hae, _, hdiff, hmass, hcusp⟩ :=
    (Q).steiner_density R Z (by decide) rfl rfl hR p.property hp
  have hpos := ground_orbital_pos R Z hZ he p hp hn hu hae
  obtain ⟨v, hv, hav, _, hslice, _⟩ := (Q).steiner_cusp R Z (by decide) rfl rfl hR p.property hp
  have huv := Measure.eq_of_ae_eq (hae.symm.trans hav) hu hv
  subst v
  have hunit : ∫ r, oneDensity (N := 1) u r = 1 := by
    simpa [← norm_sq_eq_integral, hn] using hmass
  refine ⟨u, hu, hae, hR, hZ, fun r => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun _ => sq_nonneg _, integrable_of_integral_eq_one hunit,
    by simpa using hunit, fun r hr => hdiff r fun k hk => hr ⟨k, hk.symm⟩, ?_, hcusp⟩
  intro k
  rw [oneDensity, Fin.sum_univ_one]
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (hslice 0 (R k))]
  have hh : Function.support (fun y : OtherSpace (0 : Fin 1) => ‖u (embedPos 0 (R k) y)‖ ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun y => (pow_pos (hpos _) 2).ne'
  rw [hh]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

end DFT.Continuum.Coulomb
