/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spin.EnergyPropagation
import DFT.Continuum.Torus.TimeDependent.Density.Spin.EnergyContinuity
import DFT.Continuum.Torus.TimeDependent.Density.Spin.WeightedRate
import DFT.Continuum.Torus.TimeDependent.Density.Spin.ForceBalance

/-!
# Finite-spin regularity of direct Schrödinger solutions

The regularity hypothesis in Lemma 3.12 concerns the divergence of the physical
current, summed over spin. Energy propagation and strong continuity therefore
use the finite sum of energies before extracting the result for each component.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set
variable {N D : ℕ} [NeZero N] {σ : Type*} [Fintype σ]
variable {v : Fn D} {W ρ ρ' ρ'' : ℝ → Fn D} {T : ℝ} {fermi : Bool}
variable {f : (Fin N → σ) → Wf N D} {x : ℝ → (Fin N → σ) → Wf N D}

set_option maxHeartbeats 1000000 in -- Weighted spin sums require large dependent coercions.
private theorem trace_rate (hx : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hW : BddHs 2 W T)
    (hr : ∀ t ∈ Icc 0 T, IsReal (W t)) (hs : SpinExchange fermi f)
    (hj : BddHs 2 (fun t q => ∑ i, divCurrent (x t i) q) T) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ M ≥ 0, ∀ t ∈ Icc 0 T,
      |∑ i, rgD v K M (W t) (x t i)| ≤ A + C * ∑ i, rgEbar M (x t i) := by
  classical
  obtain ⟨BW,hw⟩ := hW
  obtain ⟨BJ,hj⟩ := hj
  choose b hb using fun i => rg_contHsN_bdd (hx i).1
  let S := ∑ i, max (b i) 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => le_max_right _ _
  obtain ⟨C,hC,h⟩ := spin_rgD_bound (σ := σ) (N := N) hD hv hK
  let R := C * √BW
  have hR : 0 ≤ R := mul_nonneg hC (Real.sqrt_nonneg _)
  refine ⟨R * (√BJ + S), mul_nonneg hR (add_nonneg (Real.sqrt_nonneg _) hS), R,hR,?_⟩
  intro M hM t ht
  have ex := hx.exchange_real_L2 hD hv (fun u hu => ⟨hr u hu, memHs_mono (by decide) (hw u hu).1⟩) hs ht
  have est := h M (W t) (x t) fermi hM (hr t ht) (hw t ht).1 (fun i => (hx i).1.1 t ht) ex (hj t ht).1
  rw [Finset.sum_add_distrib] at est
  have bsum : (∑ i, normHsSqN 2 (x t i)) ≤ S :=
    Finset.sum_le_sum fun i _ => (hb i t ht).trans (le_max_left _ _)
  apply est.trans
  calc
    _ ≤ R * (√BJ + (S + ∑ i, rgEbar M (x t i))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw t ht).2) hC)
        (add_le_add (Real.sqrt_le_sqrt (hj t ht).2) (add_le_add_left bsum _))
        (add_nonneg (Real.sqrt_nonneg _) (add_nonneg (Finset.sum_nonneg fun i _ =>
          ne_normHsSqN_nonneg 2 _) (Finset.sum_nonneg fun i _ => rg_rgEbar_nonneg _ _))) hR
    _ = _ := by ring

/-- Lemma 3.12 with finite spin, either simultaneous exchange symmetry and a
common real, bounded H² field. The Lipschitz constants pertain to the energy
of the entire state. The H¹₂ conclusions hold for each component. -/
theorem SpinSolution.regularity_of_current (hx : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hT : 0 ≤ T) (hW : BddHs 2 W T)
    (hr : ∀ t ∈ Icc 0 T, IsReal (W t)) (hs : SpinExchange fermi f)
    (hf : ∀ i, MemH12 (f i)) (hj : BddHs 2 (fun t q => ∑ i, divCurrent (x t i) q) T) :
    ∃ K ≥ 0, ∃ B L : ℝ, (∀ t ∈ Icc 0 T, ∀ i, MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B) ∧
      (∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∑ i, rgEM v K M (x t i)) - (∑ i, rgEM v K M (x s i))| ≤ L * |t-s|) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∑ i, energyTwo v K (x t i)) - (∑ i, energyTwo v K (x s i))| ≤ L * |t-s|) ∧
      ∀ i, ContH12 (fun t => x t i) T := by
  classical
  obtain ⟨K,hK,B,L,hbnd,hl⟩ := spin_energy_propagation hD hv hT hx
    (fun t ht => (hW.choose_spec t ht).1) hf (trace_rate hx hD hv hW hr hs hj)
  exact ⟨K,hK,B,L,hbnd,hl,spin_contH12_of_total_energy hv hK (fun i => (hx i).1) hbnd hl⟩

/-- The cutoff and true unshifted total energies in the last estimate of Lemma 3.12
are Lipschitz with one common constant on the whole interval. -/
theorem SpinSolution.unshifted_energy_lipschitz (hx : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hT : 0 ≤ T) (hW : BddHs 2 W T)
    (hr : ∀ t ∈ Icc 0 T, IsReal (W t)) (hs : SpinExchange fermi f)
    (hf : ∀ i, MemH12 (f i)) (hj : BddHs 2 (fun t q => ∑ i, divCurrent (x t i) q) T) :
    ∃ L ≥ 0, (∀ M ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |(∑ i, rgEM v 0 M (x t i)) - (∑ i, rgEM v 0 M (x s i))| ≤ L * |t-s|) ∧
      (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        |(∑ i, energyTwo v 0 (x t i)) - (∑ i, energyTwo v 0 (x s i))| ≤ L * |t-s|) := by
  classical
  obtain ⟨_,_,B,_,hb,_,_,_⟩ := hx.regularity_of_current hD hv hT hW hr hs hf hj
  obtain ⟨A,hA,C,hC,hd⟩ := trace_rate hx hD hv hW hr hs hj 0 le_rfl
  let L := A + C * (∑ _ : Fin N → σ, max B 0)
  have hL : 0 ≤ L := add_nonneg hA (mul_nonneg hC (Finset.sum_nonneg fun _ _ => le_max_right _ _))
  have hl (M : ℝ) (hM : 0 ≤ M) : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      |(∑ i, rgEM v 0 M (x t i)) - (∑ i, rgEM v 0 M (x s i))| ≤ L * |t-s| := by
    have der u (hu : u ∈ Icc 0 T) := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
      (rg_EM_deriv hv hD 0 M (hx i) (fun s hs => (hW.choose_spec s hs).1)).2 u hu)
    have rate u (hu : u ∈ Icc 0 T) : |∑ i, rgD v 0 M (W u) (x u i)| ≤ L := by
      refine (hd M hM u hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hC) A)
      intro i _
      exact (rg_rgEbar_le_H12 M (ne_memHsN_one ((hx i).1.1 u hu)).1 (hb u hu i).1).trans
        ((hb u hu i).2.trans (le_max_left _ _))
    intro s hs t ht
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := L) der (fun u hu => by simpa only [Real.norm_eq_abs] using rate u hu) (convex_Icc 0 T) hs ht
  exact ⟨L,hL,hl,(spin_contH12_of_total_energy hv (K := 0) le_rfl (fun i => (hx i).1) hb hl).1⟩

/-- Every direct solution in a real bounded H² field reproducing a density in the paper's class
is strongly continuous in H¹₂ if its initial spinor is in H¹₂. -/
theorem SpinSolution.regularity_of_reproducing (hx : SpinSolution v W f T x)
    (hD : D ≤ 3) (hv : VeeAssumption v) (hT : 0 < T) (hW : BddHs 2 W T) (hr : ∀ t ∈ Icc 0 T, IsReal (W t))
    (hs : SpinExchange fermi f) (hf : ∀ i, MemH12 (f i)) (hρ : InD ρ ρ' ρ'' T)
    (hd : ∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t) :
    ∀ i, ContH12 (fun t => x t i) T := by
  have hw u (hu : u ∈ Icc 0 T) : IsReal (W u) ∧ MemHs 0 (W u) :=
    ⟨hr u hu, memHs_mono (by decide) (hW.choose_spec u hu).1⟩
  have eqn t (ht : t ∈ Icc 0 T) q : (∑ i, -divCurrent (x t i) q) = ρ' t q := by
    have h := hasDerivWithinAt_coeff hρ.2.1 (fun u hu => memHs_mono (by decide) (hρ.1.1 u hu)) q t ht
    exact ((uniqueDiffOn_Icc hT) t ht).eq_deriv _ (hx.continuity hD hv hw q ht)
      (h.congr (fun u hu => congrFun (hd u hu) q) (congrFun (hd t ht) q))
  obtain ⟨B,hB⟩ := hρ.2.2.1.bdd
  have hj : BddHs 2 (fun t q => ∑ i, divCurrent (x t i) q) T := by
    refine ⟨B,fun t ht => ?_⟩
    have e : (fun q => ∑ i, divCurrent (x t i) q) = -ρ' t := by
      funext q
      apply neg_eq_iff_eq_neg.mp
      simpa only [Finset.sum_neg_distrib] using eqn t ht q
    dsimp only
    rw [e]
    exact ⟨(hB t ht).1.neg,by simpa [normHsSq] using (hB t ht).2⟩
  obtain ⟨_,_,_,_,_,_,_,h⟩ := hx.regularity_of_current hD hv hT.le hW hr hs hf hj
  exact h

end DFT.Continuum.Torus.TimeDependent.Density
