/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.PlaneWave.GraphRate
import DFT.Continuum.Torus.TimeDependent.Density.Spin.CutoffField
import DFT.Continuum.Torus.TimeDependent.Density.Spin.WeightedRate

/-!
# The joint spin energy rate on a fixed bounded set of plane-wave orbitals

## Main results

* `spin_cutoff_rate` retains half the squared H² norm of the total current
  divergence, including the plane-wave projection error and graph derivative.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Complex

variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- Summed graph and regularized-energy velocity. -/
noncomputable def spinCutoffRate (v : Fn D) (K : ℝ) (n : ℕ) (W : Fn D)
    (x : (Fin N → σ) → Wf N D) : ℝ :=
  ∑ i, (rgD v K (nxM N n) W (x i) - nxErr v (nxS n) (nxM N n) W (x i) +
    planeGraphRate v K (nxS n) W (x i))

set_option maxHeartbeats 800000 in -- Sum the Fourier weights and close the dissipation bound.
/-- Uniform estimate on a bounded energy sublevel. The dissipation uses the
summed current divergence of the actual spinor. -/
theorem spin_cutoff_rate (hD : D ≤ 3) {v : Fn D} (hv : VeeAssumption v)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c B : ℝ} (hc : 0 < c) (hd : InD ρ ρ' ρ'' T)
    (hp : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re)
    (hB : 0 ≤ B) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ (x : (Fin N → σ) → Wf N D) V (fermi : Bool),
      (∀ i, NxSupp (nxS n) (x i) ∧ normHsSqN 2 (x i) ≤ B ∧ normH12Sq (x i) ≤ B ∧
        normL2SqN (nxProj (nxS n) (hamK v K (x i))) ≤ B) →
      SpinExchange fermi x → IsReal (V - ρ' t) → IsSpinVPsi v (ρ t) (ρ'' t) x V →
      let j := ∑ i, divCurrent (x i)
      let W := V - ρ' t - j
      spinCutoffRate v K n W x + normHsSq 2 j / 2 ≤ C ∧
        normHsSq 2 W ≤ C + 2*normHsSq 2 j ∧ normL2Sq W ≤ C := by
  classical
  obtain ⟨F,hF,hf⟩ := spin_cutoff_field_bounds (N := N) (σ := σ) hD hv hc hd hp hB
  obtain ⟨E,hE,he⟩ := plane_projection_rates (N := N) hD hv K hB
  obtain ⟨P,hP,hsplit⟩ := spin_rgD_split (N := N) (σ := σ) hD hv hK
  let k : ℝ := Fintype.card (Fin N → σ)
  let L := √(2*(N:ℝ)^2*B)*√B+B
  let A := P*(k*L)+k*E
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 2*F + 2*A^2 + 2*F*A^2 + A^2 + 2*A^2 + 1
  refine ⟨C,by dsimp [C]; positivity, ?_⟩
  intro n t ht x V fermi hx hs hVr hV
  let M := nxM N n
  let j := ∑ i, divCurrent (x i)
  let V' := V - ρ' t
  let W := V'-j
  let J := normHsSq 2 j
  let U := normHsSq 2 W
  have hj : MemHs 2 j := Finset.sum_induction _ (fun z => MemHs 2 z) (fun _ _ => MemHs.add)
    (by simp [MemHs]) (fun i _ => nx_divCurrent_memHs (hx i).1 2)
  have hjr : IsReal j := by
    intro m; simp only [j,Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => isReal_divCurrent _ m
  have hb q (hq : j q ≠ 0) : rgB M q = kSq q := by
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
      simpa only [j,Finset.sum_apply] using hq)
    exact nx_rgB_divCurrent (hx i).1 q hi
  have hf' := hf t ht x V (fun i => ⟨(hx i).1.memH12,(hx i).2.2.1⟩) hV
  have hvm : MemHs 2 V' := hV.1.sub (hd.2.2.1.1 t ht)
  have hw := hvm.sub hj
  have hwr := hVr.sub hjr
  have hJ : 0 ≤ J := nx_normHsSq_nonneg _ _
  have hU : 0 ≤ U := nx_normHsSq_nonneg _ _
  have hu : U ≤ 2*F+2*J := by
    have h := du_normHsSq_sub_le hvm hj
    dsimp only [V',W,U,j,J] at *; linarith [hf'.1]
  have hM : 0 ≤ M := by dsimp [M,nxM]; positivity
  have hp := hsplit M W x fermi hM hwr hw (fun i => (hx i).1.memHsN 2) hs
  have hjfun : (fun q => ∑ i, divCurrent (x i) q) = j := by
    funext q
    exact (Finset.sum_apply _ _ _).symm
  rw [hjfun] at hp
  have herr i := he (nxS n) M W (x i) hw ((hx i).1.memHsN 2) (hx i).2.1
    ((nx_rgEbar_eq (hx i).1).le.trans (hx i).2.2.1) (hx i).2.2.2
  have heach (i : Fin N → σ) :
      √(∑' p, totWeight 2 p * ‖x i p‖^2) * √(rgEbar M (x i)) + rgEbar M (x i) ≤ L := by
    have h0 := (ne_totWeight_two_summable ((hx i).1.memHsN 2)).2.trans
      (mul_le_mul_of_nonneg_left (hx i).2.1 (by positivity))
    have h1 := (nx_rgEbar_eq (hx i).1).le.trans (hx i).2.2.1
    exact add_le_add (mul_le_mul (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt h1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1
  have hsL := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsL
  have hdj := nx_A11_le (N := N) M hvm hj hjr hb
  have hdjs : (N : ℝ)*(nxA11 N M W j).im ≤ -J+√F*√J :=
    hdj.trans (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf'.1) (Real.sqrt_nonneg _)))
  have hprincip := (abs_le.mp hp).2.trans
    (mul_le_mul_of_nonneg_left hsL (mul_nonneg hP (Real.sqrt_nonneg _)))
  have her := Finset.sum_le_sum (s := Finset.univ) (fun i _ => by
    have h₁ := neg_le_abs (nxErr v (nxS n) M W (x i))
    have h₂ := le_abs_self (planeGraphRate v K (nxS n) W (x i))
    exact (add_le_add h₁ h₂).trans (herr i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at her
  have hd : spinCutoffRate v K n W x ≤ -J + √F*√J + A*√U := by
    dsimp only [spinCutoffRate]
    simp_rw [sub_eq_add_neg,add_assoc]
    rw [Finset.sum_add_distrib]
    change (∑ i, rgD v K M W (x i)) - N*(nxA11 N M W j).im ≤ P*√U*(k*L) at hprincip
    change (∑ i, (-nxErr v (nxS n) M W (x i) + planeGraphRate v K (nxS n) W (x i)))
      ≤ k*(E*√U) at her
    dsimp only [A]
    linarith only [hdjs,hprincip,her,
      show P*√U*(k*L)+k*(E*√U)=(P*(k*L)+k*E)*√U by ring]
  change spinCutoffRate v K n W x + J/2 ≤ C ∧ U ≤ C+2*J ∧ _ ≤ C
  have hF1 : F ≤ C := by dsimp [C]; nlinarith [mul_nonneg hF (sq_nonneg A),sq_nonneg A]
  have hF2 : 2*F ≤ C := by dsimp [C]; nlinarith [mul_nonneg hF (sq_nonneg A),sq_nonneg A]
  refine ⟨?_,by linarith, hf'.2.trans hF1⟩
  dsimp only [C]
  nlinarith only [hd, hu, Real.sq_sqrt hF, Real.sq_sqrt hJ, Real.sq_sqrt hU,
    sq_nonneg (√F - √J/2), sq_nonneg (2*A - √U/4),
    sq_nonneg A, mul_nonneg hF (sq_nonneg A),hF,hA]

end DFT.Continuum.Torus.TimeDependent.Density
