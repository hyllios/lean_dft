/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpinPotential
import DFT.Continuum.Torus.TDDFT.SpinKineticComparison
import DFT.Continuum.Torus.TDDFT.OrbitalEnergyDifference
import DFT.Continuum.Torus.TDDFT.SpinForceBalance
import DFT.Continuum.Torus.TDDFT.EssentialState

/-!
# Uniqueness for entangled finite-spin solutions in the mixed state class

The shifted difference energy is summed over all spin configurations before
using the kinetic current identity. A common external field is fixed by the
spin-summed elliptic equation on the reproduced density.
-/

namespace DFT.Continuum.Torus.TDDFT

open Complex Filter Set Topology MeasureTheory
open scoped ComplexConjugate

variable {N D : ℕ} [NeZero N] {v : Fn D}

/-- Shifted field-free energy used to compare two strong solutions. -/
noncomputable def diffEnergy (v : Fn D) (K : ℝ) (d : Wf N D) : ℝ :=
  (innerN d (hamAct v 0 d)).re + K * normL2SqN d

/-- Polarized time derivative of the shifted difference energy. -/
noncomputable def diffRate (v : Fn D) (K : ℝ) (d p : Wf N D) : ℝ :=
  2 * (innerN p (hamAct v 0 d)).re + K * (2 * (innerN p d).re)

/-- Strong time evolution differentiates the shifted quadratic difference energy. -/
theorem orbital_diff_deriv (hv : VeeAssumption v) (K : ℝ) {T : ℝ}
    {Ψ Ψ' P P' : ℝ → Wf N D} (hc2 : ContHsN 2 Ψ T) (hc2' : ContHsN 2 Ψ' T)
    (hd : HasDerivL2N Ψ P T) (hd' : HasDerivL2N Ψ' P' T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u => diffEnergy v K (Ψ u - Ψ' u))
      (diffRate v K (Ψ t - Ψ' t) (P t - P' t)) (Icc 0 T) t := by
  obtain ⟨hPL,hPd⟩ := hd
  obtain ⟨hP'L,hP'd⟩ := hd'
  have hδc : ContHsN 2 (fun t => Ψ t - Ψ' t) T := by
    refine ⟨fun t ht => ne_memHsN_sub (hc2.1 t ht) (hc2'.1 t ht), fun t ht => ?_⟩
    have hlim : Tendsto (fun u => 2 * normHsSqN 2 (Ψ u - Ψ t) + 2 * normHsSqN 2 (Ψ' u - Ψ' t))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa using ((hc2.2 t ht).const_mul 2).add ((hc2'.2 t ht).const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => ne_normHsSqN_nonneg 2 _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have e : (Ψ u - Ψ' u) - (Ψ t - Ψ' t) = (Ψ u - Ψ t) - (Ψ' u - Ψ' t) := by abel
    rw [e]
    exact ne_normHsSqN_sub_le (ne_memHsN_sub (hc2.1 u hu) (hc2.1 t ht))
      (ne_memHsN_sub (hc2'.1 u hu) (hc2'.1 t ht))
  have hδd : HasDerivL2N (fun t => Ψ t - Ψ' t) (fun t => P t - P' t) T := by
    refine ⟨fun t ht => (hPL t ht).sub (hP'L t ht), fun t ht => ?_⟩
    have hmem : ∀ᶠ u in 𝓝[Icc 0 T \ {t}] t, u ∈ Icc 0 T :=
      Filter.mem_of_superset self_mem_nhdsWithin fun u hu => hu.1
    have := fb_tendsto_sub (hmem.mono fun u hu =>
        (((hc2.1 u hu).memL2N.sub (hc2.1 t ht).memL2N).smul _).sub (hPL t ht))
      (hmem.mono fun u hu =>
        (((hc2'.1 u hu).memL2N.sub (hc2'.1 t ht).memL2N).smul _).sub (hP'L t ht))
      (hPd t ht) (hP'd t ht)
    refine this.congr fun u => ?_
    congr 1
    simp only [smul_sub]
    abel
  obtain ⟨CH, -, hHb⟩ := ne_ham0_bound (N := N) hv
  have hA := ne_quad_deriv (A := hamAct v 0) (CA := CH)
    (fun a b ha hb => ne_ham0_sub hv ha hb) hHb (fun a b ha hb => ne_ham0_sym hv ha hb)
    hδc hδd
  have hI := ne_quad_deriv (A := id) (CA := 1) (fun _ _ _ _ => rfl)
    (fun a ha => ⟨ha.memL2N, by simpa using ne_normL2SqN_le_H2 ha⟩) (fun _ _ _ _ => rfl)
    hδc hδd
  have hEq : ∀ a : Wf N D, (innerN a (id a)).re = normL2SqN a := fun a => by
    simp [ne_inner_self]
  intro t ht
  simpa! only [diffEnergy, diffRate, id_eq, ne_inner_self, Complex.ofReal_re, Pi.add_def] using
    (hA.2 t ht).add ((hI.2 t ht).const_mul K)

omit [NeZero N] in
private theorem normH12_add_le {a b : Wf N D} (ha : MemH12 a) (hb : MemH12 b) :
    normH12Sq (a + b) ≤ 2 * normH12Sq a + 2 * normH12Sq b := by
  have he : a + b - a = b := by abel
  simpa only [he, normH12Sq] using
    (tsum_weighted_le (a := a+b) (b := a) (fun p => by positivity [kSqN_nonneg p])
      (paper_aux_memH12_add ha hb) ha ((paper_aux_memH12_add ha hb).sub ha))

variable {σ : Type*} [Fintype σ] {fermi : Bool} {f : (Fin N → σ) → Wf N D}
  {x y : ℝ → (Fin N → σ) → Wf N D} {T c : ℝ} {ρ ρ' ρ'' V W : ℝ → Fn D}

/-- Energy comparison for jointly exchanging states in arbitrary real common
fields. Only the total current divergence is assumed equal. -/
theorem SpinSolution.unique_of_spinVPsi (hD : D ≤ 3) (hv : VeeAssumption v) (hc : 0 < c)
    (hρ : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re) (hs : SpinExchange fermi f)
    (hx : SpinSolution v V f T x) (hy : SpinSolution v W f T y)
    (hV : BddHs 2 V T) (hVr : ∀ t ∈ Icc 0 T, IsReal (V t))
    (hWr : ∀ t ∈ Icc 0 T, IsReal (W t))
    (hA : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ i, MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B)
    (hB : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ i, MemH12 (y t i) ∧ normH12Sq (y t i) ≤ B)
    (hxV : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (x t) (V t))
    (hyW : ∀ t ∈ Icc 0 T, IsSpinVPsi v (ρ t) (ρ'' t) (y t) (W t))
    (hj : ∀ t ∈ Icc 0 T, ∀ m, ∑ i, divCurrent (x t i) m = ∑ i, divCurrent (y t i) m) :
    EqOn x y (Icc 0 T) ∧ EqOn V W (Icc 0 T) := by
  classical
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  obtain ⟨BV,hBV⟩ := hV
  let M := max 0 (max A B)
  have hM : 0 ≤ M := le_max_left _ _
  have hAM : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let n : ℝ := Fintype.card (Fin N → σ)
  let d t i := x t i - y t i
  let e t := ∑ i, normHsSqN 1 (d t i)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have he t : 0 ≤ e t := Finset.sum_nonneg fun i _ => ne_normHsSqN_nonneg _ _
  have hsum t (ht : t ∈ Icc 0 T) : ∑ i, normH12Sq (x t i + y t i) ≤ n * (4 * M) := by
    calc _ ≤ ∑ _ : Fin N → σ, 4 * M := Finset.sum_le_sum fun i _ =>
              (normH12_add_le (hA t ht i).1 (hB t ht i).1).trans
                (by linarith [(hA t ht i).2, (hB t ht i).2])
         _ = _ := by simp [n, nsmul_eq_mul]
  obtain ⟨C,hC,hLip⟩ := spinVPsi_difference (N := N) hD hv hc hρ hr hpos
  let L := C * (n * (4*M))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hlip t (ht : t ∈ Icc 0 T) : normL2Sq (V t - W t) ≤ L * e t := by
    have h := (hLip t ht σ (x t) (y t) (fun i => (hA t ht i).1) (fun i => (hB t ht i).1)
      _ _ (hxV t ht) (hyW t ht)).1
    refine h.trans ((mul_le_mul_of_nonneg_left (hsum t ht) (mul_nonneg hC (he t))).trans_eq ?_)
    dsimp only [L, e, d]; ring
  choose P hd _ hP using fun i => (hx i).2.2
  choose R hd' _ hR using fun i => (hy i).2.2
  obtain ⟨Cv,hCv,hvee⟩ := ne_veeAct_bound (N := N) hv
  let K := 2 + Cv
  let E t := ∑ i, diffEnergy v K (d t i)
  let S t := ∑ i, diffRate v K (d t i) (P i t - R i t)
  have hder t (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (S t) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
      orbital_diff_deriv hv K (hx i).1 (hy i).1 (hd i) (hd' i) t ht)
  have h2 t (ht : t ∈ Icc 0 T) i : MemHsN 2 (d t i) := ne_memHsN_sub ((hx i).1.1 t ht) ((hy i).1.1 t ht)
  have hk t (ht : t ∈ Icc 0 T) i := ne_klmn hCv hvee (h2 t ht i)
  have hposE t (ht : t ∈ Icc 0 T) i : 0 ≤ diffEnergy v K (d t i) :=
    (ne_normL2SqN_nonneg _).trans (hk t ht i).1
  have hE t (ht : t ∈ Icc 0 T) : e t ≤ 2 * E t := by
    dsimp only [e,E]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hk t ht i).2
  have hxSym t (ht : t ∈ Icc 0 T) := hx.exchange_real_L2 hD hv
    (fun u hu => ⟨hVr u hu, memHs_mono (by decide) (hxV u hu).1⟩) hs ht
  have hySym t (ht : t ∈ Icc 0 T) := hy.exchange_real_L2 hD hv
    (fun u hu => ⟨hWr u hu, memHs_mono (by decide) (hyW u hu).1⟩) hs ht
  obtain ⟨Z,hZ,hz⟩ := orbital_energy_rate_with_defect (N := N) hD hv (le_max_right BV 0)
    hM hL (show 0 ≤ K by dsimp [K]; positivity)
  have rate t (ht : t ∈ Icc 0 T) : S t ≤ n * Z * e t := by
    let u := V t - W t
    let J i := (innerN (potAct u (x t i)) (kinAct (x t i))).im -
      (innerN (potAct u (y t i)) (kinAct (y t i))).im
    have hJ : ∑ i, J i = 0 := spin_kinetic_defect_zero (hxSym t ht) (hySym t ht) hD
      (fun i => (hx i).1.1 t ht) (fun i => (hy i).1.1 t ht)
      (fun i => (hA t ht i).1) (fun i => (hB t ht i).1) ((hVr t ht).sub (hWr t ht))
      (((hxV t ht).1.sub (hyW t ht).1).memL2) (hj t ht)
    have hrate i : diffRate v K (d t i) (P i t - R i t) + 2 * J i ≤ Z * e t :=
      hz _ _ _ _ _ _ _ ((hx i).1.1 t ht) ((hy i).1.1 t ht) (hA t ht i).1 (hB t ht i).1
        ((hA t ht i).2.trans hAM) ((hB t ht i).2.trans hBM) (hxV t ht).1 (hyW t ht).1
        ((hBV t ht).2.trans (le_max_left _ _)) (hVr t ht) (hWr t ht)
        (Finset.single_le_sum (f := fun i => normHsSqN 1 (d t i))
          (fun i _ => ne_normHsSqN_nonneg 1 _) (Finset.mem_univ i)) (hP i t ht) (hR i t ht) (hlip t ht)
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrate i
    simpa only [S, Finset.sum_add_distrib, ← Finset.mul_sum, hJ, mul_zero, zero_mul, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, mul_assoc, mul_left_comm, mul_comm] using h
  have h0 : E 0 = 0 := by
    dsimp only [E,d,diffEnergy]
    simp only [(hx _).2.1, (hy _).2.1, sub_self, innerN, normL2SqN, Pi.zero_apply,
      map_zero, zero_mul, tsum_zero, Complex.zero_re, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      Finset.sum_const_zero]
  have hzE := ForMathlib.eq_zero_of_deriv_le_mul (fun t ht => (hder t ht).continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)))
    (C := n*Z*2) (fun t ht => (rate t (Ico_subset_Icc_self ht)).trans
      ((mul_le_mul_of_nonneg_left (hE t (Ico_subset_Icc_self ht)) (mul_nonneg hn hZ)).trans_eq (by ring)))
    (fun t ht => Finset.sum_nonneg fun i _ => hposE t ht i) h0
  have hxy : EqOn x y (Icc 0 T) := by
    intro t ht
    funext i p
    have h := (hk t ht i).1.trans ((Finset.single_le_sum (f := fun i => diffEnergy v K (d t i))
      (fun i _ => hposE t ht i) (Finset.mem_univ i)).trans_eq (hzE t ht))
    have hi := (h2 t ht i).memL2N.le_tsum p (fun q _ => sq_nonneg _)
    have hp0 : ‖d t i p‖ ^ 2 ≤ 0 := hi.trans h
    have hz : ‖d t i p‖ = 0 := by nlinarith [norm_nonneg (d t i p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  refine ⟨hxy, fun t ht => ?_⟩
  have h := hlip t ht
  have h0 : e t = 0 := by simp [e,d,hxy ht,normHsSqN]
  rw [h0, mul_zero] at h
  funext m
  have h1 := ((hxV t ht).1.sub (hyW t ht).1).memL2.le_tsum m (fun _ _ => sq_nonneg _)
  have hm0 : ‖(V t - W t) m‖ ^ 2 ≤ 0 := h1.trans h
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖(V t - W t) m‖ = 0 by
    nlinarith [norm_nonneg ((V t - W t) m)]))


omit [NeZero N] in
/-- Each componentwise uniform state bound yields one common bound over the finite spin labels. -/
theorem common_spin_state_bound {z : ℝ → (Fin N → σ) → Wf N D}
    (h : ∀ i, ∃ B, ∀ t ∈ Icc 0 T, MemH12 (z t i) ∧ normH12Sq (z t i) ≤ B) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ i, MemH12 (z t i) ∧ normH12Sq (z t i) ≤ B := by
  classical
  choose B hb using h
  refine ⟨∑ i, max (B i) 0, fun t ht i => ⟨(hb i t ht).1, ((hb i t ht).2.trans ?_)⟩⟩
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (B i) 0)
    (fun i _ => le_max_right _ _) (Finset.mem_univ i))

/-- Two entangled spin evolutions with essentially bounded H¹₂ norms that
reproduce the same positive prescribed density have equal states and common
fields on the positive-length interval. -/
theorem SpinSolution.unique_reproducing_bounded (hD : D ≤ 3) (hv : VeeAssumption v)
    (hc : 0 < c) (hT : 0 < T) (hρ : InD ρ ρ' ρ'' T) (hr : ∀ t ∈ Icc 0 T, IsReal (ρ t))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, c ≤ (pointValue (ρ t) z).re) (hs : SpinExchange fermi f)
    (hx : SpinSolution v V f T x) (hy : SpinSolution v W f T y)
    (hV : AdmissiblePot V T) (hW : AdmissiblePot W T)
    (hA : ∀ i, ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemH12 (x t i) ∧ normH12Sq (x t i) ≤ B)
    (hB : ∀ i, ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T), MemH12 (y t i) ∧ normH12Sq (y t i) ≤ B)
    (hrx : ∀ t ∈ Icc 0 T, spinSummedDensity (x t) = ρ t)
    (hry : ∀ t ∈ Icc 0 T, spinSummedDensity (y t) = ρ t) : EqOn x y (Icc 0 T) ∧ EqOn V W (Icc 0 T) := by
  have ha := common_spin_state_bound fun i => (hA i).imp fun B hb => (boundedH12_iff_ae hT (hx i).1).2 hb
  have hb := common_spin_state_bound fun i => (hB i).imp fun B hb => (boundedH12_iff_ae hT (hy i).1).2 hb
  have fx := hx.reproducing_field hT hD hv hV hs hρ hrx
  have fy := hy.reproducing_field hT hD hv hW hs hρ hry
  refine hx.unique_of_spinVPsi hD hv hc hρ hr hpos hs hy hV.1.bdd (fun t ht => (hV.2 t ht).1)
    (fun t ht => (hW.2 t ht).1) ha hb ?_ ?_ ?_
  · exact fun t ht => ⟨hV.1.1 t ht, (hV.2 t ht).2, fun m =>
      by simpa only [spinSummedQ, Finset.sum_apply] using (fx t ht m).2⟩
  · exact fun t ht => ⟨hW.1.1 t ht, (hW.2 t ht).2, fun m =>
      by simpa only [spinSummedQ, Finset.sum_apply] using (fy t ht m).2⟩
  · intro t ht m
    simpa only [Finset.sum_neg_distrib, neg_inj] using ((fx t ht m).1.trans (fy t ht m).1.symm)

end DFT.Continuum.Torus.TDDFT
