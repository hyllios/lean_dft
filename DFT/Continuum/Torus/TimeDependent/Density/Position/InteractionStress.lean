/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.QPsiBound
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import QM.ManyBody.Torus.Position.Marginal
import QM.ManyBody.Torus.Position.Current
import QM.ManyBody.Torus.Position.Vee

/-!
# The pair-interaction contribution to the force

## Main results

* `qVee_eq_marginal_symbol` identifies the Fourier coefficients of the interaction
  distribution in equation (2.5). The form bound on the pair multiplier makes its product
  with an H¹ state square integrable. Thus the differentiated density term can be tested
  with one weak derivative on either state without differentiating the potential.

All public statements are pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate
variable {D N : ℕ} [NeZero N]

private theorem first_summable {a : Wf N D} (ha : MemHsN 1 a) :
    Summable fun r => (1 + kSq (r 0)) * ‖a r‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (bracket_pos _).le (sq_nonneg _))
    (fun r => ?_) ha
  simpa only [pow_one] using mul_le_mul_of_nonneg_right
    (add_le_add_right (kSq_le_kSqN r 0) 1) (sq_nonneg ‖a r‖)

private theorem interaction_pair_mem (h01 : (1 : Fin N) ≠ 0) {V : Fn D} (hV : VeeAssumption V)
    {a : Wf N D} (ha : MemHsN 1 a) : MemL2N (vonOp V a) := by
  obtain ⟨C, hC, hform⟩ := hV.voFormBound
  simpa only [one_mul, MemL2N] using (von_bound h01 hV.real hV.even hV.summable_sq hC hform
    (W := fun _ => 1) (fun _ => one_pos) (fun _ _ => rfl) (c := a)
    (by simpa only [one_mul] using first_summable ha)).1

private theorem interaction_pair_ae (h01 : (1 : Fin N) ≠ 0)
    {w : UnitAddTorus (Fin D) → ℂ} (hw : PosVee w) {a : Wf N D} (ha : MemHsN 1 a) :
    ⇑(wfToL2 (vonOp (mFourierCoeff w) a) (interaction_pair_mem h01 (posVee_veeAssumption hw) ha))
      =ᵐ[torusMeasure (Fin N × Fin D)]
        fun y => w (proj 0 y - proj (1 : Fin N) y) * wfToL2 a (memL2N_of_memHsN ha) y := by
  refine ae_eq_of_mFourierCoeff_eq (integrable_torusL2 _)
    ((hw.memLp.comp_measurePreserving (measurePreserving_pairDiff h01.symm)).integrable_mul
      (Lp.memLp _)) fun n => ?_
  rw [mFourierCoeff_wfToL2_apply, mFourierCoeff_pairDiff_mul hw.memLp h01.symm]
  simp only [vonOp, mFourierCoeff_wfToL2_apply]
  refine tsum_congr fun q => ?_
  rw [← Function.uncurry_curry n, curry_sub_pairMom h01.symm, Function.curry_uncurry]
  rfl

private theorem pair_congr_ae {f f' g g' : UnitAddTorus (Fin N × Fin D) → ℂ}
    (hf : f =ᵐ[torusMeasure _] f') (hg : g =ᵐ[torusMeasure _] g') :
    rhoBilFn f g =ᵐ[torusMeasure _] rhoBilFn f' g' := by
  have hp : (fun x => conj (f x) * g x) =ᵐ[torusMeasure _] fun x => conj (f' x) * g' x := by
    filter_upwards [hf, hg] with x hx hy
    rw [hx, hy]
  filter_upwards [marginal_congr_ae hp] with x hx
  exact congrArg ((N : ℂ) * ·) hx

private theorem analytic_pair {x y : Wf N D} (hx : MemL2N x) (hy : MemL2N y) (m : Mom D) :
    Summable fun r => conj (x r) * y (Function.update r 0 (r 0 + m)) := by
  simpa only [update_zero_add] using summable_pairS hx hy (Pi.single 0 m)

theorem interaction_commutator (h01 : (1 : Fin N) ≠ 0) {V : Fn D} (hV : VeeAssumption V)
    {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b) (m : Mom D) :
    (N : ℂ) * qVee V a b m = (kSq m : ℂ) * rhoBil a (vonOp V b) m +
      rhoBil (qbDm m a) (vonOp V b) m - rhoBil (vonOp V a) (qbDm m b) m := by
  obtain ⟨C, hC, hform⟩ := hV.voFormBound
  let S (r : Fin N → Mom D) := Function.update r 0 (r 0 + m)
  have hd := qb_memL2N_qbDm m (first_summable hb)
  have hs : MemL2N (fun r => qbDm m b (S r)) :=
    ((shiftFirst m).summable_iff (f := fun r => ‖qbDm m b r‖ ^ 2)).mpr hd
  have hsym := von_sym h01 hV.real hV.even hV.summable_sq hC hform (first_summable ha) hs
  let x (r : Fin N → Mom D) := conj (a r) * vonOp V b (S r)
  let y (r : Fin N → Mom D) := conj (qbDm m a r) * vonOp V b (S r)
  let z (r : Fin N → Mom D) := conj (a r) * vonOp V (fun p => qbDm m b (S p)) r
  have hpart (r) : conj (a r) * qbJ V b m r = (kSq m : ℂ) * x r + y r - z r := by
    rw [(qb_J_eq h01 hV.summable_sq (memL2N_of_memHsN hb) hd r).2,
      qb_vonOp_shift h01 V (qbDm m b), fb_kDot_add_self]
    simp only [x, y, z, S, qbDm, map_mul, conj_ofReal]
    push_cast
    ring
  have hx : Summable x := analytic_pair (memL2N_of_memHsN ha) (interaction_pair_mem h01 hV hb) m
  have hy : Summable y := analytic_pair (qb_memL2N_qbDm m (first_summable ha))
    (interaction_pair_mem h01 hV hb) m
  rw [qVee_eq_qbJ, tsum_congr hpart, ((hx.mul_left _).add hy).tsum_sub (Summable.of_norm hsym.1),
    (hx.mul_left _).tsum_add hy, tsum_mul_left]
  change (N : ℂ) * ((kSq m * ∑' r, x r) + ∑' r, y r - ∑' r, conj (a r) *
    vonOp V (fun p => qbDm m b (S p)) r) = _
  rw [hsym.2.2]
  simp only [rhoBil, x, y, S]
  ring

theorem directional_pair {a b A B : Wf N D}
    (ha : MemHsN 1 a) (hb : MemHsN 1 b) (hA : MemL2N A) (hB : MemL2N B) (m : Mom D) :
    rhoBil (qbDm m a) B m - rhoBil A (qbDm m b) m =
      I * ∑ i, (kComp m i : ℂ) * (rhoBil (derivCoeff a i) B m + rhoBil A (derivCoeff b i) m) := by
  let S (r : Fin N → Mom D) := Function.update r 0 (r 0 + m)
  let X (i : Fin D) (r : Fin N → Mom D) := conj (derivCoeff a i r) * B (S r)
  let Y (i : Fin D) (r : Fin N → Mom D) := conj (A r) * derivCoeff b i (S r)
  have hX (i) : Summable (X i) := analytic_pair (memL2N_derivCoeff ha i) hB m
  have hY (i) : Summable (Y i) := analytic_pair hA (memL2N_derivCoeff hb i) m
  have hs (i) := ((hX i).add (hY i)).mul_left (I * (kComp m i : ℂ))
  have heq (r : Fin N → Mom D) :
      conj (qbDm m a r) * B (S r) - conj (A r) * qbDm m b (S r) =
        ∑ i, I * (kComp m i : ℂ) * (X i r + Y i r) := by
    simp only [qbDm, X, Y, derivCoeff, map_mul, conj_I, conj_ofReal, map_intCast, map_ofNat]
    rw [← sum_kComp_mul m (r 0), ← sum_kComp_mul m ((S r) 0)]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [kComp]
    push_cast
    ring_nf
    simp [sub_eq_add_neg]
  have hsD1 := analytic_pair (qb_memL2N_qbDm m (first_summable ha)) hB m
  have hsD2 := analytic_pair hA (qb_memL2N_qbDm m (first_summable hb)) m
  change N * (∑' r, conj (qbDm m a r) * B (S r)) - N * (∑' r, conj (A r) * qbDm m b (S r)) = _
  rw [← mul_sub, ← hsD1.tsum_sub hsD2, tsum_congr heq, Summable.tsum_finsetSum fun i _ => hs i]
  simp only [Finset.mul_sum, tsum_mul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hX i).tsum_add (hY i)]
  simp only [X, Y, rhoBil, S]
  ring

/-- The position-space pair stress in equation (2.5), tested on one Fourier character.
The unnormalized pair marginal of the paper is `rhoBilFn / N`. The multiply differentiated
product splits with the weak derivative on each state. -/
theorem qVee_eq_marginal_symbol (h01 : (1 : Fin N) ≠ 0)
    {w : UnitAddTorus (Fin D) → ℂ} (hw : PosVee w)
    {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b)
    (ga gb : Fin D → TorusL2 (Fin N × Fin D))
    (hga : ∀ i, HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 a (memL2N_of_memHsN ha)) (ga i))
    (hgb : ∀ i, HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 b (memL2N_of_memHsN hb)) (gb i))
    (m : Mom D) :
    let ψ := wfToL2 a (memL2N_of_memHsN ha)
    let φ := wfToL2 b (memL2N_of_memHsN hb)
    let W := fun y => w (proj 0 y - proj (1 : Fin N) y)
    (N : ℂ) * qVee (mFourierCoeff w) a b m =
      (kSq m : ℂ) * mFourierCoeff (rhoBilFn ψ (W * ⇑φ)) m +
        I * ∑ i, (kComp m i : ℂ) *
          (mFourierCoeff (rhoBilFn (ga i) (W * ⇑φ)) m +
            mFourierCoeff (rhoBilFn (W * ⇑ψ) (gb i)) m) := by
  let V := mFourierCoeff w
  have hV := posVee_veeAssumption hw
  let A := vonOp V a
  let B := vonOp V b
  have hA : MemL2N A := interaction_pair_mem h01 hV ha
  have hB : MemL2N B := interaction_pair_mem h01 hV hb
  have hpa := (interaction_pair_ae h01 hw ha).symm
  have hpb := (interaction_pair_ae h01 hw hb).symm
  let W := fun y => w (proj 0 y - proj (1 : Fin N) y)
  change W * ⇑(wfToL2 a (memL2N_of_memHsN ha)) =ᵐ[_] ⇑(wfToL2 A hA) at hpa
  change W * ⇑(wfToL2 b (memL2N_of_memHsN hb)) =ᵐ[_] ⇑(wfToL2 B hB) at hpb
  dsimp only
  have hleft (i) : ga i = wfToL2 (derivCoeff a i) (memL2N_derivCoeff ha i) :=
    eq_of_mFourierCoeff_eq fun n => (mFourierCoeff_of_hasWeakDerivMulti_zero _ (hga i) n).trans
      (mFourierCoeff_wfToL2_apply _ _ _).symm
  have hright (i) : gb i = wfToL2 (derivCoeff b i) (memL2N_derivCoeff hb i) :=
    eq_of_mFourierCoeff_eq fun n => (mFourierCoeff_of_hasWeakDerivMulti_zero _ (hgb i) n).trans
      (mFourierCoeff_wfToL2_apply _ _ _).symm
  have hmap {f g : UnitAddTorus (Fin N × Fin D) → ℂ} {c d : Wf N D}
      {hc : MemL2N c} {hd : MemL2N d}
      (hf : f =ᵐ[torusMeasure _] ⇑(wfToL2 c hc)) (hg : g =ᵐ[torusMeasure _] ⇑(wfToL2 d hd)) :
      mFourierCoeff (rhoBilFn f g) m = rhoBil c d m :=
    (mFourierCoeff_congr_ae (pair_congr_ae hf hg) _).trans (mFourierCoeff_rhoBilFn _ _ _ _ _)
  rw [hmap (c := a) (hc := memL2N_of_memHsN ha) Filter.EventuallyEq.rfl hpb,
    interaction_commutator h01 hV ha hb m, add_sub_assoc,
    directional_pair ha hb hA hB]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [hleft, hright, hmap Filter.EventuallyEq.rfl hpb, hmap hpa Filter.EventuallyEq.rfl]
/-- An H¹ state multiplied by one physical pair interaction is in L². If both particle
labels coincide the pullback is constant. -/
theorem memLp_pairDiff_mul_of_posVee {w : UnitAddTorus (Fin D) → ℂ} (hw : PosVee w)
    {a : Wf N D} (ha : MemHsN 1 a) :
    MemLp (fun y => w (proj 0 y - proj (1 : Fin N) y) * wfToL2 a (memL2N_of_memHsN ha) y)
      2 (torusMeasure (Fin N × Fin D)) := by
  by_cases h01 : (1 : Fin N) = 0
  · simpa only [h01, sub_self] using (Lp.memLp (wfToL2 a (memL2N_of_memHsN ha))).const_mul (w 0)
  · exact (memLp_congr_ae (interaction_pair_ae h01 hw ha)).mp (Lp.memLp _)

end DFT.Continuum.Torus.TimeDependent.Density
