/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.NLS.QPsiBound
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Unique
import QM.ManyBody.Torus.Position.Marginal
import QM.ManyBody.Torus.Position.Current

/-!
# The kinetic stress in position space

## Main results

* `qKin_eq_marginal_symbol` identifies the Fourier coefficients of the double divergence
  of the kinetic stress tensor in equation (2.5). Each tensor component is the bilinear
  marginal of first weak derivatives, an L¹ function for H¹ states.

All public statements are pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open MeasureTheory UnitAddTorus ForMathlib Complex
open scoped ComplexConjugate
variable {D N : ℕ} [NeZero N]

private theorem stress_derivative {u : Wf N D} (hu : MemHsN 1 u)
    {g : TorusL2 (Fin N × Fin D)} {i : Fin D}
    (h : HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 u (memL2N_of_memHsN hu)) g) :
    g = wfToL2 (derivCoeff u i) (memL2N_derivCoeff hu i) :=
  eq_of_mFourierCoeff_eq fun n => (mFourierCoeff_of_hasWeakDerivMulti_zero _ h n).trans
    (mFourierCoeff_wfToL2_apply _ _ _).symm

/-- Testing on a character identifies the distributional symbol for the kinetic stress
of any pair of H¹ many-body states. Each term uses the physical first-particle marginal. -/
theorem qKin_eq_marginal_symbol {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b)
    (ga gb : Fin D → TorusL2 (Fin N × Fin D))
    (hga : ∀ i, HasWeakDerivMulti (Pi.single (0, i) 1) (wfToL2 a (memL2N_of_memHsN ha)) (ga i))
    (hgb : ∀ j, HasWeakDerivMulti (Pi.single (0, j) 1) (wfToL2 b (memL2N_of_memHsN hb)) (gb j))
    (m : Mom D) :
    (N : ℂ) * qKin a b m = ∑ i, ∑ j,
      (kComp m i : ℂ) * kComp m j * mFourierCoeff (rhoBilFn (ga i) (gb j)) m := by
  have hc (i j : Fin D) : mFourierCoeff (rhoBilFn (ga i) (gb j)) m =
      rhoBil (derivCoeff a i) (derivCoeff b j) m := by
    rw [stress_derivative ha (hga i), stress_derivative hb (hgb j), mFourierCoeff_rhoBilFn]
  simp only [hc, rhoBil]
  let T (i j : Fin D) (p : Fin N → Mom D) :=
    ((kComp m i : ℂ) * kComp m j) * (conj (derivCoeff a i p) *
      derivCoeff b j (Function.update p 0 (p 0 + m)))
  have hs (i j : Fin D) : Summable (T i j) := by
    simpa only [T, update_zero_add] using
      (summable_pairS (memL2N_derivCoeff ha i) (memL2N_derivCoeff hb j)
        (Pi.single 0 m)).mul_left ((kComp m i : ℂ) * kComp m j)
  have heq (i j : Fin D) :
      (kComp m i : ℂ) * kComp m j * ((N : ℂ) * ∑' p, conj (derivCoeff a i p) *
        derivCoeff b j (Function.update p 0 (p 0 + m))) = N * ∑' p, T i j p := by
    simp only [T, tsum_mul_left]
    ring
  simp only [heq, ← Finset.mul_sum]
  congr 1
  simp_rw [← Summable.tsum_finsetSum fun j _ => hs _ j]
  rw [qKin, ← Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => hs i j]
  refine tsum_congr fun p => ?_
  rw [← sum_kComp_mul m (p 0), ← sum_kComp_mul m (p 0 + m)]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [T, derivCoeff, map_mul, conj_I, conj_ofReal, map_ofNat, map_intCast,
    Function.update_self, kComp]
  push_cast
  ring_nf
  simp

end DFT.Continuum.Torus.TimeDependent.Density
