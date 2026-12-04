/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.CurrentDefect

/-!
# Difference energy for two uniform-gauge current representations

The scalar parts of the two evolutions contribute a kinetic commutator.
Equality of the physical currents allows precisely the circulation difference
in the paramagnetic currents, and controls the resulting commutator in L².
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex

variable {N : ℕ} [NeZero N]

/-- The scalar Hamiltonians' contribution to the comparison energy is bounded
linearly by the joint error in H¹ state and circulation. -/
theorem scalar_comparison_energy {w : Fn 1} (hw : VeeAssumption w) {B BV L K D : ℝ}
    (hB : 0 ≤ B) (hV : 0 ≤ BV) (hL : 0 ≤ L) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ {fermionic : Bool} {ψ φ p q : Wf N 1} {v z n : Fn 1} {a b e : ℝ},
      MemHsN 2 ψ → MemHsN 2 φ → MemH12 ψ → MemH12 φ → normH12Sq ψ ≤ B → normH12Sq φ ≤ B →
      MemHs 2 v → MemHs 2 z → normHsSq 2 v ≤ BV → IsReal v → IsReal z →
      IsSymm fermionic ψ → IsSymm fermionic φ → MemL2 (dx n) → normL2Sq (dx n) ≤ D →
      paramagnetic ψ - paramagnetic φ = (2*(a-b)) • n →
      normHsSqN 1 (ψ-φ) ≤ e → (a-b)^2 ≤ e → normL2Sq (v-z) ≤ L*e →
      I • p = hamAct w v ψ → I • q = hamAct w z φ →
      2*(innerN (p-q) (hamAct w 0 (ψ-φ))).re + K*(2*(innerN (p-q) (ψ-φ)).re) ≤ C*e := by
  obtain ⟨C,hC,bound⟩ := orbital_energy_rate_with_defect (N := N) (by decide : 1 ≤ 3) hw hV hB hL hK
  refine ⟨C+D+L,by positivity,?_⟩
  intro fermionic ψ φ p q v z n a b e hψ hφ mψ mφ bψ bφ v2 z2 vb vr zr sψ sφ dn dnB cur he de ve hp hq
  have h := bound ψ φ p q v z e hψ hφ mψ mφ bψ bφ v2 z2 vb vr zr he hp hq ve
  let x := 2*((innerN (potAct (v-z) ψ) (kinAct ψ)).im -
    (innerN (potAct (v-z) φ) (kinAct φ)).im)
  have hd := kinetic_current_defect (vr.sub zr) (v2.sub z2).memL2 dn sψ sφ hψ hφ mψ mφ cur
  have hx : x^2 ≤ ((a-b)^2*normL2Sq (dx n) + normL2Sq (v-z))^2 := by
    change x^2 ≤ _ at hd
    nlinarith only [hd,sq_nonneg ((a-b)^2*normL2Sq (dx n) - normL2Sq (v-z))]
  have nz (f : Fn 1) : 0 ≤ normL2Sq f := tsum_nonneg fun _ => sq_nonneg _
  have absx := (sq_le_sq.mp hx)
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (nz _)) (nz _))] at absx
  have small := mul_le_mul de dnB (nz _) (de.trans' (sq_nonneg _))
  have lb : -x ≤ (a-b)^2*normL2Sq (dx n) + normL2Sq (v-z) := (neg_le_abs _).trans absx
  dsimp only [x] at lb
  linarith only [h,lb,small,ve]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
