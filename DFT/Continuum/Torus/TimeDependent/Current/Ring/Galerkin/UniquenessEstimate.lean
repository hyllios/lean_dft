/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.StateStability

/-!
# Comparing two representing uniform-gauge drives

When the input density and physical current coincide, the difference of the
circulation rates and the scalar potentials is controlled by the ordinary H¹
distance between the states and the difference of the circulations.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

variable {N : ℕ} [NeZero N]

private theorem weak_le_l2 {f : Fn 1} (hf : MemL2 f) : weakNormSq f ≤ normL2Sq f := by
  have le k : (1+kSq k)⁻¹ * ‖f k‖^2 ≤ ‖f k‖^2 := by
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith [kSq_nonneg k]))
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_pos.mpr (bracket_pos k)).le
    (sq_nonneg _)) le hf
  exact hs.tsum_le_tsum le hf

/-- The unpenalized feedback comparison for two candidate representations of
the same current and density. The difference of states enters in H¹ only. -/
theorem representing_drive_difference {w : Fn 1} (hw : VeeAssumption w) {B c M : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {u : Inputs}, u.Regular c B → ∀ {a b : ℝ}, a^2 ≤ M → b^2 ≤ M →
      ∀ {ψ φ : Wf N 1}, MemH12 ψ → MemH12 φ → normH12Sq ψ ≤ M → normH12Sq φ ≤ M →
      (u.rate w a ψ - u.rate w b φ)^2 +
        normL2Sq (scalarDrive u.n u.J u.Jt w a ψ - scalarDrive u.n u.J u.Jt w b φ) ≤
        C * (normHsSqN 1 (ψ-φ) + (a-b)^2) := by
  obtain ⟨K,hK,states⟩ := state_drive_difference (N := N) hw hc hB
  obtain ⟨L,hL,nums⟩ := numerator_difference (N := N) hw hB hM
  obtain ⟨D,hD,drive⟩ := weak_drive_difference hc hB
  obtain ⟨_,_,num⟩ := numerator_bound (N := N) hw hB
  refine ⟨4*K*M+2*D*L,by positivity,?_⟩
  intro u reg a b ha hb ψ φ hψ hφ bψ bφ
  let V (p : ℝ) (x : Wf N 1) := scalarDrive u.n u.J u.Jt w p x
  let F (p : ℝ) (x : Wf N 1) := numerator u.n u.J u.Jt w p x
  have fm p x (hx : MemH12 x) : MemHs 1 (F p x) :=
    (num _ _ _ reg.n_hs reg.n_bound reg.j_hs reg.j_bound reg.jt_hs reg.jt_bound p x hx).1
  have vm p x (hx : MemH12 x) : MemL2 (V p x) := by
    obtain ⟨_,_,bd⟩ := drive_bound hc hB
    exact (bd u.n (F p x) reg.n_hs reg.n_bound reg.floor (fm p x hx)).2.1.memL2
  have h₁ := states (u := u) reg a (ψ := ψ) (φ := φ) hψ hφ
  have e := sq_nonneg (a-b)
  have ud : u.Difference u ((a-b)^2) := by
    constructor <;> simpa [normL2Sq] using e
  have h₂ := nums reg reg ud e ha hb le_rfl hφ hφ bφ bφ
    (by simpa [normH12Sq] using e)
  have negs := (weak_le_l2 ((fm a φ hφ).sub (fm b φ hφ)).memL2).trans h₂
  have h₃ := (drive _ _ _ reg.n_hs reg.n_bound reg.n_real reg.floor (fm a φ hφ) (fm b φ hφ)).trans
    (mul_le_mul_of_nonneg_left negs hD)
  change (u.rate w a φ - u.rate w b φ)^2 + normL2Sq (V a φ-V b φ) ≤ _ at h₃
  change (u.rate w a ψ - u.rate w a φ)^2 + normL2Sq (V a ψ-V a φ) ≤ _ at h₁
  change _ + normL2Sq (V a ψ - V b φ) ≤ _
  have q : normL2Sq (V a ψ - V b φ) ≤
      2*normL2Sq (V a ψ-V a φ)+2*normL2Sq (V a φ-V b φ) := by
    exact nx_normL2Sq_sub_le (qb_memL2_sub (vm a ψ hψ) (vm a φ hφ))
      (qb_memL2_sub (vm a φ hφ) (vm b φ hφ))
  have hp := mul_le_mul_of_nonneg_left (add_le_add bψ bφ)
    (mul_nonneg hK (ne_normHsSqN_nonneg 1 (ψ-φ)))
  nlinarith only [h₁,h₃,q,hp,sq_nonneg ((u.rate w a ψ-u.rate w a φ) -
    (u.rate w a φ-u.rate w b φ)),mul_nonneg (mul_nonneg hD hL) (ne_normHsSqN_nonneg 1 (ψ-φ)),
    mul_nonneg (mul_nonneg hK hM) e]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
