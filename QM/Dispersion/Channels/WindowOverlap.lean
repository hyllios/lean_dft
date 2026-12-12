/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.NeutralWindow

/-!
# Hilbert-space representation of the neutral-channel penalty
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "σ" => Equiv.swap (0 : Fin 2) 1

/-- Molecular neutral channel with electron one assigned to the second nucleus. -/
noncomputable def molecularWindow (z : E) : H := translateState (posAdj 1 z) (localizedGround z)

private lemma molecularWindow_ae (z : E) :
    ⇑(molecularWindow z) =ᵐ[volume] fun x => ((partJ (‖z‖/4) {1} x * assignedOrbital 0 z x : ℝ):ℂ) := by
  let a := posAdj (1 : Fin 2) z
  have mp := (measurePreserving_sub_right volume a).quasiMeasurePreserving
  filter_upwards [translateState_ae a (localizedGround z),mp.ae_eq_comp (localizedGround_ae z),
    mp.ae_eq_comp continuumGround_ae] with x ht hl hg
  change localizedGround z (x-a) = (neutralWindow z (x-a):ℂ)*continuumGround (x-a) at hl
  change continuumGround (x-a) = (neutralProductOrbital 0 (x-a):ℂ) at hg
  change translateState a (localizedGround z) x = _
  rw [ht,hl,hg,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have p (i : Fin 2) : pos i (x-a) = pos i x - (if i=1 then z else 0) := by
    rw [← pos_sub (N := 2),pos_posAdj]
  rw [show neutralWindow z (x-a) = partJ (‖z‖/4) {1} x by simp [neutralWindow,a]]
  rw [neutralProductOrbital,assignedOrbital,p 0,p 1]
  simp

private lemma swap_window (L : ℝ) (x : S) :
    partJ L {1} (electronPerm σ x) = partJ L {0} x := by
  simp only [partJ,Fin.prod_univ_two,partFactor,radSq]
  rw [pos_electronPerm σ 0 x,pos_electronPerm σ 1 x]
  simp [mul_comm]

private lemma swap_orbital (z : E) (x : S) :
    assignedOrbital 0 z (electronPerm σ x) = assignedOrbital z 0 x := by
  unfold assignedOrbital
  rw [pos_electronPerm σ 0 x,pos_electronPerm σ 1 x]
  simp [mul_comm]

private lemma swappedWindow_ae (z : E) :
    ⇑(exchange σ (molecularWindow z)) =ᵐ[volume] fun x => ((partJ (‖z‖/4) {0} x * assignedOrbital z 0 x : ℝ):ℂ) := by
  have mp := (electronPerm σ).measurePreserving
  filter_upwards [Lp.coeFn_compMeasurePreserving (molecularWindow z) mp,mp.quasiMeasurePreserving.ae_eq_comp (molecularWindow_ae z)] with x he hw
  refine he.trans (hw.trans ?_)
  change ((partJ _ {1} (electronPerm σ x)*assignedOrbital 0 z (electronPerm σ x) : ℝ):ℂ) = _
  rw [swap_window,swap_orbital]

private lemma window_inner (u : H) (z : E) (s : Finset (Fin 2)) (a b : E)
    (hu : ⇑u =ᵐ[volume] fun x => ((partJ (‖z‖/4) s x * assignedOrbital a b x : ℝ):ℂ))
    (f : 𝓢(S,ℂ)) :
    inner ℂ u (schwartzIncl volume f) =
      ∫ x, (assignedOrbital a b x : ℂ)*cutMul (partJ (‖z‖/4) s) f x := by
  rw [inner_eq_integral_conj_mul]
  apply integral_congr_ae
  filter_upwards [hu,schwartzIncl_coe_ae f] with x he hf
  rw [he,hf,Complex.conj_ofReal,Complex.ofReal_mul,cutMul_apply (hasTemperateGrowth_partJ _ _)]
  ring

theorem neutral_penalty_eq (z : E) (hz : z ≠ 0) (f : 𝓢(S,ℂ)) :
    ∑ s, ‖channelOverlap z s f‖^2 =
      ‖inner ℂ (molecularWindow z) (schwartzIncl volume f)‖^2 +
      ‖inner ℂ (exchange σ (molecularWindow z)) (schwartzIncl volume f)‖^2 := by
  rw [sum_channelOverlap z hz f,window_inner _ _ _ _ _ (molecularWindow_ae z),
    window_inner _ _ _ _ _ (swappedWindow_ae z)]

end QM.Dispersion
