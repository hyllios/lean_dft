/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Translation
import QM.ManyBody.UniformGas.Search

/-! # Similarities of bounded intensity gases -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Compression by a factor s, followed by translation. -/
def move (s : ℝ) (v x : X) := s⁻¹ • x + v

variable {s : ℝ} (v : X)

lemma move_measurable (s : ℝ) : Measurable (move s v) := by unfold move; fun_prop

lemma undo (hs : 0 < s) : Function.LeftInverse (move s⁻¹ (-(s • v))) (move s v) := by
  intro x
  simp [move, smul_add, smul_inv_smul₀ hs.ne']

lemma move_volume (hs : 0 < s) :
    volume.map (move s v) = ENNReal.ofReal (s ^ 3) • volume := by
  have he : move s v = (fun x ↦ x + v) ∘ (fun x ↦ s⁻¹ • x) := rfl
  rw [he, ← Measure.map_map (measurable_id'.add_const v) (by fun_prop),
    Measure.map_addHaar_smul volume (inv_ne_zero hs.ne'),
    Measure.map_smul _ (measurable_id'.add_const v).aemeasurable,
    (measurePreserving_add_right volume v).map_eq]
  simp [X, inv_pow, abs_of_pos hs]

lemma coulomb_move (hs : 0 < s) (x y : X) :
    coulomb (move s v x) (move s v y) = s * coulomb x y := by
  simp [move, coulomb, ← smul_sub, norm_smul, abs_of_pos hs, mul_comm]

lemma cost_move {n : ℕ} (hs : 0 < s) (a : Config n) :
    cost (move s v ∘ a) = s * cost a := by
  simp only [cost, cross, Function.comp_apply, coulomb_move v hs, Finset.mul_sum]

lemma move_config (s : ℝ) (n : ℕ) :
    Measurable (fun a : Config n ↦ move s v ∘ a) :=
  Measurable.of_eval fun i ↦ (move_measurable v s).comp (measurable_pi_apply i)

lemma move_bound {μ : Measure X} {M : ℝ} (hs : 0 < s) (hm : 0 ≤ M) (h : BoundedBy μ M) :
    BoundedBy (μ.map (move s v)) (M * s ^ 3) := by
  have he := Measure.map_mono h (move_measurable v s)
  rwa [Measure.map_smul _ (move_measurable v s).aemeasurable, move_volume v hs, smul_smul,
    ← ENNReal.ofReal_mul hm] at he

/-- Every realization can be transported by the same similarity. -/
def Gas.push (G : Gas) (hs : 0 < s) (v : X) : Gas where
  n := G.n
  P := G.P.map (fun a ↦ move s v ∘ a)
  prob := ⟨by
    rw [Measure.map_apply (move_config v s _) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  distinct := by
    apply (ae_map_iff (move_config v s _).aemeasurable (distinct_measurable _)).mpr
    exact G.distinct.mono fun _ ha ↦ (undo v hs).injective.comp ha
  finite := by
    apply (integrable_map_measure (cost_measurable _).aestronglyMeasurable
      (move_config v s _).aemeasurable).mpr
    convert G.finite.const_mul s using 1
    exact funext (cost_move v hs)
  bound := by
    obtain ⟨M, hm, hb⟩ := G.bound
    rw [intensity_map _ (move_measurable v s)]
    exact ⟨_, mul_nonneg hm (by positivity), move_bound v hs hm hb⟩

lemma Gas.density_push (G : Gas) (hs : 0 < s) :
    (G.push hs v).density = G.density.map (move s v) := intensity_map _ (move_measurable v s)

lemma Gas.energy_push (G : Gas) (hs : 0 < s) :
    (G.push hs v).energy = s * G.energy := by
  have he : intensity (G.push hs v).P = (intensity G.P).map (move s v) := G.density_push v hs
  have hd : direct (G.push hs v).P (G.push hs v).P = s * direct G.P G.P := by
    have hm := move_measurable v s
    unfold direct
    rw [he, Measure.map_prod_map _ _ hm hm, integral_map
      (hm.prodMap hm).aemeasurable (show Measurable (fun p : X × X ↦ coulomb p.1 p.2)
        from measurable_coulomb).aestronglyMeasurable]
    simp only [Prod.map_fst, Prod.map_snd, coulomb_move v hs, integral_const_mul]
  unfold Gas.energy
  rw [hd]
  simp only [Gas.push]
  erw [integral_map (move_config v s G.n).aemeasurable
    (cost_measurable G.n).aestronglyMeasurable]
  simp only [cost_move v hs, integral_const_mul]
  ring

lemma Available.push {μ : Measure X} (h : Available μ) (hs : 0 < s) :
    Available (μ.map (move s v)) := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨G.push hs v, G.density_push v hs⟩

private lemma push_le {μ : Measure X} (h : Available μ) (hs : 0 < s) :
    search (μ.map (move s v)) ≤ s * search μ := by
  rw [mul_comm, ← div_le_iff₀ hs]
  apply h.minorant
  intro G hG
  rw [div_le_iff₀ hs, mul_comm, ← hG, ← G.density_push v hs, ← G.energy_push v hs]
  exact Gas.upper _

/-- Exact homogeneity and translation invariance of the full search. -/
theorem similarity {μ : Measure X} (h : Available μ) (hs : 0 < s) :
    search (μ.map (move s v)) = s * search μ := by
  refine le_antisymm (push_le v h hs) ?_
  have he := push_le (-(s • v)) (h.push v hs) (inv_pos.mpr hs)
  rw [Measure.map_map (move_measurable _ _) (move_measurable _ _),
    (undo v hs).comp_eq_id, Measure.map_id, inv_mul_eq_div, le_div_iff₀ hs, mul_comm] at he
  exact he

end QM.ManyBody.UniformGas
end
