/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Charges

/-!
# Exact range of spin data at a crossing

The polarized weights are the positive and negative parts of
the total magnetization. The neutral fraction fixes the remaining
amplitudes up to one phase.

## Main results

* `range_iff` gives the complete set of measured spin pairs.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

def Allowed (t U h g M : ℝ) : Prop :=
  |M| ≤ 1 ∧ (edge t U h g = binding t U h ∨ |M| = 1) ∧
  (0 < M → edge t U h g = g) ∧ (M < 0 → edge t U h g = -g)

lemma allowed (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : energy s t U h g = -edge t U h g) : Allowed t U h g (total s) := by
  obtain ⟨_,ha,hp,hq⟩ := (ground ht hu hs).mp he
  have hw := middle_weight ht hu hs he
  refine ⟨by linarith [middle_nonneg s],ha.imp_right (fun hz => by linarith),?_,?_⟩
  · intro hm
    apply hp.resolve_right
    intro hz
    exact (sq_nonneg ‖s.q‖).not_gt (by simpa [total,hz] using hm)
  intro hm
  apply hq.resolve_right
  intro hz
  exact (sq_nonneg ‖s.p‖).not_gt (by simpa [total,hz] using hm)

def amp (w : ℝ) := Complex.ofReal (√w)

lemma amp_sq {w : ℝ} (hw : 0 ≤ w) : ‖amp w‖ ^ 2 = w := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hw]

variable {M m : ℝ}

lemma realize (ht : 0 < t) (hu : 0 < U) (ha : Allowed t U h g M) :
    ∃ s : Sector, s.unit ∧ energy s t U h g = -edge t U h g ∧ total s = M := by
  obtain ⟨hb,hc,hp,hq⟩ := ha
  have hw := mix_positive t U h
  let z := amp ((1 - |M|) / (2 * mixing t U h))
  let p := amp ((|M| + M) / 2)
  let q := amp ((|M| - M) / 2)
  have hz : 2 * mixing t U h * ‖z‖ ^ 2 = 1 - |M| := by
    unfold z
    rw [amp_sq (div_nonneg (by linarith) (by positivity)),mul_div_cancel₀ _ (by positivity)]
  have he : ‖p‖ ^ 2 = (|M| + M) / 2 := amp_sq (by linarith [neg_le_abs M])
  have hf : ‖q‖ ^ 2 = (|M| - M) / 2 := amp_sq (by linarith [le_abs_self M])
  have hs : (family t U h z p q).unit := by
    rw [family_unit,hz,he,hf]
    ring
  refine ⟨_,hs,(ground ht hu hs).mpr ⟨⟨z,rfl⟩,?_,?_,?_⟩,?_⟩
  · rw [family_mass,hz]
    exact hc.imp_right fun hh => by rw [hh,sub_self]
  · rcases lt_or_ge 0 M with hh|hh
    · exact .inl (hp hh)
    exact .inr (show p = 0 from vanish (by rw [he,abs_of_nonpos hh]; ring))
  · rcases lt_or_ge M 0 with hh|hh
    · exact .inl (hq hh)
    exact .inr (show q = 0 from vanish (by rw [hf,abs_of_nonneg hh]; ring))
  change ‖p‖ ^ 2 - ‖q‖ ^ 2 = M
  rw [he,hf]
  ring

def Reports (t U h g M m : ℝ) : Prop :=
  ∃ s : Sector, s.unit ∧ energy s t U h g = -edge t U h g ∧ total s = M ∧ s.moment = m

theorem range_iff (ht : 0 < t) (hu : 0 < U) :
    Reports t U h g M m ↔ Allowed t U h g M ∧ m = (1 - |M|) * staggered t U h := by
  constructor
  · rintro ⟨s,hs,he,rfl,rfl⟩
    exact ⟨allowed ht hu hs he,(populations ht hu hs he).2.2.1⟩
  rintro ⟨ha,rfl⟩
  obtain ⟨s,hs,he,rfl⟩ := realize ht hu ha
  exact ⟨_,hs,he,rfl,(populations ht hu hs he).2.2.1⟩

end

end DFT.Lattice.Bridge.Magnetization
