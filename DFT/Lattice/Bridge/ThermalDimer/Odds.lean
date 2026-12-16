/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Charge

/-!
# Inverting two Fermi occupations

At fixed total charge the separation of the two inferred
levels grows strictly with the population difference.

## Main results

* `level_iff` inverts each population.
* `increasing` gives the monotone energy separation.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

def level (β p : ℝ) := log ((1-p)/p) / β

lemma ratio_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < (1-p)/p :=
  div_pos (sub_pos.mpr hp.2) hp.1

theorem level_iff (hb : 0 < β) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    fermi β z = p ↔ z = level β p := by
  have he : fermi β (level β p) = p := by
    rw [fermi,level,mul_div_cancel₀ _ hb.ne',exp_log (ratio_pos hp)]
    have hh := hp.1
    rw [show 1+(1-p)/p = p⁻¹ by field_simp; ring,inv_inv]
  exact ⟨fun h => (decreasing hb).injective (h.trans he.symm),by rintro rfl; exact he⟩

def cap (n : ℝ) := min n (2-n)
def leftPop (n d : ℝ) := (n+d)/2
def rightPop (n d : ℝ) := (n-d)/2
def gap (β n d : ℝ) := level β (rightPop n d) - level β (leftPop n d)

lemma valid (hd : 0 ≤ d) (hu : d < cap n) :
    leftPop n d ∈ Set.Ioo (0 : ℝ) 1 ∧ rightPop n d ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hu
  simp only [Set.mem_Ioo,leftPop,rightPop]
  constructor <;> constructor <;> linarith

lemma level_anti (hb : 0 < β) : StrictAntiOn (level β) (Set.Ioo 0 1) := by
  intro p hp q hq h
  apply (decreasing hb).lt_iff_gt.mp
  rw [(level_iff hb hp _).mpr rfl,(level_iff hb hq _).mpr rfl]
  exact h

theorem increasing (hb : 0 < β) (n : ℝ) :
    StrictMonoOn (gap β n) (Set.Ico 0 (cap n)) := by
  intro u hu v hv h
  obtain ⟨hp,hq⟩ := valid hu.1 hu.2
  obtain ⟨hs,ht⟩ := valid hv.1 hv.2
  exact sub_lt_sub (level_anti hb ht hq (by unfold rightPop; linarith))
    (level_anti hb hp hs (by unfold leftPop; linarith))

lemma gap_pos (hb : 0 < β) (hd : 0 < d) (hu : d < cap n) : 0 < gap β n d := by
  obtain ⟨hp,hq⟩ := valid hd.le hu
  exact sub_pos.mpr (level_anti hb hq hp (by unfold leftPop rightPop; linarith))

lemma continuous_level (β : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousAt (level β) p := by
  have hn := hp.1.ne'
  exact ((((continuousAt_const.sub continuousAt_id).div continuousAt_id hn).log
    (ratio_pos hp).ne').div_const β)

end

end DFT.Lattice.Bridge.ThermalDimer
