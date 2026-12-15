/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Splitting
import DFT.Continuum.ThomasFermi.SmallAtom

/-!
# Teller's theorem for two arbitrary groups of nuclei

The excess density is admissible for the second fragment. Either it
costs more than the isolated minimum or it is itself a minimizer, in
which case strict positivity of its screened field finishes the proof.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c : ℝ} {V U ρ σ : X → ℝ} {K L : ℕ} {Z : Fin K → ℝ} {Y : Fin K → X}
  {W : Fin L → ℝ} {P : Fin L → X}

/-- Neutral electronic minimum, without the nuclear repulsion. -/
def electronic (c : ℝ) (Z : Fin K → ℝ) (Y : Fin K → X) :=
  minimum c (nuclear Z Y) (∑ i, Z i)

/-- Nuclear interaction between the two groups. -/
def repulsion (Z : Fin K → ℝ) (Y : Fin K → X) (W : Fin L → ℝ) (P : Fin L → X) :=
  ∑ i, Z i * nuclear W P (Y i)

theorem neutral_state [Nonempty (Fin K)] (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (Y : Fin K → X) :
    ∃ ρ, Equilibrium c (nuclear Z Y) ρ ∧ (∫ x, ρ x) = ∑ i, Z i ∧
      energy c (nuclear Z Y) ρ = electronic c Z Y := by
  have hn := Finset.sum_pos (s := Finset.univ) (fun i _ => hZ i) Finset.univ_nonempty
  have hz := fun i => (hZ i).le
  obtain ⟨ρ, h⟩ := relaxed hc (molecule hz Y) hn.le
  exact ⟨ρ, h.equilibrium hc hZ, h.saturated hc hz hn le_rfl, h.attains⟩

private theorem excess (h : Trial ρ) (k : Trial σ) (he : ρ ≤ᵐ[volume] σ) :
    ∃ b, Trial b ∧ (ρ + b) =ᵐ[volume] σ := by
  let b := fun x => max (σ x - ρ x) 0
  have hm : Measurable b := (k.meas.sub h.meas).max measurable_const
  have hn (x) : 0 ≤ b x := le_max_right _ _
  have hl (x) : b x ≤ σ x := max_le (sub_le_self _ (h.nn x)) (k.nn x)
  refine ⟨b, ⟨hm, hn, k.mass.mono_nonneg hm.aestronglyMeasurable
    (.of_forall hn) (.of_forall hl), ?_⟩, ?_⟩
  · exact k.kin.mono_nonneg (by unfold power; fun_prop)
      (.of_forall fun x => power_nonneg (hn x))
      (.of_forall fun x => Real.rpow_le_rpow (hn x) (hl x) (by norm_num))
  · filter_upwards [he] with x hx
    simp [b, max_eq_left (sub_nonneg.mpr hx)]

theorem field_congr (he : ρ =ᵐ[volume] σ) : field ρ = field σ := by
  funext x
  exact integral_congr_ae (he.mono fun _ hy => congrArg (point (_ - x) * ·) hy)

private theorem energy_congr (h : Trial ρ) (k : Trial σ) (he : ρ =ᵐ[volume] σ) :
    energy c V ρ = energy c V σ := by
  rw [energy, energy, coul_field h h, coul_field k k, field_congr he]
  exact congrArg₂ (· + ·) (integral_congr_ae (he.mono fun x hx => by simp [site, hx]))
    (congrArg (· / 2) (integral_congr_ae (he.mono fun x hx => by simp [hx])))

private theorem equilibrium_congr (h : Trial ρ) (k : Equilibrium c V σ)
    (he : ρ =ᵐ[volume] σ) : Equilibrium c V ρ := by
  refine ⟨h, ?_⟩
  rw [field_congr he]
  exact he.trans k.equation

private theorem attraction_eq (h : Trial ρ) (Z : Fin K → ℝ) (Y : Fin K → X) :
    (∫ x, nuclear Z Y x * ρ x) = ∑ i, Z i * field ρ (Y i) := by
  simp only [nuclear, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    ((unit_charge (Y i)).attraction h).const_mul (Z i))]
  simp only [integral_const_mul, field]

private theorem strict_cost [Nonempty (Fin K)] [Nonempty (Fin L)]
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hW : ∀ j, 0 < W j)
    (hd : ∀ i j, Y i ≠ P j) (h : Admissible (∑ j, W j) σ)
    (hs : ∀ i, field σ (Y i) ≤ nuclear W P (Y i)) :
    electronic c W P + (∫ x, nuclear Z Y x * σ x) <
      energy c (nuclear W P) σ + repulsion Z Y W P := by
  rw [attraction_eq h.toTrial]
  have hw := molecule (fun i => (hW i).le) P
  rcases (h.lower hc hw).eq_or_lt with he | hl
  · have hm : Minimizer c (nuclear W P) (∑ j, W j) σ := ⟨h, he.symm⟩
    rw [electronic, he, add_lt_add_iff_left]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left ((hm.equilibrium hc hW).positive hc hW (hd i)) (hZ i)
  · exact add_lt_add_of_lt_of_le hl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hs i) (hZ i).le)

/-- Strict no-binding for a neutral molecule partitioned into two
nonempty fragments. Intrafragment repulsions cancel on both sides. -/
theorem teller [Nonempty (Fin K)] [Nonempty (Fin L)]
    (hc : 0 < c) (hZ : ∀ i, 0 < Z i) (hW : ∀ j, 0 < W j)
    (hd : ∀ i j, Y i ≠ P j) :
    electronic c Z Y + electronic c W P <
      electronic c (Fin.append Z W) (Fin.append Y P) + repulsion Z Y W P := by
  obtain ⟨a, ha, ma, ea⟩ := neutral_state hc hZ Y
  have : Nonempty (Fin (K + L)) := Nonempty.map (Fin.castAdd L) inferInstance
  obtain ⟨u, hu, mu, eu⟩ := neutral_state hc (combined_pos hZ hW) (Fin.append Y P)
  have he : nuclear (Fin.append Z W) (Fin.append Y P) = nuclear Z Y + nuclear W P :=
    funext (combined_potential Z Y W P)
  rw [he] at hu eu
  obtain ⟨b, hb, heq⟩ := excess ha.toTrial hu.toTrial (ha.monotone hu hc hW (fun _ => rfl))
  have hl : Trial (a + b) := ha.toTrial.add hb
  have hk := equilibrium_congr hl hu heq
  have hs : ∀ i, field b (Y i) ≤ nuclear W P (Y i) := by
    intro i
    have hh := ha.compare hk hc hW (fun _ => rfl) (hd i)
    rw [field_add ha.toTrial hb] at hh
    linarith
  have hm : Admissible (∑ j, W j) b := by
    refine ⟨hb, ?_⟩
    have hn := (integral_congr_ae heq).trans mu
    rw [integral_add' ha.mass hb.mass, ma, combined_charges] at hn
    linarith
  have hv := molecule (fun i => (hZ i).le) Y
  have hw := molecule (fun j => (hW j).le) P
  have hh := energy_split hc hv hw ha hb hk
  rw [ea, energy_congr hl hu.toTrial heq, eu] at hh
  linarith only [hh, strict_cost hc hZ hW hd hm hs]

end
end DFT.Continuum.ThomasFermi
