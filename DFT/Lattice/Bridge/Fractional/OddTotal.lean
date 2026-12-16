/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Hull
import DFT.Lattice.KohnSham.Transfer.Sharp

/-!
# A sharp and a mean total of one on two attractive dimers

Every sharp one-electron configuration leaves one dimer empty.
A mean total of one allows an even-sector mixture of lower energy.

## Main results

* `sharp_split`, `mean_split` and `charge_reversal` compare unequal dimers at each split.
* `contrast` compares the two exact minima.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real KohnSham HubbardDimer

variable {t U θ ν : ℝ}

open KohnSham.Transfer

private lemma one_pair {i j : Sector 4} (hn : num i + num j = 1) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  unfold num at hn
  have hc : i.val + j.val = 1 := by exact_mod_cast hn
  have hh : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
  exact hh.imp (fun h => ⟨Fin.ext h.1,Fin.ext h.2⟩) (fun h => ⟨Fin.ext h.1,Fin.ext h.2⟩)

lemma exact_one (t U : ℝ) :
    IsLeast (exactTotal (table t U) (table t U) 1) (-t) := by
  constructor
  · have hh := pure (table t U) (table t U) 1 0
    exact ⟨num (M := 4) 1,num (M := 4) 0,by norm_num [num],by
      simpa only [show table t U 0 = 0 by rfl,show table t U 1 = -t by rfl,add_zero] using hh⟩
  rintro _ ⟨a,b,he,p,_,hs,_,_,hp,rfl⟩
  have hh (k : Sector 4 × Sector 4) :
      p k * sumE (table t U) (table t U) k = p k * (-t) := by
    by_cases hz : p k = 0
    · simp [hz]
    have hn := (hp k hz).trans he
    rcases k with ⟨i,j⟩
    rcases one_pair (i := i) (j := j) hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [sumE,table]
  simp_rw [hh,← Finset.sum_mul,hs,one_mul]
  exact le_rfl

lemma mean_one (ht : 0 < t) (hu : U < 0) :
    IsLeast (Costs count (sumE (table t U) (table t U)) 1) (E0 t U / 2) := by
  have ha := left_pair ht hu (show (1/4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
  norm_num at ha
  have he := equilibrium (table t U) (table t U)
    (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (4 : ℕ) by norm_num)
    (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (4 : ℕ) by norm_num)
  obtain ⟨s,hs⟩ := support (fragment (table t U)
    (show (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) (4 : ℕ) by norm_num))
  have hh := he.mpr ⟨s,hs,hs⟩
  rw [ha,show (1/2 : ℝ) + 1/2 = 1 by norm_num] at hh
  convert hh using 1
  ring

theorem contrast (ht : 0 < t) (hu : U < 0) :
    IsLeast (exactTotal (table t U) (table t U) 1) (-t) ∧
    IsLeast (Costs count (sumE (table t U) (table t U)) 1) (E0 t U / 2) ∧
    E0 t U / 2 < -t :=
  ⟨exact_one _ _,mean_one ht hu,sub_pos.mp (attraction ht hu).1⟩

/-- With one electron, the two fragment means fix the sector probabilities. -/
theorem sharp_split (t U s V : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (sharp (table t U) (table s V) θ (1-θ)) (θ*(-t) + (1-θ)*(-s)) := by
  constructor
  · have h := correlated (table t U) (table s V) 0 1 1 0 (by norm_num [num]) hθ
    simpa [num, table, add_comm] using h
  rintro _ ⟨p,_,_,ha,hb,hp,rfl⟩
  rw [← hb, ← ha, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k _
  by_cases hz : p k = 0
  · simp [hz]
  have hn := hp k hz
  rcases k with ⟨i,j⟩
  rw [show θ + (1-θ) = 1 by ring] at hn
  rcases one_pair (i := i) (j := j) hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [num,sumE,table]

/-- At fixed means the two vacuum-pair chords can be used independently. -/
theorem mean_split {s V : ℝ} (ht : 0 < t) (hu : U < 0) (hs : 0 < s) (hv : V < 0)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (separate (table t U) (table s V) θ (1-θ))
      ((θ*E0 t U + (1-θ)*E0 s V)/2) := by
  obtain ⟨h0,h1⟩ := hθ
  have h := fixed (table t U) (table s V) (a := θ) (b := 1-θ)
    (by norm_num; constructor <;> linarith) (by norm_num; constructor <;> linarith)
  have ha := left_pair ht hu (show θ/2 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hb := left_pair hs hv (show (1-θ)/2 ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  rw [show 2*(θ/2) = θ by ring] at ha
  rw [show 2*((1-θ)/2) = 1-θ by ring] at hb
  rw [ha,hb] at h
  convert h using 1
  ring

/-- At these hoppings and attractions the slopes have opposite signs. -/
theorem charge_reversal {a b : ℝ} (hab : a < b) :
    b*(-2) + (1-b)*(-1) < a*(-2) + (1-a)*(-1) ∧
    (a*E0 2 (-6) + (1-a)*E0 1 (-8))/2 < (b*E0 2 (-6) + (1-b)*E0 1 (-8))/2 := by
  have hA : cH 2 (-6) = 10 := by norm_num [cH]
  have hB : 8 < cH 1 (-8) := by
    nlinarith [cH_sq (t := 1) (U := -8), cH_nonneg (t := 1) (U := -8)]
  unfold E0
  rw [hA]
  constructor
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hB)]

end

end DFT.Lattice.Bridge.Fractional
