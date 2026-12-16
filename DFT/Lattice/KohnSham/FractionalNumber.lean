/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.Duality

/-!
# Ensemble energy at fractional particle number

At fixed external potential, `E k` is the ground energy in sector `k`. For fixed sector
probabilities the energy is minimized by taking ground states within the occupied sectors.
The remaining minimization over the probabilities fixes their mean particle number.

## Main results

* `exists_two_sector_minimizer`: a mixture of at most two sector ground states is optimal.
* `numberEnsembleEnergy_lowerConvexEnvelope`: the minimum is the greatest convex minorant
  of the sector data on the feasible interval.
* `numberEnsembleEnergy_adjacent`: neighboring sectors interpolate when their chord supports
  all the data from below.
* `numberEnsembleEnergy_isLeast_sectorHamiltonians`: using the ground energies of symmetric
  sector Hamiltonians gives the minimum over arbitrary conditional density matrices.
-/

namespace DFT.Lattice.KohnSham

variable {M : ℕ}

/-- Energies achieved by mixing sector ground states at a prescribed mean particle number. -/
def sectorMixtureEnergies (E : Fin (M + 1) → ℝ) (ν : ℝ) : Set ℝ :=
  {e | ∃ p : Fin (M + 1) → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    ∑ k, p k * k.val = ν ∧ ∑ k, p k * E k = e}

/-- The minimum ensemble energy, used on the feasible interval `[0,M]`. -/
noncomputable def numberEnsembleEnergy (E : Fin (M + 1) → ℝ) (ν : ℝ) : ℝ :=
  sInf (sectorMixtureEnergies E ν)

private def Supports (E : Fin (M + 1) → ℝ) (i : Fin (M + 1)) (s : ℝ) : Prop :=
  ∀ k, E i + s * ((k.val : ℝ) - i.val) ≤ E k

private lemma sector_mem_interval (k : Fin (M + 1)) :
    (k.val : ℝ) ∈ Set.Icc (0 : ℝ) M :=
  ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

private lemma mixture_on_chord (E : Fin (M + 1) → ℝ) (i j : Fin (M + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (1 - θ) * E i + θ * E j ∈ sectorMixtureEnergies E ((1 - θ) * i.val + θ * j.val) := by
  let p (k : Fin (M + 1)) := (if i = k then 1 - θ else 0) + (if j = k then θ else 0)
  have avg (v : Fin (M + 1) → ℝ) : ∑ k, p k * v k = (1 - θ) * v i + θ * v j := by
    simp [p, add_mul, Finset.sum_add_distrib, ite_mul]
  refine ⟨p, fun k => add_nonneg (by split_ifs <;> linarith [hθ.2])
    (by split_ifs <;> linarith [hθ.1]), ?_, avg _, avg _⟩
  simpa using avg (fun _ => 1)

private lemma support_le_mixture {E : Fin (M + 1) → ℝ} {i : Fin (M + 1)} {s ν e : ℝ}
    (hs : Supports E i s) (he : e ∈ sectorMixtureEnergies E ν) :
    E i + s * (ν - i.val) ≤ e := by
  obtain ⟨p, hp, hsum, hnum, rfl⟩ := he
  calc
    _ = ∑ k, p k * (E i + s * ((k.val : ℝ) - i.val)) := by
      simp_rw [show ∀ k : Fin (M + 1), p k * (E i + s * ((k.val : ℝ) - i.val)) =
        p k * E i + s * (p k * k.val) - p k * (s * i.val) from fun k => by ring]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.sum_mul, hsum, hnum]
      ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hs k) (hp k)

private lemma support_at_zero (E : Fin (M + 1) → ℝ) : ∃ s, Supports E 0 s := by
  let slope (k : Fin (M + 1)) := (E k - E 0) / k.val
  obtain ⟨i, -, hmin⟩ := Finset.univ.exists_min_image slope Finset.univ_nonempty
  refine ⟨slope i, fun k => ?_⟩
  by_cases hk : k = 0
  · subst k
    simp
  · have hk' : (0 : ℝ) < k.val := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have h := (le_div_iff₀ hk').mp (hmin k (Finset.mem_univ _))
    simpa only [Fin.val_zero, Nat.cast_zero, sub_zero] using (show E 0 + slope i * k.val ≤ E k by
      linarith)

-- Take the rightmost supported sector below ν, then the least secant slope to its right.
private lemma exists_support_chord (E : Fin (M + 1) → ℝ) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) M) :
    ∃ (i j : Fin (M + 1)) (s : ℝ), (i.val : ℝ) ≤ ν ∧ ν ≤ j.val ∧
      Supports E i s ∧ E j = E i + s * ((j.val : ℝ) - i.val) := by
  classical
  let left := Finset.univ.filter fun i : Fin (M + 1) => (i.val : ℝ) ≤ ν ∧ ∃ s, Supports E i s
  have hzero : (0 : Fin (M + 1)) ∈ left := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hν.1, support_at_zero E⟩
  obtain ⟨i, hi, hmax⟩ := left.exists_max_image Fin.val ⟨0, hzero⟩
  obtain ⟨hiν, old, hold⟩ := (Finset.mem_filter.mp hi).2
  by_cases heq : ν = i.val
  · exact ⟨i, i, old, hiν, heq.le, hold, by ring⟩
  let right := Finset.univ.filter fun k : Fin (M + 1) => i < k
  have hilast : i < Fin.last M := by
    have h : (i.val : ℝ) < M := lt_of_lt_of_le (lt_of_le_of_ne hiν (Ne.symm heq)) hν.2
    exact_mod_cast h
  let slope (k : Fin (M + 1)) := (E k - E i) / ((k.val : ℝ) - i.val)
  obtain ⟨j, hj, hmin⟩ := right.exists_min_image slope
    ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilast⟩⟩
  have hpos {k : Fin (M + 1)} (hk : i < k) : 0 < (k.val : ℝ) - i.val :=
    sub_pos.mpr (by exact_mod_cast hk)
  have hij := hpos (Finset.mem_filter.mp hj).2
  have contact : E j = E i + slope j * ((j.val : ℝ) - i.val) := by
    dsimp [slope]
    field_simp [hij.ne']
    ring
  have hs : Supports E i (slope j) := by
    intro k
    by_cases hk : i < k
    · have h := (le_div_iff₀ (hpos hk)).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      linarith
    · have hslope : old ≤ slope j := (le_div_iff₀ hij).mpr (by linarith [hold j])
      have hki : (k.val : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt hk
      exact (add_le_add_right (mul_le_mul_of_nonpos_right hslope (sub_nonpos.mpr hki)) _).trans
        (hold k)
  have hsj : Supports E j (slope j) := by
    intro k
    rw [contact]
    linarith only [hs k]
  refine ⟨i, j, slope j, hiν, ?_, hs, contact⟩
  by_contra! h
  have hji := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le, slope j, hsj⟩)
  exact (not_lt_of_ge hji) (Finset.mem_filter.mp hj).2

private lemma chord_isLeast {E : Fin (M + 1) → ℝ} {i j : Fin (M + 1)} {s θ : ℝ}
    (hs : Supports E i s) (hj : E j = E i + s * ((j.val : ℝ) - i.val))
    (hθ : θ ∈ Set.Icc 0 1) : IsLeast
      (sectorMixtureEnergies E ((1 - θ) * i.val + θ * j.val)) ((1 - θ) * E i + θ * E j) := by
  refine ⟨mixture_on_chord E i j hθ, fun e he => ?_⟩
  calc
    _ = E i + s * (((1 - θ) * i.val + θ * j.val) - i.val) := by rw [hj]; ring
    _ ≤ _ := support_le_mixture hs he

private lemma exists_contact_mix (E : Fin (M + 1) → ℝ) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) M) :
    ∃ (i j : Fin (M + 1)) (s θ : ℝ), θ ∈ Set.Icc 0 1 ∧
      (1 - θ) * i.val + θ * j.val = ν ∧
      Supports E i s ∧ E j = E i + s * ((j.val : ℝ) - i.val) := by
  obtain ⟨i, j, s, hi, hj, hs, hc⟩ := exists_support_chord E hν
  by_cases h : (i.val : ℝ) = j.val
  · exact ⟨i, j, s, 0, by simp, by simp; linarith, hs, hc⟩
  have hd : 0 < (j.val : ℝ) - i.val := sub_pos.mpr (lt_of_le_of_ne (hi.trans hj) h)
  let θ := (ν - i.val) / ((j.val : ℝ) - i.val)
  refine ⟨i, j, s, θ, ⟨div_nonneg (sub_nonneg.mpr hi) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_, hs, hc⟩
  dsimp [θ]
  field_simp [hd.ne']
  ring

/-- At every feasible mean number, a mixture of two sectors (possibly the same sector) attains
the minimum. The energy is affine along the entire chord between these sectors. -/
theorem exists_two_sector_minimizer (E : Fin (M + 1) → ℝ) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) M) :
    ∃ (i j : Fin (M + 1)) (θ : ℝ), θ ∈ Set.Icc 0 1 ∧ (1 - θ) * i.val + θ * j.val = ν ∧
      IsLeast (sectorMixtureEnergies E ν) ((1 - θ) * E i + θ * E j) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, numberEnsembleEnergy E ((1 - t) * i.val + t * j.val) =
        (1 - t) * E i + t * E j := by
  obtain ⟨i, j, s, θ, hθ, rfl, hs, hj⟩ := exists_contact_mix E hν
  exact ⟨i, j, θ, hθ, rfl, chord_isLeast hs hj hθ, fun _ ht => (chord_isLeast hs hj ht).csInf_eq⟩

private lemma energy_mem (E : Fin (M + 1) → ℝ) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) M) :
    numberEnsembleEnergy E ν ∈ sectorMixtureEnergies E ν := by
  obtain ⟨i, j, θ, -, -, hmin, -⟩ := exists_two_sector_minimizer E hν
  rw [numberEnsembleEnergy, hmin.csInf_eq]
  exact hmin.1

/-- On the full number interval the ensemble energy is the greatest convex function below
the values at integer sectors. -/
theorem numberEnsembleEnergy_lowerConvexEnvelope (E : Fin (M + 1) → ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) M) (numberEnsembleEnergy E) ∧
    (∀ k : Fin (M + 1), numberEnsembleEnergy E k.val ≤ E k) ∧
    ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) M) f →
      (∀ k : Fin (M + 1), f k.val ≤ E k) →
      ∀ ν ∈ Set.Icc (0 : ℝ) M, f ν ≤ numberEnsembleEnergy E ν := by
  refine ⟨⟨convex_Icc _ _, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨i, j, s, θ, hθ, hm, hs, hj⟩ :=
      exists_contact_mix E (convex_Icc _ _ hx hy ha hb hab)
    have hval := (chord_isLeast hs hj hθ).csInf_eq
    change numberEnsembleEnergy E _ = _ at hval
    rw [hm] at hval
    rw [hval, hj]
    have hbound := add_le_add
      (mul_le_mul_of_nonneg_left (support_le_mixture hs (energy_mem E hx)) ha)
      (mul_le_mul_of_nonneg_left (support_le_mixture hs (energy_mem E hy)) hb)
    simp only [smul_eq_mul] at hm ⊢
    refine le_trans (le_of_eq ?_) hbound
    linear_combination s * hm - (E i - s * i.val) * hab
  · intro k
    obtain ⟨s, hs⟩ := support_at_zero E
    apply csInf_le (show BddBelow (sectorMixtureEnergies E k.val) from
      ⟨_, fun _ he => support_le_mixture hs he⟩)
    simpa using mixture_on_chord E k k (θ := 0) (by simp)
  · intro f hf hminor ν hν
    obtain ⟨i, j, θ, hθ, rfl, hmin, -⟩ := exists_two_sector_minimizer E hν
    have h := hf.2 (sector_mem_interval i) (sector_mem_interval j)
      (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    rw [numberEnsembleEnergy, hmin.csInf_eq]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hminor i) (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left (hminor j) hθ.1))

/-- If the neighboring-sector chord supports all sectors from below, it gives the energy at
every fractional filling between those neighbors. -/
theorem numberEnsembleEnergy_adjacent (E : Fin (M + 1) → ℝ) (N : Fin M)
    (hs : ∀ k : Fin (M + 1), E N.castSucc + (E N.succ - E N.castSucc) *
      ((k.val : ℝ) - N.val) ≤ E k) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    numberEnsembleEnergy E (N.val + θ) = (1 - θ) * E N.castSucc + θ * E N.succ := by
  have hj : E N.succ = E N.castSucc + (E N.succ - E N.castSucc) *
      ((N.succ.val : ℝ) - N.castSucc.val) := by simp
  have h := (chord_isLeast (i := N.castSucc) hs hj hθ).csInf_eq
  change numberEnsembleEnergy E _ = _ at h
  convert h using 2
  simp
  ring

/-- Ensemble energies when each sector of a number-conserving system carries its own
Hamiltonian and conditional density matrix. Sector dimensions may differ. -/
def sectorHamiltonianEnergies {C : Fin (M + 1) → Type*} [∀ k, Fintype (C k)]
    (H : (k : Fin (M + 1)) → Matrix (C k) (C k) ℝ) (ν : ℝ) : Set ℝ :=
  {e | ∃ (p : Fin (M + 1) → ℝ) (Γ : (k : Fin (M + 1)) → Matrix (C k) (C k) ℝ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ ∑ k, p k * k.val = ν ∧
    (∀ k, Γ k ∈ Scope.densMats) ∧ ∑ k, p k * Scope.trv (H k) (Γ k) = e}

/-- For finite symmetric sector Hamiltonians, allowing arbitrary mixed states in each sector
gives exactly the convex-envelope energy of their ground levels. -/
theorem numberEnsembleEnergy_isLeast_sectorHamiltonians {C : Fin (M + 1) → Type*}
    [∀ k, Fintype (C k)] [∀ k, Nonempty (C k)]
    (H : (k : Fin (M + 1)) → Matrix (C k) (C k) ℝ) (hH : ∀ k, (H k).IsSymm)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) M) :
    IsLeast (sectorHamiltonianEnergies H ν) (numberEnsembleEnergy (fun k => gsEnergy (H k)) ν) := by
  classical
  let E := fun k => gsEnergy (H k)
  obtain ⟨i, j, θ, -, -, hmin, -⟩ := exists_two_sector_minimizer E hν
  change IsLeast _ (sInf (sectorMixtureEnergies E ν))
  rw [hmin.csInf_eq]
  constructor
  · obtain ⟨p, hp, hsum, hnum, he⟩ := hmin.1
    choose ψ hψ hn using fun k => exists_groundState (hH k)
    refine ⟨p, fun k => Matrix.vecMulVec (ψ k) (star (ψ k)), hp, hsum, hnum,
      fun k => Scope.pure_mem_densMats (mem_unitVecs_iff.mpr (hn k)), ?_⟩
    simpa only [Scope.trv_pure, expv_eq_qf, fun k => qf_groundState_eq (hH k) (hψ k) (hn k)]
      using he
  · rintro e ⟨p, Γ, hp, hsum, hnum, hΓ, rfl⟩
    refine (hmin.2 ⟨p, hp, hsum, hnum, rfl⟩).trans (Finset.sum_le_sum fun k _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (hp k)
    obtain ⟨q, u, hq, hqsum, hu, -, htr⟩ := Scope.exists_decomp (hΓ k)
    rw [htr, ← one_mul (E k), ← hqsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hq l)
    rw [expv_eq_qf]
    exact gsEnergy_le (hH k) (mem_unitVecs_iff.mp (hu l))

/-- Supporting lines characterize optimal two-sector mixtures at any strict fraction. -/
theorem sectorChord_iff (E : Fin (M + 1) → ℝ) (i j : Fin (M + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    IsLeast (sectorMixtureEnergies E ((1 - θ) * i.val + θ * j.val))
      ((1 - θ) * E i + θ * E j) ↔
    ∃ c s : ℝ, (∀ k : Fin (M + 1), c + s * (k.val : ℝ) ≤ E k) ∧
      E i = c + s * i.val ∧ E j = c + s * j.val := by
  constructor
  · intro hm
    have hν := (convex_Icc (0 : ℝ) (M : ℝ)) (sector_mem_interval i)
      (sector_mem_interval j) (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    obtain ⟨l,r,s,w,hw,he,hs,hr⟩ := exists_contact_mix E hν
    have hh := chord_isLeast hs hr hw
    simp only [smul_eq_mul] at he
    rw [he] at hh
    have eq := hm.unique hh
    rw [hr] at eq
    have ha := hs i
    have hb := hs j
    have hθ0 := hθ.1
    have hw' : 0 < 1 - θ := sub_pos.mpr hθ.2
    have hi : E i = E l + s * ((i.val : ℝ) - l.val) := by
      apply le_antisymm _ ha
      apply le_of_mul_le_mul_left _ hw'
      linear_combination eq + s * he + θ * hb
    have hj : E j = E l + s * ((j.val : ℝ) - l.val) := by
      apply le_antisymm _ hb
      apply le_of_mul_le_mul_left _ hθ.1
      linear_combination eq + s * he + (1 - θ) * ha
    refine ⟨E l - s * l.val,s,fun k => ?_,by linarith,by linarith⟩
    linarith [hs k]
  rintro ⟨c,s,hs,hi,hj⟩
  apply chord_isLeast (s := s) _ _ ⟨hθ.1.le,hθ.2.le⟩
  · intro k
    linarith [hs k]
  linarith

/-- A supporting line gives the minimum even when the two sectors are nonadjacent. -/
theorem sectorChord (E : Fin (M + 1) → ℝ) (i j : Fin (M + 1)) (s : ℝ)
    (hs : ∀ k : Fin (M + 1), E i + s * ((k.val : ℝ) - i.val) ≤ E k)
    (hj : E j = E i + s * ((j.val : ℝ) - i.val))
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    IsLeast (sectorMixtureEnergies E ((1 - θ) * i.val + θ * j.val))
      ((1 - θ) * E i + θ * E j) :=
  chord_isLeast hs hj hθ

end DFT.Lattice.KohnSham
