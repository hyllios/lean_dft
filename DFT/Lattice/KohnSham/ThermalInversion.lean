/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Hypersimplex
import QM.Finite.GibbsVariational

/-!
# Canonical density–potential correspondence on a finite lattice

The full N-particle configuration space makes constants the only invisible
fields. A positive temperature makes every configuration weight positive.

## Main results

* `density_interior` gives the strict site bounds and particle number.
* `existsUnique_potential` realizes every interior density in the mean-zero gauge.
-/

namespace DFT.Lattice.KohnSham.Thermal

open QM.Finite QM.ManyBody DFT.Lattice.GenericHK Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {M N : ℕ}

private abbrev Sites (m : ℕ) := Fin m → ℝ
private abbrev Mat (m n : ℕ) := Matrix (Conf m n) (Conf m n) ℂ

/-- Add a real site potential to the internal Hamiltonian. -/
def canonicalHam (H : Mat M N) (v : Sites M) : Mat M N :=
  H + diagonal fun s => ((∑ i, v i * occF i s : ℝ) : ℂ)

/-- Canonical site occupations, evaluated in the configuration basis. -/
def density (H : Mat M N) (β : ℝ) (v : Sites M) : Sites M :=
  fun i => ∑ s, (gibbs (canonicalHam H v) β s s).re * occF i s

variable {H : Mat M N} {β : ℝ} {ρ : Sites M}

private lemma herm (hH : H.IsHermitian) (v : Sites M) : (canonicalHam H v).IsHermitian := by
  apply hH.add
  ext s t
  by_cases h : s = t
  · subst t; simp
  · simp [h, Ne.symm h]

private lemma mass [Nonempty (Conf M N)] (hH : H.IsHermitian) (β : ℝ) (v : Sites M) :
    ∑ i, density H β v i = N := by
  have ht := congrArg Complex.re (trace_gibbs (herm hH v) β)
  simp only [trace, diag_apply, Complex.re_sum, Complex.one_re] at ht
  unfold density
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_occF, ← Finset.sum_mul, ht, one_mul]

/-- The configuration formula agrees with the Gibbs expectation of the occupation. -/
theorem expect_occupation [Nonempty (Conf M N)] (hH : H.IsHermitian) (β : ℝ)
    (v : Sites M) (i : Fin M) :
    expect (gibbs (canonicalHam H v) β) (diagonal fun s => (occF i s : ℂ)) =
      (density H β v i : ℂ) := by
  simp only [expect, trace, diag_apply, mul_diagonal, density, Complex.ofReal_sum,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := (gibbs_posDef (herm hH v) β).diag_pos (i := s)
  congr 1
  exact Complex.ext rfl (Complex.pos_iff.mp h).2.symm

/-- The diagonal of the canonical state is a strictly positive mixture. -/
theorem density_interior (hH : H.IsHermitian) (hN : 0 < N) (hM : N < M)
    (β : ℝ) (v : Sites M) :
    (∀ i, 0 < density H β v i ∧ density H β v i < 1) ∧ ∑ i, density H β v i = N := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin M))) (n := N) (by simp; omega)
  let : Nonempty (Conf M N) := ⟨⟨s, hs⟩⟩
  refine ⟨fun i => ?_, mass hH β v⟩
  obtain ⟨t, hit, _, ht⟩ := Finset.exists_subsuperset_card_eq
    (s := {i}) (t := Finset.univ) (n := N) (Finset.subset_univ _) (by simp; omega)
    (by simp; omega)
  obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ.erase i)) (n := N) (by simp; omega)
  have htu : i ∈ t := hit (Finset.mem_singleton_self i)
  have hiu : i ∉ u := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
  have hp (s : Conf M N) : 0 < (gibbs (canonicalHam H v) β s s).re :=
    (Complex.pos_iff.mp ((gibbs_posDef (herm hH v) β).diag_pos (i := s))).1
  constructor
  · refine Finset.sum_pos' (fun c _ => mul_nonneg (hp c).le ?_)
      ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩
    · unfold occF; split <;> norm_num
    · simpa [occF, htu] using hp ⟨t, ht⟩
  · have ht' := congrArg Complex.re (trace_gibbs (herm hH v) β)
    simp only [trace, diag_apply, Complex.re_sum, Complex.one_re] at ht'
    refine lt_of_lt_of_eq (Finset.sum_lt_sum (fun c _ => mul_le_of_le_one_right (hp c).le ?_)
      ⟨⟨u, hcard⟩, Finset.mem_univ _, ?_⟩) ht'
    · unfold occF; split <;> norm_num
    · simpa [occF, hiu] using hp ⟨u, hcard⟩

private lemma diag_bound {d : Type} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}
    (hK : K.IsHermitian) (hb : 0 < β) (s : d) : freeEnergy K β ≤ (K s s).re := by
  have one (j : d) : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  have h (j : d) : Real.exp (-β * (K j j).re) ≤ (boltzmann K β j j).re := by
    have hc := hK.convexOn_le_dotProduct_cfc
      (strictConvexOn_exp_neg_mul hb.ne').convexOn (one j)
    simpa [boltzmann, dotProduct, mulVec, Pi.single_apply] using hc
  have hu : Real.exp (-β * (K s s).re) ≤ partitionFn K β := by
    rw [partitionFn, trace, Complex.re_sum]
    exact (h s).trans (Finset.single_le_sum (f := fun j => (boltzmann K β j j).re)
      (fun j _ => (Real.exp_pos _).le.trans (h j)) (Finset.mem_univ s))
  have hl := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp] at hl
  apply le_of_mul_le_mul_left _ hb
  rw [freeEnergy]
  field_simp
  linarith

private lemma trial (hH : H.IsHermitian) (hb : 0 < β) {B : ℝ}
    (hB : ∀ s, (H s s).re ≤ B) (v q : Sites M) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hs : ∑ i, q i = N) :
    freeEnergy (canonicalHam H v) β ≤ B + ∑ i, v i * q i := by
  obtain ⟨p, hp, hp1, rfl⟩ := hypersimplex_mixture _ q rfl hq hs
  have h (s : Conf M N) :
      freeEnergy (canonicalHam H v) β ≤ B + ∑ i, v i * occF i s := by
    have hd := diag_bound (herm hH v) hb s
    simp only [canonicalHam, Matrix.add_apply, diagonal_apply_eq, Complex.add_re, Complex.ofReal_re] at hd
    exact hd.trans (by gcongr; exact hB s)
  have hm := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (h s) (hp s)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at hm
  simp only [Finset.mul_sum] at hm ⊢
  rw [Finset.sum_comm] at hm
  convert hm using 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  ring

private lemma continuous_boltzmann (hH : H.IsHermitian) (β : ℝ) :
    Continuous (fun v => boltzmann (canonicalHam H v) β) := by
  have hh : Continuous (canonicalHam H) := by
    apply continuous_matrix
    intro i j
    simp only [canonicalHam, Matrix.add_apply, diagonal_apply]
    split <;> fun_prop
  simp_rw [boltzmann_eq_exp (herm hH _)]
  have hexp : Continuous (NormedSpace.exp : Mat M N → Mat M N) :=
    continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  exact hexp.comp (show Continuous (fun v => ((-β : ℝ) : ℂ) • canonicalHam H v) by fun_prop)

private lemma continuous_Z (hH : H.IsHermitian) (β : ℝ) :
    Continuous (fun v => partitionFn (canonicalHam H v) β) := by
  have hc := continuous_boltzmann hH β
  unfold partitionFn
  fun_prop

variable [Nonempty (Conf M N)]

private lemma continuous_density (hH : H.IsHermitian) (β : ℝ) (i : Fin M) :
    Continuous fun v => density H β v i := by
  have hc := continuous_boltzmann hH β
  have hp := continuous_Z hH β
  have hz (v : Sites M) : (partitionFn (canonicalHam H v) β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (partitionFn_pos (herm hH v) β).ne'
  simp only [density, gibbs]
  fun_prop (disch := exact hz _)

private def dual (H : Mat M N) (β : ℝ) (ρ v : Sites M) :=
  freeEnergy (canonicalHam H v) β - ∑ i, v i * ρ i

-- Moving a small amount of density between any two sites controls all field differences.
private lemma bounded (hH : H.IsHermitian) (hb : 0 < β) (hM : 0 < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    ∃ C : ℝ, ∀ v, (∑ i, v i) = 0 → dual H β ρ 0 ≤ dual H β ρ v →
      ∀ i, -C ≤ v i ∧ v i ≤ C := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let ε := Finset.univ.inf' Finset.univ_nonempty fun i => min (ρ i) (1 - ρ i)
  have he : 0 < ε := by
    unfold ε
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min (hr i).1 (sub_pos.mpr (hr i).2)
  have hi (i) : ε ≤ min (ρ i) (1 - ρ i) := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨s, _, hB⟩ := Finset.exists_max_image Finset.univ
    (fun s => (H s s).re) Finset.univ_nonempty
  let C := ((H s s).re - dual H β ρ 0) / ε
  refine ⟨C, fun v hv hmax => ?_⟩
  have diff (i j : Fin M) : v i - v j ≤ C := by
    let q := fun k => ρ k - (if k = i then ε else 0) + (if k = j then ε else 0)
    have hq (k) : 0 ≤ q k ∧ q k ≤ 1 := by
      have hk := le_min_iff.mp (hi k)
      unfold q
      split_ifs <;> constructor <;> linarith [(hr k).1, (hr k).2]
    have hsum : ∑ k, q k = N := by
      simp [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
    have ht := trial hH hb (fun c => hB c (Finset.mem_univ _)) v q hq hsum
    simp only [q, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ht
    change v i - v j ≤ _ / ε
    rw [le_div_iff₀ he]
    unfold dual at *
    linarith
  intro i
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => diff i j
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun j _ => diff j i
  simp only [Finset.sum_sub_distrib, hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1 h2
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith

private lemma maximize (hH : H.IsHermitian) (hb : 0 < β) (hM : 0 < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    ∃ v, (∑ i, v i) = 0 ∧ ∀ w, (∑ i, w i) = 0 → dual H β ρ w ≤ dual H β ρ v := by
  obtain ⟨C, hC⟩ := bounded hH hb hM hr hs
  have hc : Continuous (dual H β ρ) := by
    have hz := (continuous_Z hH β).log fun v => (partitionFn_pos (herm hH v) β).ne'
    unfold dual freeEnergy
    fun_prop
  let K := {v : Sites M | (∑ i, v i) = 0 ∧ dual H β ρ 0 ≤ dual H β ρ v}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi (fun _ : Fin M => isCompact_Icc (a := -C) (b := C))).of_isClosed_subset
      ?_ (fun v hv i _ => hC v hv.1 hv.2 i)
    exact (isClosed_eq (by fun_prop : Continuous (fun v : Sites M => ∑ i, v i))
      continuous_const).inter (isClosed_le continuous_const hc)
  have hz : (0 : Sites M) ∈ K := ⟨by simp, le_rfl⟩
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn ⟨0, hz⟩ hc.continuousOn
  refine ⟨v, hv.1, fun w hw => ?_⟩
  rcases le_total (dual H β ρ 0) (dual H β ρ w) with h | h
  · exact hmax ⟨hw, h⟩
  · exact h.trans hv.2

omit [Nonempty (Conf M N)] in
private lemma work (G : Mat M N) (v w : Sites M) :
    (trace (G * (canonicalHam H v - canonicalHam H w))).re =
      ∑ i, (v i - w i) * (∑ s, (G s s).re * occF i s) := by
  simp only [canonicalHam, add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.trace_sub]
  simp only [trace, diag_apply, mul_diagonal, Complex.sub_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm (f := fun i s =>
    (v i - w i) * ((G s s).re * occF i s))]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- At a maximum, the one-sided Gibbs inequality along the density mismatch
-- forces the sum of its squared components to vanish.
private lemma realizes (hH : H.IsHermitian) (hb : 0 < β) (hs : ∑ i, ρ i = N)
    (v : Sites M) (hv : ∑ i, v i = 0)
    (hmax : ∀ w, (∑ i, w i) = 0 → dual H β ρ w ≤ dual H β ρ v) :
    density H β v = ρ := by
  let d := density H β v - ρ
  let w (t : ℝ) := fun i => v i + t * d i
  have hd : ∑ i, d i = 0 := by
    simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, mass hH, hs, sub_self]
  have hw (t : ℝ) : ∑ i, w t i = 0 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hd, mul_zero, add_zero]
  let S (t : ℝ) := ∑ i, d i * (density H β (w t) i - ρ i)
  have hc : Continuous S := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (((continuous_density hH β i).comp
      (by unfold w; fun_prop : Continuous w)).sub continuous_const)
  have hn : S 0 ≤ 0 := by
    apply le_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hu := peierls_bogoliubov (herm hH v) (herm hH (w t)) hb
    rw [work] at hu
    have hm := hmax (w t) (hw t)
    have hle : (∑ i, (w t i - v i) * (density H β (w t) i - ρ i)) ≤ 0 := by
      unfold dual at hm
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, density] at hu ⊢
      linarith
    simp only [w, add_sub_cancel_left, mul_assoc, ← Finset.mul_sum] at hle
    exact nonpos_of_mul_nonpos_right hle ht
  have h0 : w 0 = v := by ext; simp [w]
  have hsq : ∑ i, (d i) ^ 2 ≤ 0 := by
    simpa only [S, h0, d, Pi.sub_apply, sq] using hn
  funext i
  have hi := (Finset.single_le_sum (f := fun j => (d j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hsq
  exact sub_eq_zero.mp (show d i = 0 by nlinarith)

private lemma same_state (hH : H.IsHermitian) (hb : 0 < β) {v w : Sites M}
    (hd : density H β v = density H β w) :
    gibbs (canonicalHam H v) β = gibbs (canonicalHam H w) β := by
  have bound (x y : Sites M) :
      freeEnergy (canonicalHam H x) β ≤ freeEnergy (canonicalHam H y) β +
        ∑ i, (x i - y i) * density H β y i := by
    have h := peierls_bogoliubov (herm hH x) (herm hH y) hb
    rw [work] at h
    exact h
  have h₁ := bound v w
  have h₂ := bound w v
  rw [hd] at h₂
  have hw := work (H := H) (gibbs (canonicalHam H v) β) w v
  change _ = ∑ i, (w i - v i) * density H β v i at hw
  rw [hd, Matrix.mul_sub, trace_sub, Complex.sub_re] at hw
  simp only [sub_mul, Finset.sum_sub_distrib] at hw h₁ h₂
  have hs : gibbsState (herm hH v) β = gibbsState (herm hH w) β := by
    apply (freeEnergy_eq_iff (herm hH w) hb _).mp
    have he := freeEnergy_gibbsState (herm hH v) hb
    rw [gibbsState_mat] at he ⊢
    linarith
  exact congrArg (fun G => G.M.mat) hs

-- The matrix logarithm recovers H(v) up to a scalar. Rigidity then recovers v.
private lemma unique (hH : H.IsHermitian) (hb : 0 < β) (hN : 0 < N) (hM : N < M)
    {v w : Sites M} (hv : ∑ i, v i = 0) (hw : ∑ i, w i = 0)
    (hd : density H β v = density H β w) : v = w := by
  have he := congrArg (cfc Real.log) (same_state hH hb hd)
  rw [cfc_log_gibbs (herm hH v), cfc_log_gibbs (herm hH w)] at he
  let Z (x : Sites M) := Real.log (partitionFn (canonicalHam H x) β)
  have hcfg (s : Conf M N) : ∑ i, (v - w) i * occF i s = (Z w - Z v) / β := by
    have e := congrArg (fun A : Mat M N => (A s s).re) he
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at e
    unfold Z
    simp only [canonicalHam, Matrix.add_apply, diagonal_apply_eq, Complex.add_re,
      Complex.ofReal_re] at e ⊢
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [eq_div_iff hb.ne']
    linarith
  obtain ⟨k, hk⟩ := rigid_occF hN hM _ _ hcfg
  have hsum : ∑ i, (v - w) i = 0 := by simp [Finset.sum_sub_distrib, hv, hw]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hk0 := (mul_eq_zero.mp hsum).resolve_left hm
  exact sub_eq_zero.mp (funext fun i => (hk i).trans hk0)

omit [Nonempty (Conf M N)] in
/-- Each interior density of mass N determines exactly one mean-zero site potential. -/
theorem existsUnique_potential (hH : H.IsHermitian) (hb : 0 < β) (hN : 0 < N) (hM : N < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    ∃! v : Sites M, (∑ i, v i) = 0 ∧ density H β v = ρ := by
  obtain ⟨s, _, hcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin M))) (n := N) (by simp; omega)
  let : Nonempty (Conf M N) := ⟨⟨s, hcard⟩⟩
  obtain ⟨v, hv, hmax⟩ := maximize hH hb (by omega) hr hs
  have hd := realizes hH hb hs v hv hmax
  exact ⟨v, ⟨hv, hd⟩, fun w hw => unique hH hb hN hM hw.1 hv (hw.2.trans hd.symm)⟩

end
end DFT.Lattice.KohnSham.Thermal
