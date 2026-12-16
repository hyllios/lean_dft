/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Electron–photon dimer in the oscillator number basis

The two electronic amplitudes belong to the form domain of the oscillator
number operator. Units set the oscillator frequency to one and subtract its
zero-point constant. The displacement is measured in units of a + a†.

## Main results

* `groundEnergy_densitySearch` gives the pure constrained search in two densities.
* `cutoff_groundEnergy` proves monotone ground-energy convergence with the cutoff.
-/

noncomputable section

namespace DFT.Scope.PhotonDimer

open Filter Finset
open scoped Topology InnerProductSpace

/-- Single-site photon amplitudes in the number basis. -/
abbrev Photon := lp (fun _ : ℕ => ℂ) 2

/-- Graph of the annihilation operator. Both sequences are square summable. -/
structure Orbital where
  amp : Photon
  lower : Photon
  lower_apply : ∀ n : ℕ, lower n = Real.sqrt (n + 1) • amp (n + 1)

/-- The two sites carry one electronic excitation between them. -/
abbrev State := Orbital × Orbital

private def proj (N : ℕ) (u : Photon) : Photon := ∑ n ∈ range N, lp.single 2 n (u n)

private lemma proj_apply (N n : ℕ) (u : Photon) :
    proj N u n = if n < N then u n else 0 := by
  induction N with
  | zero => simp [proj]
  | succ N ih =>
    rw [proj, sum_range_succ]
    change proj N u n + (lp.single 2 N (u N) : Photon) n = _
    rw [ih]
    by_cases h : n = N
    · subst n; simp
    · simp [lp.single_apply, h, show (n < N + 1) ↔ n < N by omega]

private lemma proj_tendsto (u : Photon) : Tendsto (fun N => proj N u) atTop (𝓝 u) :=
  (lp.hasSum_single (by norm_num) u).tendsto_sum_nat

/-- Keep photon levels zero through K. The lowered vector ends one level earlier. -/
def Orbital.cut (u : Orbital) (K : ℕ) : Orbital where
  amp := proj (K + 1) u.amp
  lower := proj K u.lower
  lower_apply n := by
    simp only [proj_apply, Nat.add_lt_add_iff_right, u.lower_apply]
    split <;> simp_all

/-- Exact error in the graph norm. The second projection ends at K because
annihilation shifts the oscillator index down by one. -/
theorem Orbital.cut_error (u : Orbital) (K : ℕ) :
    ‖u.amp - (u.cut K).amp‖ ^ 2 + ‖u.lower - (u.cut K).lower‖ ^ 2 =
      (‖u.amp‖ ^ 2 - ∑ n ∈ range (K + 1), ‖u.amp n‖ ^ 2) +
      (‖u.lower‖ ^ 2 - ∑ n ∈ range K, ‖u.lower n‖ ^ 2) := by
  have tail (w : Photon) (N : ℕ) :
      ‖w - proj N w‖ ^ 2 = ‖w‖ ^ 2 - ∑ n ∈ range N, ‖w n‖ ^ 2 := by
    simpa [proj] using lp.norm_compl_sum_single (p := 2) (by norm_num) w (range N)
  exact congrArg₂ (· + ·) (tail _ _) (tail _ _)

def cut (s : State) (K : ℕ) : State := (s.1.cut K, s.2.cut K)

/-- Squared norm, allowing unnormalized Rayleigh trial vectors. -/
def mass (s : State) := ‖s.1.amp‖ ^ 2 + ‖s.2.amp‖ ^ 2

def imbalance (s : State) := ‖s.1.amp‖ ^ 2 - ‖s.2.amp‖ ^ 2

def displacement (s : State) := 2 * (⟪s.1.lower, s.1.amp⟫_ℝ + ⟪s.2.lower, s.2.amp⟫_ℝ)

/-- Internal quadratic form, including the dipole self-energy at every cutoff. -/
def internal (t g : ℝ) (s : State) :=
  -2 * t * ⟪s.1.amp, s.2.amp⟫_ℝ +
    ‖s.1.lower + g • s.1.amp‖ ^ 2 + ‖s.2.lower + (-g) • s.2.amp‖ ^ 2

def energy (t g v j : ℝ) (s : State) :=
  internal t g s + v * imbalance s + j * displacement s

def rayleigh (t g v j : ℝ) (s : State) := energy t g v j s / mass s

lemma shift_sq (u w : Photon) (c : ℝ) :
    ‖u + c • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * c * ⟪u, w⟫_ℝ + c ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private def floorEnergy (t g v j : ℝ) :=
  -|t| - |v| - (|g| + |j|) ^ 2

private lemma lower_bound (t g v j : ℝ) (s : State) (hm : 0 < mass s) :
    floorEnergy t g v j ≤ rayleigh t g v j s := by
  have hop := abs_real_inner_le_norm s.1.amp s.2.amp
  have hab : |2 * ⟪s.1.amp, s.2.amp⟫_ℝ| ≤ mass s := by
    rw [abs_mul]; norm_num; unfold mass
    nlinarith [sq_nonneg (‖s.1.amp‖ - ‖s.2.amp‖)]
  have hh := le_abs_self (t * (2 * ⟪s.1.amp, s.2.amp⟫_ℝ))
  rw [abs_mul] at hh
  have hhop := mul_le_mul_of_nonneg_left hab (abs_nonneg t)
  have hl := sq_nonneg ‖s.1.lower + (g + j) • s.1.amp‖
  have hr := sq_nonneg ‖s.2.lower + (-g + j) • s.2.amp‖
  rw [shift_sq] at hl hr
  have hc (z : ℝ) (hz : |z| = |g|) : (z + j)^2 ≤ (|g| + |j|)^2 := by
    rw [sq_le_sq, abs_of_nonneg (add_nonneg (abs_nonneg g) (abs_nonneg j))]
    simpa [hz] using abs_add_le z j
  have A := mul_le_mul_of_nonneg_right (hc g rfl) (sq_nonneg ‖s.1.amp‖)
  have B := mul_le_mul_of_nonneg_right (hc (-g) (abs_neg g)) (sq_nonneg ‖s.2.amp‖)
  have C := mul_le_mul_of_nonneg_right (neg_abs_le v) (sq_nonneg ‖s.1.amp‖)
  have D := mul_le_mul_of_nonneg_right (le_abs_self v) (sq_nonneg ‖s.2.amp‖)
  apply (le_div_iff₀ hm).2
  unfold energy internal displacement imbalance floorEnergy mass at *
  rw [shift_sq, shift_sq]
  nlinarith only [hl, hr, hh, hhop, A, B, C, D,
    mul_nonneg (sq_nonneg g) (sq_nonneg ‖s.1.amp‖),
    mul_nonneg (sq_nonneg g) (sq_nonneg ‖s.2.amp‖)]

private lemma amp_limit (u : Orbital) :
    Tendsto (fun K => (u.cut K).amp) atTop (𝓝 u.amp) :=
  (proj_tendsto u.amp).comp (tendsto_add_atTop_nat 1)

private lemma lower_limit (u : Orbital) :
    Tendsto (fun K => (u.cut K).lower) atTop (𝓝 u.lower) := proj_tendsto _

private lemma mass_limit (s : State) :
    Tendsto (fun K => mass (cut s K)) atTop (𝓝 (mass s)) :=
  ((amp_limit s.1).norm.pow 2).add ((amp_limit s.2).norm.pow 2)

/-- Photon truncation converges in both graph coordinates, hence also in the energy form. -/
theorem rayleigh_cut_tendsto (t g v j : ℝ) (s : State) (hm : 0 < mass s) :
    Tendsto (fun K => rayleigh t g v j (cut s K)) atTop (𝓝 (rayleigh t g v j s)) := by
  apply Tendsto.div _ (mass_limit s) hm.ne'
  have a := amp_limit s.1
  have b := amp_limit s.2
  have c := lower_limit s.1
  have d := lower_limit s.2
  unfold energy internal displacement imbalance cut
  dsimp only [Prod.fst, Prod.snd]
  exact (((((a.inner b).const_mul _).add ((c.add (a.const_smul g)).norm.pow 2)).add
    ((d.add (b.const_smul (-g))).norm.pow 2)).add
    (((a.norm.pow 2).sub (b.norm.pow 2)).const_mul v)).add
    ((((c.inner a).add (d.inner b)).const_mul 2).const_mul j)

/-- States with at most K photons. -/
def Supported (K : ℕ) (s : State) :=
  ∀ n, K < n → s.1.amp n = 0 ∧ s.2.amp n = 0

private lemma cut_supported (K : ℕ) (s : State) : Supported K (cut s K) := by
  intro n hn
  simp [cut, Orbital.cut, proj_apply, show ¬ n < K + 1 by omega]

private def vacuum : Orbital where
  amp := lp.single 2 0 1
  lower := 0
  lower_apply n := by simp [lp.single_apply]

private lemma vacuum_pos : 0 < mass (vacuum, vacuum) := by
  simp [mass, vacuum, lp.norm_single]

private lemma vacuum_supported (K : ℕ) : Supported K (vacuum, vacuum) := by
  intro n hn
  have : n ≠ 0 := by omega
  simp [vacuum, lp.single_apply, this]

private def values (t g v j : ℝ) (P : State → Prop) : Set ℝ :=
  {e | ∃ s, 0 < mass s ∧ P s ∧ e = rayleigh t g v j s}

private lemma bounded (t g v j : ℝ) (P : State → Prop) : BddBelow (values t g v j P) := by
  refine ⟨floorEnergy t g v j, ?_⟩
  rintro _ ⟨s, hm, _, rfl⟩
  exact lower_bound _ _ _ _ _ hm

def groundEnergy (t g v j : ℝ) := sInf (values t g v j (fun _ => True))

def cutoffEnergy (t g v j : ℝ) (K : ℕ) := sInf (values t g v j (Supported K))

private lemma nonempty_values (t g v j : ℝ) {P : State → Prop} (hp : P (vacuum, vacuum)) :
    (values t g v j P).Nonempty := ⟨_, _, vacuum_pos, hp, rfl⟩

lemma groundEnergy_le (t g v j : ℝ) {s : State} (h : 0 < mass s) :
    groundEnergy t g v j ≤ rayleigh t g v j s :=
  csInf_le (bounded ..) ⟨s,h,trivial,rfl⟩

lemma le_groundEnergy {t g v j b : ℝ}
    (h : ∀ s : State, 0 < mass s → b ≤ rayleigh t g v j s) :
    b ≤ groundEnergy t g v j := by
  apply le_csInf (nonempty_values _ _ _ _ (by trivial))
  rintro _ ⟨s,hm,_,rfl⟩
  exact h s hm

/-- The nested photon Ritz energies decrease to the unrestricted form infimum. -/
theorem cutoff_groundEnergy (t g v j : ℝ) :
    Antitone (cutoffEnergy t g v j) ∧
      Tendsto (cutoffEnergy t g v j) atTop (𝓝 (groundEnergy t g v j)) := by
  have mono : Antitone (cutoffEnergy t g v j) := by
    intro k l h
    apply csInf_le_csInf (bounded ..) (nonempty_values _ _ _ _ (vacuum_supported k))
    rintro e ⟨s, hm, hs, rfl⟩
    exact ⟨s, hm, fun n hn => hs n (h.trans_lt hn), rfl⟩
  have lb (K : ℕ) : groundEnergy t g v j ≤ cutoffEnergy t g v j K := by
    apply csInf_le_csInf (bounded ..) (nonempty_values _ _ _ _ (vacuum_supported K))
    rintro e ⟨s, hm, _, rfl⟩
    exact ⟨s, hm, trivial, rfl⟩
  have hb : BddBelow (Set.range (cutoffEnergy t g v j)) := ⟨_, Set.forall_mem_range.mpr lb⟩
  refine ⟨mono, ?_⟩
  convert tendsto_atTop_ciInf mono hb using 2
  apply le_antisymm (le_ciInf lb)
  apply le_csInf (nonempty_values _ _ _ _ (P := fun _ => True) trivial)
  rintro e ⟨s, hm, _, rfl⟩
  apply ge_of_tendsto (rayleigh_cut_tendsto t g v j s hm)
  filter_upwards [(mass_limit s).eventually (lt_mem_nhds hm)] with K hK
  exact (ciInf_le hb K).trans (csInf_le (bounded ..) ⟨cut s K, hK, cut_supported K s, rfl⟩)

/-- Normalized imbalance and displacement. -/
def densities (s : State) := (imbalance s / mass s, displacement s / mass s)

/-- Density pairs represented by nonzero vectors in the specified trial space. -/
def Representable (P : State → Prop) (p : ℝ × ℝ) :=
  ∃ s, 0 < mass s ∧ P s ∧ densities s = p

/-- Internal pure-state functional on the fiber of the two densities. -/
def functional (t g : ℝ) (P : State → Prop) (p : ℝ × ℝ) :=
  sInf (values t g 0 0 (fun s => P s ∧ densities s = p))

lemma affine (t g v j : ℝ) (s : State) :
    rayleigh t g v j s = rayleigh t g 0 0 s + v * (densities s).1 + j * (densities s).2 := by
  simp [rayleigh, energy, densities, div_eq_mul_inv]
  ring

private lemma densitySearch (t g v j : ℝ) (P : State → Prop) (hp : P (vacuum, vacuum)) :
    sInf (values t g v j P) =
      ⨅ p : {p // Representable P p}, functional t g P p + v * p.val.1 + j * p.val.2 := by
  have low (p : {p // Representable P p}) :
      sInf (values t g v j P) ≤ functional t g P p + v * p.val.1 + j * p.val.2 := by
    obtain ⟨s, hm, hP, hs⟩ := p.property
    suffices sInf (values t g v j P) - v * p.val.1 - j * p.val.2 ≤ functional t g P p by linarith
    unfold functional
    apply le_csInf (s := values t g 0 0 (fun u => P u ∧ densities u = p)) ⟨_, s, hm, ⟨hP, hs⟩, rfl⟩
    rintro e ⟨u, hu, ⟨huP, he⟩, rfl⟩
    have h : sInf (values t g v j P) ≤ rayleigh t g v j u :=
      csInf_le (bounded ..) ⟨u, hu, huP, rfl⟩
    rw [affine, he] at h
    linarith
  let : Nonempty {p // Representable P p} := ⟨⟨_, _, vacuum_pos, hp, rfl⟩⟩
  refine le_antisymm (le_ciInf low) ?_
  apply le_csInf (nonempty_values _ _ _ _ hp)
  rintro e ⟨s, hm, hs, rfl⟩
  let p : {p // Representable P p} := ⟨densities s, s, hm, hs, rfl⟩
  have h := ciInf_le ⟨_, Set.forall_mem_range.mpr low⟩ p
  have hf : functional t g P (densities s) ≤ rayleigh t g 0 0 s :=
    csInf_le (bounded ..) ⟨s, hm, ⟨hs, rfl⟩, rfl⟩
  apply h.trans
  rw [affine]
  change functional t g P (densities s) + _ + _ ≤ _
  linarith

/-- Pure density variational principle on the full number form domain. -/
theorem groundEnergy_densitySearch (t g v j : ℝ) :
    groundEnergy t g v j = ⨅ p : {p // Representable (fun _ => True) p},
      functional t g (fun _ => True) p + v * p.val.1 + j * p.val.2 :=
  densitySearch _ _ _ _ _ trivial

/-- At each cutoff both densities and the internal search use that same trial space. -/
theorem cutoff_densitySearch (t g v j : ℝ) (K : ℕ) :
    cutoffEnergy t g v j K = ⨅ p : {p // Representable (Supported K) p},
      functional t g (Supported K) p + v * p.val.1 + j * p.val.2 :=
  densitySearch _ _ _ _ _ (vacuum_supported K)

end DFT.Scope.PhotonDimer
