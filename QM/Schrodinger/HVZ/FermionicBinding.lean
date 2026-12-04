/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicThreshold
import QM.Schrodinger.HVZ.FermionicPacket

/-!
# Zhislin binding and ground states in the fermionic sector

## Main results

* `fermionic_zhislin` proves strict binding when the total nuclear charge exceeds the residual
  electron count.
* `fermionic_molecule_ground_state` gives the normalized antisymmetric ground eigenfunction.
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger.Kato
open SpaceDHilbertSpace MeasureTheory SchwartzMap Filter Topology

namespace QM.Schrodinger.HVZ

variable {K : ℕ} (R : Fin K → R3) (Z : Fin K → ℝ)

private theorem localized_fermionic_trials (n : ℕ)
    (hbind : fermionicEnergy R Z (n + 1) < fermionicEnergy R Z n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∃ f : 𝓢(Space ((n + 1) * 3), ℂ),
      schwartzIncl volume f ∈ fermionicSector (n + 1) ∧
      (∀ x, f x ≠ 0 → ∀ i, ‖pos i x‖ ≤ 4 * t) ∧
      (1 / 2 ≤ ∫ x, ‖f x‖ ^ 2) ∧
      kinForm f + potForm (molecule (n + 1) R Z).potential f ≤
        fermionicEnergy R Z (n + 1) * (∫ x, ‖f x‖ ^ 2) + C / t ^ 2 := by
  let E := fermionicEnergy R Z (n + 1)
  let gap := fermionicEnergy R Z n - E
  have hp : 0 < gap := sub_pos.mpr hbind
  obtain ⟨G, hG, hloc⟩ := fermionic_exterior_estimate R Z n
  let A := ∑ k, |Z k|
  let S := ∑ k, ‖R k‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have small (a : ℝ) : Tendsto (fun t : ℝ ↦ a / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul a)
  have small₂ : Tendsto (fun t : ℝ ↦ (G + 1) / t ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_inv_atTop_zero.pow 2).const_mul (G + 1)
  refine ⟨G + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop S,
    (small A).eventually (gt_mem_nhds (half_pos hp)),
    small₂.eventually (gt_mem_nhds (by linarith : 0 < gap / 4))] with t ht htS ha hc
  let L := S + t
  have hL : 0 < L := add_pos_of_nonneg_of_pos hS ht
  let J := escapeCut (N := n + 1) L none
  have hJ := escapeCut_temp L (none : Option (Fin (n + 1)))
  obtain ⟨g, hg, hgn, hge⟩ := exists_fermionic_schwartz_lt R Z (n + 1)
    (lt_add_of_pos_right E (by positivity : 0 < 1 / t ^ 2))
  let f := cutMul J g
  have hf : schwartzIncl volume f ∈ fermionicSector (n + 1) := by
    apply (schwartzIncl_mem_fermionic_iff _).mpr
    intro p x
    simp only [f, cutMul_apply' hJ, J, escapeCut_none_electronPerm,
      (schwartzIncl_mem_fermionic_iff g).mp hg, smul_comm (escapeCut L none x)]
  let B := ∫ x, ‖f x‖ ^ 2
  have hnorm x : ‖f x‖ ^ 2 = J x ^ 2 * ‖g x‖ ^ 2 := norm_cutMul_sq hJ g x
  have hmass : (∫ x, (1 - J x ^ 2) * ‖g x‖ ^ 2) = 1 - B := by
    simp_rw [sub_mul, one_mul, ← hnorm]
    rw [integral_sub (integrable_norm_sq_schwartz g) (integrable_norm_sq_schwartz f), hgn]
  have hB : B ≤ 1 := by
    have h := integral_nonneg (μ := volume) (fun x ↦ show 0 ≤ (1 - J x ^ 2) * ‖g x‖ ^ 2 by
      have hh := (escapeCut_interior (N := n + 1) L hL).2 x
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hh.1 hh.2)) (sq_nonneg _))
    rw [hmass] at h
    linarith
  have hcost : G / L ^ 2 ≤ G / t ^ 2 := div_le_div_of_nonneg_left hG (by positivity)
    (pow_le_pow_left₀ ht.le (le_add_of_nonneg_left hS) 2)
  have hed := hloc t ht g hg
  change kinForm f + potForm _ f + (fermionicEnergy R Z n - A / t) *
    (∫ x, (1 - J x ^ 2) * ‖g x‖ ^ 2) - G / L ^ 2 * (∫ x, ‖g x‖ ^ 2) ≤ _ at hed
  rw [hgn, mul_one, hmass] at hed
  have hcoef : E + gap / 2 ≤ fermionicEnergy R Z n - A / t := by dsimp [gap] at ha ⊢; linarith
  have haux := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hB)
  have hsplit : (G + 1) / t ^ 2 = G / t ^ 2 + 1 / t ^ 2 := add_div _ _ _
  have hineq : kinForm f + potForm (molecule (n + 1) R Z).potential f +
      (E + gap / 2) * (1 - B) ≤ E + (G + 1) / t ^ 2 := by linarith
  have hv := form_ge_fermionicEnergy R Z f hf
  change E * B ≤ _ at hv
  refine ⟨f, hf, fun x hx i ↦ ?_, ?_, ?_⟩
  · have hj : J x ≠ 0 := fun h ↦ hx (by
      change cutMul J g x = 0
      rw [cutMul_apply' (J := J) hJ, h, zero_smul])
    exact (near_of_escapeCut_none_ne_zero hL hj i).trans (by dsimp [L]; linarith)
  · change 1 / 2 ≤ B
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) hp]
  · change _ ≤ E * B + _
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hB)]

private theorem binding_step {m : ℕ} (hbind : fermionicEnergy R Z (m + 1) < fermionicEnergy R Z m)
    (hZ : ((m + 1 : ℕ) : ℝ) < ∑ k, Z k) :
    fermionicEnergy R Z ((m + 1) + 1) < fermionicEnergy R Z (m + 1) := by
  let n := m + 1
  let E := fermionicEnergy R Z n
  let c := netCharge Z n
  have hc : 0 < c := sub_pos.mpr hZ
  let η := nearFrac Z n
  have hη : 0 < η := nearFrac_pos hc
  have hη1 : η < 1 := nearFrac_lt_one hc
  let κ := 4 / η
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let Ab := ∫ r, ‖bump1 r‖ ^ 2
  let Db := ∫ r, gradSqR bump1 r
  let Kn := 2 * ∑ k, |Z k| * ‖R k‖
  have hAb : 0 < Ab := integral_norm_bump1_sq_pos
  obtain ⟨C, hC, htrials⟩ := localized_fermionic_trials R Z m hbind
  let D := 2 * C * κ ^ 2 + Db / (2 * Ab) + Kn
  let S := ∑ k, ‖R k‖
  obtain ⟨t, ⟨φ, hφ, hsup, hB, hq⟩, ht, htR, htD⟩ := (htrials.and
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop (2 * S / κ)).and
      (eventually_gt_atTop ((4 * D / c) / κ))))).exists
  let L := κ * t
  have hL : 0 < L := mul_pos hκ ht
  have hR : ∀ k, ‖R k‖ ≤ L / 2 := by
    intro k
    have h := Finset.single_le_sum (f := fun k ↦ ‖R k‖) (fun k _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
    have h' := (div_lt_iff₀ hκ).mp htR
    change ‖R k‖ ≤ L / 2
    change ‖R k‖ ≤ S at h
    rw [mul_comm t κ] at h'
    change 2 * S < L at h'
    linarith
  have hD : D / L ^ 2 < c / (4 * L) := by
    have h := (div_lt_iff₀ hc).mp ((div_lt_iff₀ hκ).mp htD)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc D * (4 * L) = (4 * D) * L := by ring
      _ < (L * c) * L := mul_lt_mul_of_pos_right (by simpa [L, mul_comm] using h) hL
      _ = _ := by ring
  have hsize : 4 * t = η * L := by dsimp [L, κ]; field_simp
  have hsep : η * L < L := by simpa using mul_lt_mul_of_pos_right hη1 hL
  let B := ∫ x, ‖φ x‖ ^ 2
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hB
  have htail (j : Fin n) : tailMass Z n L φ j = 0 := by
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : φ z = 0
    · simp [hz]
    · have hle : ‖pos j z‖ ≤ nearFrac Z n * L := (hsup z hz j).trans_eq hsize
      simp [not_lt_of_ge hle]
  let g := bumpL hL.ne'
  let v := tensorS 0 g φ
  have hv (x : Space ((n + 1) * 3)) : v x = g (pos 0 x) * φ (restPos 0 x) := tensorS_apply _ _ _ _
  have hs : ∀ x ∈ tsupport (⇑v), firstElectronOuter x := by
    have hcl : IsClosed {x : Space ((n + 1) * 3) | L ≤ ‖pos (0 : Fin (n + 1)) x‖ ∧
        ∀ j : Fin n, ‖pos j.succ x‖ ≤ η * L} := by
      change IsClosed ({x | L ≤ ‖pos (0 : Fin (n + 1)) x‖} ∩
        {x | ∀ j : Fin n, ‖pos j.succ x‖ ≤ η * L})
      apply (isClosed_le continuous_const (contDiff_pos (0 : Fin (n + 1))).continuous.norm).inter
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun j ↦
        isClosed_le (contDiff_pos j.succ).continuous.norm continuous_const
    have hsub := closure_minimal (s := Function.support (⇑v)) (t := {x | L ≤ ‖pos 0 x‖ ∧
        ∀ j : Fin n, ‖pos j.succ x‖ ≤ η * L}) (fun x hx ↦ by
      change v x ≠ 0 at hx
      rw [hv x] at hx
      have h := mul_ne_zero_iff.mp hx
      refine ⟨(bumpL_ne_zero hL h.1).1.le, fun j ↦ ?_⟩
      simpa [hsize] using hsup (restPos 0 x) h.2 j) hcl
    exact fun x hx j ↦ ((hsub hx).2 j).trans_lt (hsep.trans_le (hsub hx).1)
  have hr (p : Equiv.Perm (Fin n)) x :
      v (electronPerm (residualPerm 0 p) x) = ((p.sign : ℤ) : ℂ) • v x := by
    have e := electronPerm_splitPos (0 : Fin (n + 1)) p (pos 0 x) (restPos 0 x)
    rw [splitPos_pos_restPos] at e
    simp only [hv, e, pos_splitPos_self, restPos_splitPos, (schwartzIncl_mem_fermionic_iff φ).mp hφ,
      smul_eq_mul]
    ring
  have hlow := fermionicEnergy_le_separated_form R Z v hs hr
  have htrial := form_tensorS_le R Z hc g hL (fun r ↦ bumpL_ne_zero hL) hR φ (t := 1) one_pos
  simp only [htail, Finset.sum_const_zero, mul_zero, add_zero, g, integral_norm_bumpL_sq hL,
    integral_gradSqR_bumpL hL] at htrial
  let q := kinForm φ + potForm (molecule n R Z).potential φ
  change _ ≤ L ^ 3 * Ab * q + 1 / 2 * (L * Db) * B +
    (-c / (4 * L) + Kn / L ^ 2) * (L ^ 3 * Ab * B) at htrial
  rw [show v = tensorS 0 g φ from rfl, integral_norm_tensorS_sq, integral_norm_bumpL_sq hL] at hlow
  have htL : C / t ^ 2 = C * κ ^ 2 / L ^ 2 := by dsimp [L]; field_simp
  have hq' : q ≤ E * B + B * (2 * C * κ ^ 2 / L ^ 2) := by
    rw [htL] at hq
    have hnon : 0 ≤ C * κ ^ 2 / L ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) hnon,
      show 2 * C * κ ^ 2 / L ^ 2 = 2 * (C * κ ^ 2 / L ^ 2) by ring]
  have hidentity :
      L ^ 3 * Ab * q + 1 / 2 * (L * Db) * B +
        (-c / (4 * L) + Kn / L ^ 2) * (L ^ 3 * Ab * B) =
        L ^ 3 * Ab * (q + B * ((Db / (2 * Ab) + Kn) / L ^ 2 - c / (4 * L))) := by
    field_simp; ring
  rw [hidentity] at htrial
  have hd : 2 * C * κ ^ 2 / L ^ 2 + ((Db / (2 * Ab) + Kn) / L ^ 2 - c / (4 * L)) < 0 := by
    dsimp [D] at hD
    linarith [show (2 * C * κ ^ 2 + Db / (2 * Ab) + Kn) / L ^ 2 =
      2 * C * κ ^ 2 / L ^ 2 + (Db / (2 * Ab) + Kn) / L ^ 2 by ring]
  have hq'' : q + B * ((Db / (2 * Ab) + Kn) / L ^ 2 - c / (4 * L)) < E * B := by
    nlinarith [mul_neg_of_pos_of_neg hB0 hd]
  have hlt := hlow.trans_lt (htrial.trans_lt (mul_lt_mul_of_pos_left hq'' (by positivity)))
  change fermionicEnergy R Z (n + 1) * (L ^ 3 * Ab * B) < L ^ 3 * Ab * (E * B) at hlt
  rw [show L ^ 3 * Ab * (E * B) = E * (L ^ 3 * Ab * B) by ring] at hlt
  exact lt_of_mul_lt_mul_right hlt (by positivity)

/-- Zhislin's strict binding inequality for spinless fermions. -/
theorem fermionic_zhislin (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k) :
    fermionicEnergy R Z (n + 1) < fermionicEnergy R Z n := by
  induction n with
  | zero => exact fermionic_binding_one R Z (by simpa using hZ)
  | succ m ih => exact binding_step R Z (ih (by push_cast at hZ; linarith)) hZ

/-- A molecule with positive net charge before addition binds the extra spinless fermion. -/
theorem fermionic_molecule_ground_state (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k) :
    ∃ u : (fermionicHamiltonian R Z (n + 1)).domain, ‖(u : FermionicSpace (n + 1))‖ = 1 ∧
      fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) •
        (u : FermionicSpace (n + 1)) :=
  exists_fermionic_ground_state R Z n (fermionic_zhislin R Z n hZ)

/-- The density of the normalized fermionic ground state integrates to the electron count
and satisfies the spherical cusp condition at each distinct nucleus. -/
theorem fermionic_molecule_ground_state_density (n : ℕ) (hZ : (n : ℝ) < ∑ k, Z k)
    (hR : Function.Injective R) :
    ∃ u : (fermionicHamiltonian R Z (n + 1)).domain, ‖(u : FermionicSpace (n + 1))‖ = 1 ∧
      fermionicHamiltonian R Z (n + 1) u = (fermionicEnergy R Z (n + 1) : ℂ) •
        (u : FermionicSpace (n + 1)) ∧
      ∃ g : Space ((n + 1) * 3) → ℂ, Continuous g ∧ ⇑u.val.val =ᵐ[volume] g ∧
        Continuous (oneDensity g) ∧
        (∀ r : R3, (∀ k, r ≠ R k) → DifferentiableAt ℝ (oneDensity g) r) ∧
        (∫ r, oneDensity g r) = (n + 1 : ℕ) ∧
        ∀ k, HasDerivWithinAt (ForMathlib.sphericalAvg (oneDensity g) (R k))
          (-2 * Z k * oneDensity g (R k)) (Set.Ici 0) 0 := by
  obtain ⟨u, hn, he⟩ := fermionic_molecule_ground_state R Z n hZ
  obtain ⟨g, hg, hae, hc, hdiff, hi, hcusp⟩ := (molecule (n + 1) R Z).steiner_density R Z
    (by omega) rfl rfl hR u.property (congrArg Subtype.val he)
  refine ⟨u, hn, he, g, hg, hae, hc, hdiff, ?_, hcusp⟩
  rw [hi, ← norm_sq_eq_integral]
  change ‖u.val.val‖ = 1 at hn
  simp [hn]

end QM.Schrodinger.HVZ
