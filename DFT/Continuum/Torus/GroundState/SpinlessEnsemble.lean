/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.EnergyForms

/-!
# Common ground states of spinless ensembles on the ring

## Main results

* `spinless_common_ground_ensembles` transfers every positive-weight member of either
  ensemble to the other potential when their averaged densities agree in L¹.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set ForMathlib UnitAddTorus QM.ManyBody.Torus.Ring

/-- A normalized scalar periodic H¹ wavefunction with fermionic exchange symmetry. -/
structure SpinlessState (n : ℕ) where
  wave : TorusL2 (Fin (n + 1))
  regular : MemWs 1 wave
  norm_one : ‖wave‖ = 1
  exchange : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ᵐ x ∂torusMeasure (Fin (n + 1)),
    wave (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * wave x

variable {n : ℕ}

/-- The sum of the coordinate marginals, in the periodic H¹ test space. -/
def SpinlessState.density (u : SpinlessState n) : periodicSpace :=
  totalDensityRep (fun _ : Unit => u.wave) (fun _ => u.regular)

/-- Form value of the noninteracting scalar Hamiltonian with kinetic coefficient one. -/
def SpinlessState.energy (u : SpinlessState n) (v : RingDual) : ℝ :=
  spinorKinetic (fun _ : Unit => u.wave) (fun _ => u.regular) + v u.density

def spinlessGroundEnergy (n : ℕ) (v : RingDual) : ℝ :=
  ⨅ u : SpinlessState n, u.energy v

lemma spinlessGroundEnergy_le (v : RingDual) (u : SpinlessState n) :
    spinlessGroundEnergy n v ≤ u.energy v := by
  apply ciInf_le _ u
  obtain ⟨C, _, hC⟩ := many_particle_form_bound v (ε := 1) one_pos
  refine ⟨-(C * (n + 1 : ℕ)), ?_⟩
  rintro _ ⟨z, rfl⟩
  have h := (abs_le.mp (hC n Unit (fun _ => z.wave) (fun _ => z.regular))).1
  simp only [one_mul, z.norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_smul, mul_one] at h
  unfold SpinlessState.energy SpinlessState.density
  linarith


private lemma ensemble_gap {m : ℕ} (p : Fin m → ℝ) (hp : ∑ i, p i = 1)
    (u : Fin m → SpinlessState n) (v w : RingDual)
    (hg : ∀ i, (u i).energy v = spinlessGroundEnergy n v) :
    ∑ i, p i * ((u i).energy w - spinlessGroundEnergy n w) =
      spinlessGroundEnergy n v - spinlessGroundEnergy n w +
        (w - v) (∑ i, p i • (u i).density) := by
  have shift (i) : (u i).energy w - spinlessGroundEnergy n w =
      (spinlessGroundEnergy n v - spinlessGroundEnergy n w) + (w - v) (u i).density := by
    rw [← hg i]
    simp only [SpinlessState.energy, sub_apply]
    ring
  simp only [shift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul,
    map_sum, map_smul, smul_eq_mul]

/-- At a shared ensemble density all participating wavefunctions minimize both forms. -/
theorem spinless_common_ground_ensembles {m k : ℕ} (v w : RingDual)
    (u : Fin m → SpinlessState n) (z : Fin k → SpinlessState n)
    (p : Fin m → ℝ) (q : Fin k → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1)
    (hu : ∀ i, (u i).energy v = spinlessGroundEnergy n v)
    (hz : ∀ j, (z j).energy w = spinlessGroundEnergy n w)
    (hd : (∑ i, p i • densityEmbedding (u i).density) =
      ∑ j, q j • densityEmbedding (z j).density) :
    (∀ i, (u i).energy w = spinlessGroundEnergy n w) ∧
      ∀ j, (z j).energy v = spinlessGroundEnergy n v := by
  have he : (∑ i, p i • (u i).density) = ∑ j, q j • (z j).density :=
    densityEmbedding_injective (by simpa only [map_sum, map_smul] using hd)
  have a := ensemble_gap p hp1 u v w hu
  have b := ensemble_gap q hq1 z w v hz
  rw [he, sub_apply] at a
  rw [sub_apply] at b
  have ha (i) := mul_nonneg (hp i).le (sub_nonneg.mpr (spinlessGroundEnergy_le w (u i)))
  have hb (j) := mul_nonneg (hq j).le (sub_nonneg.mpr (spinlessGroundEnergy_le v (z j)))
  have hA := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ha i)
  have hB := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hb j)
  have zeroA := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp (le_antisymm (by linarith) hA)
  have zeroB := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp (le_antisymm (by linarith) hB)
  exact ⟨fun i => sub_eq_zero.mp ((mul_eq_zero.mp (zeroA i (Finset.mem_univ _))).resolve_left (hp i).ne'),
    fun j => sub_eq_zero.mp ((mul_eq_zero.mp (zeroB j (Finset.mem_univ _))).resolve_left (hq j).ne')⟩

/-- Once an endpoint minimizer is common, every minimizer at the midpoint potential
also minimizes both endpoints. In particular one may select a midpoint Slater state
independently of the states that realized the shared density. -/
theorem spinless_midpoint_ground (v w : RingDual) (u z : SpinlessState n)
    (hu : u.energy v = spinlessGroundEnergy n v) (hw : u.energy w = spinlessGroundEnergy n w)
    (hz : z.energy ((2 : ℝ)⁻¹ • (v + w)) = spinlessGroundEnergy n ((2 : ℝ)⁻¹ • (v + w))) :
    z.energy v = spinlessGroundEnergy n v ∧ z.energy w = spinlessGroundEnergy n w := by
  have mid (y : SpinlessState n) :
      y.energy ((2 : ℝ)⁻¹ • (v + w)) = (y.energy v + y.energy w) / 2 := by
    change _ + (2 : ℝ)⁻¹ * (v y.density + w y.density) = _
    unfold SpinlessState.energy
    ring
  have h := spinlessGroundEnergy_le ((2 : ℝ)⁻¹ • (v + w)) u
  rw [← hz, mid, mid, hu, hw] at h
  have hvz := spinlessGroundEnergy_le v z
  have hwz := spinlessGroundEnergy_le w z
  exact ⟨by linarith, by linarith⟩

end DFT.Continuum.Torus.GroundState
