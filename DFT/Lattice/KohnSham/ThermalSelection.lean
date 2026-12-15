/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Aufbau
import DFT.Lattice.KohnSham.ThermalInversion
import QM.Finite.Ensemble.Cooling

/-!
# Cooling at fixed density

The canonical field may depend on the temperature. Compactness is needed
only for the states. Equality in the scalar entropy Jensen inequality
in a midpoint eigenbasis rules out distinct maximum-entropy limits.

## Main results

* `fixed_density_minimum` identifies the unique constrained free-energy minimizer.
* `cooling_selection` selects the unique most entropic energy minimizer.
-/

namespace DFT.Lattice.KohnSham.Thermal

open QM.Finite QM.ManyBody Matrix Filter Topology
open scoped ComplexOrder
noncomputable section

variable {M N : ℕ} {H : Matrix (Conf M N) (Conf M N) ℂ} {ρ : Fin M → ℝ}
  {β : ℝ} {v : Fin M → ℝ}

/-- The diagonal of the state gives the occupation of each site. -/
def stateDensity (X : MState (Conf M N)) (i : Fin M) : ℝ :=
  ∑ s, (X.M.mat s s).re * occF i s

/-- Internal energy excludes the field used to maintain the density. -/
def internalEnergy (H : Matrix (Conf M N) (Conf M N) ℂ) (X : MState (Conf M N)) : ℝ :=
  (trace (X.M.mat * H)).re

private lemma field_energy (X : MState (Conf M N)) :
    internalEnergy (canonicalHam H v) X = internalEnergy H X + ∑ i, v i * stateDensity X i := by
  simp only [internalEnergy, canonicalHam, Matrix.mul_add, trace_add, Complex.add_re,
    stateDensity, Finset.mul_sum, add_right_inj]
  rw [Finset.sum_comm (f := fun i s => v i * ((X.M.mat s s).re * occF i s))]
  simp only [trace, diag_apply, mul_diagonal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

private lemma canonical_hermitian (hH : H.IsHermitian) (v : Fin M → ℝ) :
    (canonicalHam H v).IsHermitian := by
  apply hH.add
  ext s t
  by_cases h : s = t
  · subst t; simp
  · simp [h, Ne.symm h]

/-- The state at a prescribed field uniquely minimizes the free energy at its density. -/
theorem fixed_density_minimum [Nonempty (Conf M N)] (hH : H.IsHermitian) (hb : 0 < β)
    (hv : density H β v = ρ) (G : MState (Conf M N))
    (hG : G.M.mat = gibbs (canonicalHam H v) β) :
    stateDensity G = ρ ∧ ∀ X, stateDensity X = ρ →
      internalEnergy H G - β⁻¹ * Sᵥₙ G ≤ internalEnergy H X - β⁻¹ * Sᵥₙ X ∧
      (internalEnergy H X - β⁻¹ * Sᵥₙ X = internalEnergy H G - β⁻¹ * Sᵥₙ G → X = G) := by
  have hd : stateDensity G = ρ := by
    funext i
    simpa only [stateDensity, hG, density] using congrFun hv i
  have hh := canonical_hermitian hH v
  have hg : G = gibbsState hh β := MState.ext_m hG
  have he := (freeEnergy_eq_iff hh hb G).mpr hg
  change internalEnergy _ _ - _ = _ at he
  rw [field_energy, hd] at he
  refine ⟨hd, fun X hx => ⟨?_, fun heq => ?_⟩⟩
  · have h := freeEnergy_le hh hb X
    change _ ≤ internalEnergy _ _ - _ at h
    rw [field_energy, hx] at h
    linarith
  · apply Eq.trans _ hg.symm
    apply (freeEnergy_eq_iff hh hb X).mp
    change internalEnergy _ _ - _ = _
    rw [field_energy, hx]
    linarith

/-- Minimum energy at fixed density, followed by maximum entropy on that face. -/
def Selected (H : Matrix (Conf M N) (Conf M N) ℂ) (ρ : Fin M → ℝ)
    (X : MState (Conf M N)) : Prop :=
  stateDensity X = ρ ∧ ∀ Y, stateDensity Y = ρ →
    internalEnergy H X ≤ internalEnergy H Y ∧
    (internalEnergy H Y = internalEnergy H X → Sᵥₙ Y ≤ Sᵥₙ X)

/-- At fixed interior density the canonical states converge to the unique
maximum-entropy energy minimizer. No convergence of the fields is assumed. -/
theorem cooling_selection (hH : H.IsHermitian) (hN : 0 < N) (hM : N < M)
    (hr : ∀ i, 0 < ρ i ∧ ρ i < 1) (hs : ∑ i, ρ i = N) :
    ∃ (v : ℝ → Fin M → ℝ) (G : ℝ → MState (Conf M N)) (X : MState (Conf M N)),
      (∀ β : ℝ, 0 < β → (∑ i, v β i) = 0 ∧ density H β (v β) = ρ ∧
        (G β).M.mat = gibbs (canonicalHam H (v β)) β) ∧
      Selected H ρ X ∧ (∀ Y, Selected H ρ Y → Y = X) ∧ Tendsto G atTop (𝓝 X) := by
  have : Nonempty (Conf M N) := conf_nonempty hM.le
  have hv (β : ℝ) : ∃ v, 0 < β → (∑ i, v i) = 0 ∧ density H β v = ρ := by
    by_cases hb : 0 < β
    · obtain ⟨v, hv, _⟩ := existsUnique_potential hH hb hN hM hr hs
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun h => (hb h).elim⟩
  choose v hv using hv
  have hh (β : ℝ) := canonical_hermitian hH (v β)
  let G := fun β => gibbsState (hh β) β
  have hmat : Continuous (fun Y : MState (Conf M N) => Y.M.mat) :=
    HermitianMat.continuous_mat.comp MState.toMat_IsEmbedding.continuous
  have hd : Continuous (stateDensity (M := M) (N := N)) := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ fun s _ =>
      (Complex.continuous_re.comp (hmat.matrix_elem s s)).mul continuous_const
  have hc : IsClosed {X : MState (Conf M N) | stateDensity X = ρ} :=
    isClosed_eq hd continuous_const
  have hmixed : Ensemble.Cooling.MidpointClosed
      (fun X : MState (Conf M N) => stateDensity X = ρ) := by
    intro X Y Z hx hy hm
    funext i
    have e : stateDensity Z i = (1 / 2 : ℝ) * stateDensity X i + 1 / 2 * stateDensity Y i := by
      simp only [stateDensity, hm, Matrix.add_apply, Matrix.smul_apply, Complex.add_re,
        Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, hx, hy]; ring
  obtain ⟨X, hX, hu, ht⟩ := Ensemble.Cooling.cooling H hc hmixed G (by
    intro β hb
    have h := fixed_density_minimum hH hb (hv β hb).2 (G β) rfl
    exact ⟨h.1, fun Y hy => (h.2 Y hy).1⟩)
  exact ⟨v, G, X, fun β hb => ⟨(hv β hb).1, (hv β hb).2, rfl⟩, hX, hu, ht⟩

end
end DFT.Lattice.KohnSham.Thermal
