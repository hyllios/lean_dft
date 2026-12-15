/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.StrictBounds

/-!
# Ensemble representability of full generalized density matrices

## Main results

* `ensemble_iff` characterizes the closed thermal range, including the boundary.
-/

namespace QM.ManyBody.Nambu
open Matrix QM.Finite Filter Topology Set
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

lemma continuous_generalized :
    Continuous (generalizedRDM : Op → Mat) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_id'.matrix_mul (continuous_const (y :=
    (doubledField i)ᴴ * doubledField j))).matrix_trace

/-- All full one-body data of mixed states at fixed mode count. -/
def ensembles (M : ℕ) : Set (Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) :=
  range fun X : MState (Finset (Fin M)) => generalizedRDM X.m

/-- Full generalized densities from arbitrary quadratic Gibbs Hamiltonians. -/
def thermal (M : ℕ) (β : ℝ) : Set (Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) :=
  {G | ∃ H : FockOp M, H.IsHermitian ∧ QuadraticFermion H ∧ generalizedRDM (gibbs H β) = G}

lemma compact_ensembles (M : ℕ) : IsCompact (ensembles M) := by
  have hc : Continuous (fun X : MState (Finset (Fin M)) => X.m) :=
    HermitianMat.continuous_mat.comp MState.toMat_IsEmbedding.continuous
  exact isCompact_range (continuous_generalized.comp hc)

variable {G : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}

private lemma regularize (hc : Compatible G) (hp : G.PosSemidef)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let A := (1 - t) • G + (t / 2) • (1 : Mat)
    Compatible A ∧ A.PosDef ∧ (1 - A).PosDef := by
  intro A
  have ha : Compatible A := by
    intro i j
    have he : j.swap = i.swap ↔ i = j := by
      exact ⟨fun h => by simpa using congrArg Sum.swap h.symm, by rintro rfl; rfl⟩
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Matrix.one_apply, he]
    have h := hc i j
    push_cast
    split <;> rename_i hij <;> simp only [hij, ite_true, ite_false] at h ⊢ <;>
      linear_combination (1 - (t : ℂ)) * h
  have hpos : A.PosDef := by
    unfold A
    rw [add_comm]
    exact (PosDef.one.smul (half_pos ht)).add_posSemidef (hp.smul (sub_pos.mpr ht').le)
  rw [complement ha]
  exact ⟨ha, hpos, hpos.transpose.submatrix (fun _ _ h => by simpa using congrArg Sum.swap h)⟩

private lemma approximate {β : ℝ} (hb : 0 < β) (hc : Compatible G)
    (hp : G.PosSemidef) : G ∈ closure (thermal M β) := by
  let A (t : ℝ) := (1 - t) • G + (t / 2) • (1 : Mat)
  have hA : Continuous A := by unfold A; fun_prop
  have ht : Tendsto A (𝓝[>] 0) (𝓝 G) := by
    simpa [A] using (hA.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
  exact (represents_iff hb).2 (regularize hc hp ht ht')

lemma closure_thermal {β : ℝ} (hb : 0 < β) :
    closure (thermal M β) = ensembles M := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (compact_ensembles M).isClosed
    rintro _ ⟨H, hH, _, rfl⟩
    exact ⟨gibbsState hH β, rfl⟩
  rintro _ ⟨X, rfl⟩
  exact approximate hb (compatible X.tr') (generalizedRDM_posSemidef X.psd)

theorem ensemble_iff :
    G ∈ ensembles M ↔ Compatible G ∧ G.PosSemidef ∧ (1 - G).PosSemidef := by
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨compatible X.tr', generalizedRDM_posSemidef X.psd,
      one_sub_generalizedRDM_posSemidef X.psd X.tr'⟩
  rintro ⟨hc, hp, _⟩
  rw [← closure_thermal (β := 1) zero_lt_one]
  exact approximate zero_lt_one hc hp

end
end QM.ManyBody.Nambu
