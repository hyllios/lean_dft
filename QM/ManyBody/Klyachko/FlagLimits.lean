/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Topology.Instances.UnitaryGroup
import QM.ManyBody.Klyachko.ConfigurationWitnesses

/-!
# Limits of Schubert incidence witnesses

## Main results

* `isClosed_hasSchubertFlag` extends flag incidence from a dense set of states to its closure.
-/

namespace QM.ManyBody.Klyachko

open Matrix Set

private lemma isClosed_rank_le {m n : Type} [Finite m] [Fintype n] (k : ℕ) :
    IsClosed {A : Matrix m n ℂ | A.rank ≤ k} := by
  classical
  let _ := Fintype.ofFinite m
  rw [← isOpen_compl_iff]
  have e : {A : Matrix m n ℂ | A.rank ≤ k}ᶜ =
      ⋃ (s : Finset (n → ℂ)) (_ : s.card = k + 1),
        {A | LinearIndependent ℂ (fun x : s => A *ᵥ x.val)} := by
    ext A
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, exists_prop]
    refine Iff.trans ?_ (LinearMap.le_rank_iff_exists_linearIndependent_finset
      (n := k + 1) (f := A.mulVecLin))
    change k < A.rank ↔ _ ≤ Module.rank ℂ (LinearMap.range A.mulVecLin)
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (Nat.succ_le_iff (m := k) (n := A.rank)).symm
  rw [e]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro _
  apply isOpen_setOfPred_linearIndependent.preimage
  exact continuous_pi fun _ => continuous_pi fun _ => by
    unfold Matrix.mulVec dotProduct
    fun_prop

private lemma continuous_rotation_entry {d : ℕ} (s t : Finset (Fin d)) :
    Continuous (fun b : Matrix (Fin d) (Fin d) ℂ => modeRot b t s) := by
  by_cases h : s.card = t.card
  · simp_rw [modeRot_minor _ t s rfl h]
    exact (continuous_id.matrix_submatrix _ _).matrix_det
  · have zero (b : Matrix (Fin d) (Fin d) ℂ) : modeRot b t s = 0 := strV_apply_eq_zero _ (Ne.symm h)
    simp only [zero]
    exact continuous_const

/-- For fixed Schubert data the set of states admitting a common unitary flag is
closed. In particular incidence proved for generic states extends through degeneracies. -/
theorem isClosed_hasSchubertFlag {d N D : ℕ} (o : Fin D ≃ Conf d N)
    (v : Equiv.Perm (Fin d)) (cut : Fin D) :
    IsClosed {ψ : Fock d | HasSchubertFlag ψ o v cut} := by
  classical
  let U := ↥(unitaryGroup (Fin d) ℂ)
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitaryGroup
  let b (p : Fock d × U) := p.2.val
  have hb : Continuous b := continuous_subtype_val.comp continuous_snd
  let rankSet (j l : Fin d) : Set (Fock d × U) :=
    {p | ((b p).submatrix ((↑) : ↥(Finset.Iic j) → Fin d)
      ((↑) : ↥((Finset.Iic l)ᶜ) → Fin d)).rank ≤ ((Finset.Iic j).filter fun i => l < v i).card}
  let zeroSet (k : Fin D) : Set (Fock d × U) := {p | (modeRotOp (b p) p.1) (o k).val = 0}
  have hr (j l) : IsClosed (rankSet j l) :=
    (isClosed_rank_le _).preimage (hb.matrix_submatrix _ _)
  have hz (k) : IsClosed (zeroSet k) := by
    apply isClosed_eq _ continuous_const
    change Continuous (fun p : Fock d × U => ∑ s, modeRot (b p) (o k).val s * p.1 s)
    exact continuous_finsetSum _ fun s _ => ((continuous_rotation_entry s _).comp hb).mul
      ((PiLp.continuous_apply 2 _ s).comp continuous_fst)
  let incidence := (⋂ j, ⋂ l, rankSet j l) ∩ ⋂ k, ⋂ (_ : k < cut), zeroSet k
  have hclosed : IsClosed incidence :=
    (isClosed_iInter fun j => isClosed_iInter (hr j)).inter
      (isClosed_iInter fun k => isClosed_iInter fun _ => hz k)
  have image : {ψ : Fock d | HasSchubertFlag ψ o v cut} = Prod.fst '' incidence := by
    ext ψ
    constructor
    · rintro ⟨u, hu, hrank, hzero⟩
      refine ⟨(ψ, ⟨u, hu⟩), ⟨?_, ?_⟩, rfl⟩
      · exact mem_iInter.mpr fun j => mem_iInter.mpr (hrank j)
      · exact mem_iInter.mpr fun k => mem_iInter.mpr (hzero k)
    · rintro ⟨⟨ψ, u⟩, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨u, u.property, fun j l => mem_iInter.mp (mem_iInter.mp h₁ j) l,
        fun k hk => mem_iInter.mp (mem_iInter.mp h₂ k) hk⟩
  rw [image]
  exact isClosedMap_fst_of_compactSpace incidence hclosed

end QM.ManyBody.Klyachko
