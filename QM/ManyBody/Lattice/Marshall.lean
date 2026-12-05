/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.Heisenberg
import QM.ManyBody.Lattice.MarshallGround

/-!
# Marshall sign rule for the bipartite spin-half Heisenberg antiferromagnet

* `marshall_spin_half` gives a normalized ground vector with the strict Marshall signs,
  and proves complex ground-state simplicity in each fixed magnetization sector.
-/

namespace QM.ManyBody

open Matrix QM.Finite Marshall

private theorem simple_of_no_node {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {H : Matrix C C ℝ} {e : ℝ} {v : C → ℝ} (hv : v ≠ 0) (he : H *ᵥ v = e • v)
    (node : ∀ {w : C → ℝ}, H *ᵥ w = e • w → ∀ i, w i = 0 → w = 0) :
    Module.finrank ℂ (Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)) = 1 := by
  classical
  let L := Module.End.eigenspace (complexMatrix H).mulVecLin (e : ℂ)
  let i : C := Classical.choice inferInstance
  let b : L := ⟨fun j => (v j : ℂ), Module.End.mem_eigenspace_iff.mpr (complexify_eigen he)⟩
  have bi : (b : C → ℂ) i ≠ 0 := by
    change (v i : ℂ) ≠ 0
    exact_mod_cast (fun hi => hv (node he i hi) : v i ≠ 0)
  have eval_inj (z : L) (hz : (z : C → ℂ) i = 0) : z = 0 := by
    obtain ⟨hre, him⟩ := complex_eigen_parts (H := H) (Module.End.mem_eigenspace_iff.mp z.property)
    have hr := node hre i (by simp [hz])
    have hi := node him i (by simp [hz])
    apply Subtype.ext
    funext j
    exact Complex.ext (congrFun hr j) (congrFun hi j)
  have hb : b ≠ 0 := fun h => bi (by rw [h]; rfl)
  apply (finrank_eq_one_iff_of_ne_zero' (K := ℂ) b hb).mpr
  intro z
  let c := (z : C → ℂ) i / (b : C → ℂ) i
  refine ⟨c, (sub_eq_zero.mp (eval_inj (z - c • b) ?_)).symm⟩
  change (z : C → ℂ) i - c * (b : C → ℂ) i = 0
  rw [show c * (b : C → ℂ) i = (z : C → ℂ) i from div_mul_cancel₀ _ bi, sub_self]

/-- Every fixed down-spin sector has a simple complex ground eigenvalue. Its normalized
real eigenvector can be chosen strictly positive after the Marshall sign change. -/
theorem marshall_spin_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (A : Finset V)
    (hAB : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (J : V → V → ℝ) (hJ : ∀ x y, G.Adj x y → 0 < J x y) (r : ℕ) (hr : r ≤ Fintype.card V) :
    let H := heisenberg G A J r
    let K := complexMatrix H
    let e := groundEnergy K
    (∃ u : SpinSector V r → ℝ, u ⬝ᵥ u = 1 ∧ H *ᵥ u = e • u ∧ ∀ s, 0 < marshallSign A s * u s) ∧
    Module.finrank ℂ (Module.End.eigenspace K.mulVecLin (e : ℂ)) = 1 := by
  classical
  let : Nonempty (SpinSector V r) := spinSector_nonempty hr
  let H := heisenberg G A J r
  let e := groundEnergy (complexMatrix H)
  let ε := marshallSign (r := r) A
  let B := signedMatrix H ε
  have hε := marshallSign_sq (r := r) A
  have hH : H.IsSymm := heisenberg_isSymm G A J
  obtain ⟨bound, v, hv, he⟩ := real_ground_data hH
  have off : ∀ i j, i ≠ j → B i j ≤ 0 := marshall_offdiag hAB hJ
  have eig_abs {u : SpinSector V r → ℝ} (hu : H *ᵥ u = e • u) :
      B *ᵥ (fun j => |twist ε u j|) = e • (fun j => |twist ε u j|) := by
    apply abs_eigen_of_nonpos (signed_isSymm hH ε) off (signed_bound bound ε hε)
    apply (signed_eigen_iff ε hε _ _).mpr
    simpa only [twist_twice ε hε] using hu
  have node {u : SpinSector V r → ℝ} (hu : H *ᵥ u = e • u) (i) (hi : u i = 0) : u = 0 := by
    let w := fun j => |twist ε u j|
    have vanish := spinExchange_induction G hG (fun j => w j = 0) i (by simp [w, twist, hi]) (by
      intro x y hxy s hs
      by_cases hm : Equiv.swap x y • s = s
      · simpa only [hm] using hs
      · exact zero_of_negative_bond off (fun _ => abs_nonneg _) (eig_abs hu)
          (marshall_bond_neg hAB hJ hxy s hm) hs)
    have hz : twist ε u = 0 := funext fun j => abs_eq_zero.mp (vanish j)
    rw [← twist_twice ε hε u, hz]
    funext j
    exact mul_zero _
  constructor
  · let w := fun j => |twist ε v j|
    have pos (j) : 0 < w j := by
      apply abs_pos.mpr
      exact mul_ne_zero (fun h => by simpa [ε, h] using hε j) (fun h => hv (node he j h))
    let u := twist ε w
    have hu : H *ᵥ u = e • u := (signed_eigen_iff ε hε w e).mp (eig_abs he)
    have sign (j) : 0 < ε j * u j := by
      change 0 < twist ε (twist ε w) j
      rw [twist_twice ε hε]
      exact pos j
    have hn : 0 < u ⬝ᵥ u := by
      rw [show u ⬝ᵥ u = w ⬝ᵥ w from twist_dot ε hε w w]
      exact Finset.sum_pos (fun j _ => mul_pos (pos j) (pos j)) Finset.univ_nonempty
    let c := (Real.sqrt (u ⬝ᵥ u))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hn)
    refine ⟨c • u, ?_, ?_, fun j => ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp [c]
      field_simp
      nlinarith [Real.sq_sqrt hn.le]
    · rw [mulVec_smul, hu, smul_comm]
    · change 0 < ε j * (c * u j)
      rw [mul_left_comm]
      exact mul_pos hc (sign j)
  · exact simple_of_no_node hv he node

end QM.ManyBody
