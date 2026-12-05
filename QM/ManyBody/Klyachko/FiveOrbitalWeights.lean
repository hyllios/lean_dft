/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.ParticleHoleTests
import QM.ManyBody.Klyachko.ThreeParticleVertex
import QM.ManyBody.Klyachko.TwoFermionCriterion

/-!
# Polynomial witnesses for three particles in five orbitals

## Main results

* `threeParticle_five_weights` realizes every rational point of the occupation polytope
  by a homogeneous polynomial of the corresponding normalized orbital weight.
* `threeParticle_five_vertex_weights` gives the vertex witnesses at this filling.
-/

namespace QM.ManyBody.Klyachko

/-- At filling $(3,5)$ every rational Schubert-admissible spectrum is the normalized
weight of a product of powers of the determinant coordinate and the quadratic Pfaffian. -/
theorem threeParticle_five_weights {q : Fin 5 → ℚ}
    (hq : (fun i => (q i : ℝ)) ∈ occupationPolytope (by decide : 3 ≤ 5)) :
    IsPolynomialWeight 5 3 q := by
  let x (i : Fin 5) : ℝ := q i
  obtain ⟨ho, hb, ht, hk⟩ := hq
  have holes := (satisfiesKlyachko_particleHole_iff (by decide : 3 + 2 = 5) x).mp hk
  have h := oddOccupationSum_le_of_satisfiesKlyachko (by decide : 2 ≤ 5) holes
  have he : (Finset.univ.filter fun i : Fin 5 => i.val % 2 = 0) = {0, 2, 4} := by decide
  simp only [oddOccupationSum, he] at h
  norm_num [Fin.rev, x, Fin.reduceFinMk] at h
  norm_num [Fin.sum_univ_succ] at ht
  have o12 := ho (by decide : (1 : Fin 5) ≤ 2)
  have o34 := ho (by decide : (3 : Fin 5) ≤ 4)
  have top := (hb 0).2
  have shape : q 0 = 1 ∧ q 1 = q 2 ∧ q 3 = q 4 ∧ q 2 + q 4 = 1 := by
    exact_mod_cast (show (q 0 : ℝ) = 1 ∧ (q 1 : ℝ) = q 2 ∧ (q 3 : ℝ) = q 4 ∧
        (q 2 : ℝ) + q 4 = 1 by
      change (q 2 : ℝ) ≤ q 1 at o12
      change (q 4 : ℝ) ≤ q 3 at o34
      change (q 0 : ℝ) ≤ 1 at top
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  obtain ⟨h0, h12, h34, h24⟩ := shape
  have order : q 4 ≤ q 2 := by
    exact_mod_cast (show (q 4 : ℝ) ≤ q 2 from ho (by decide : (2 : Fin 5) ≤ 4))
  have nonneg : 0 ≤ q 4 := by exact_mod_cast (show (0 : ℝ) ≤ q 4 from (hb 4).1)
  let sl (i : Fin 5) : ℚ := if i.val < 3 then 1 else 0
  let pf (i : Fin 5) : ℚ := if i.val = 0 then 1 else if i.val < 5 then 1 / 2 else 0
  have hsl : IsPolynomialWeight 5 3 sl := isPolynomialWeight_slater (by decide)
  have hpf : IsPolynomialWeight 5 3 pf := threeParticle_half_weight (by decide)
  have mix := convex_isPolynomialWeight 5 3 hsl hpf
    (show 0 ≤ q 2 - q 4 by linarith) (show 0 ≤ 2 * q 4 by linarith)
    (show q 2 - q 4 + 2 * q 4 = 1 by linarith)
  have eq : (q 2 - q 4) • sl + (2 * q 4) • pf = q := by
    funext i
    fin_cases i <;> norm_num [Pi.add_apply, Pi.smul_apply, sl, pf] <;> linarith
  exact eq ▸ mix

/-- Every vertex at filling $(3,5)$ has a polynomial witness of its normalized weight. -/
theorem threeParticle_five_vertex_weights {x : Fin 5 → ℝ}
    (hx : x ∈ (occupationPolytope (by decide : 3 ≤ 5)).extremePoints ℝ) :
    ∃ q, IsPolynomialWeight 5 3 q ∧ ∀ i, (q i : ℝ) = x i := by
  obtain ⟨q, hq⟩ := exists_rat_of_occupation_vertex _ hx
  exact ⟨q, threeParticle_five_weights (by simpa only [hq] using hx.1), hq⟩

end QM.ManyBody.Klyachko
