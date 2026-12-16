/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Lower

/-!
# Attainment with a closed constraint on electronic charge

A minimizing sequence has uniformly bounded photon number. The
subsequence extracted in the number basis retains both electronic
probabilities and cannot increase the limiting energy.

## Main results

* `attain` handles both prescribed and unconstrained imbalance.
* `ground_exists` gives a minimizing state at every external field.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

variable {t g w v j : ℝ} {K : Set ℝ}

theorem attain (ht : 0 < t) (g w : ℝ) (hc : IsClosed K)
    (hi : ∃ u, mass u = 1 ∧ imbalance u ∈ K) :
    ∃ x, mass x = 1 ∧ imbalance x ∈ K ∧
      ∀ u, mass u = 1 → imbalance u ∈ K → energy t g w 0 x ≤ energy t g w 0 u := by
  let S : Set ℝ := {e | ∃ u, mass u = 1 ∧ imbalance u ∈ K ∧ e = energy t g w 0 u}
  obtain ⟨u,hu,huK⟩ := hi
  have hn : S.Nonempty := ⟨_,u,hu,huK,rfl⟩
  have hl : BddBelow S := by
    refine ⟨-t-|w|,?_⟩
    rintro e ⟨y,hy,_,rfl⟩
    have hh := positive_form t g w y
    rw [hy] at hh
    have hz : |w*imbalance y| ≤ |w| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (amp_bounds hy).2.2 (abs_nonneg w)
    linarith [(abs_le.mp hz).1,mul_nonneg ht.le (sq_nonneg ‖y.1.amp-y.2.amp‖),
      sq_nonneg ‖y.1.lower + g • y.1.amp‖,sq_nonneg ‖y.2.lower + (-g) • y.2.amp‖]
  obtain ⟨e,he,hlim,hmem⟩ := exists_seq_tendsto_sInf hn hl
  change ∀ k, ∃ u, mass u = 1 ∧ imbalance u ∈ K ∧ e k = energy t g w 0 u at hmem
  choose s hm hK hval using hmem
  have hb (k : ℕ) := number_bound ht (hm k) (w := w) (g := g)
    ((hval k).symm.le.trans (he (Nat.zero_le k)))
  obtain ⟨φ,x,hφ,ha,hb'⟩ := state_compact s hm hb
  have hx : mass x = 1 := by
    have hh : Tendsto (fun k => mass (s (φ k))) atTop (𝓝 (mass x)) := ha.prob.add hb'.prob
    simp only [hm] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hz : imbalance x ∈ K := hc.mem_of_tendsto (ha.prob.sub hb'.prob)
    (Eventually.of_forall fun k => hK (φ k))
  have he' : Tendsto (fun k => energy t g w 0 (s (φ k))) atTop (𝓝 (sInf S)) := by
    simp_rw [← hval]
    exact hlim.comp hφ.tendsto_atTop
  exact ⟨x,hx,hz,fun y hy hyK => (energy_lower (x := x) (s := s ∘ φ) ht ha hb' he').trans
    (csInf_le hl ⟨y,hy,hyK,rfl⟩)⟩

def rescale (c : ℝ) (s : State) : State := (stretch c s.1,stretch c s.2)

lemma homogeneous (t g w c : ℝ) (s : State) :
    mass (rescale c s) = c^2 * mass s ∧ imbalance (rescale c s) = c^2 * imbalance s ∧
    energy t g w 0 (rescale c s) = c^2 * energy t g w 0 s := by
  simp only [energy,internal,zero_mul,add_zero,rescale,stretched,imbalance,mass]
  simp only [stretch,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  exact ⟨by ring,by ring,by ring⟩

lemma normalized {s : State} (h : 0 < mass s) (t g w : ℝ) :
    ∃ u, mass u = 1 ∧ imbalance u = (densities s).1 ∧
      energy t g w 0 u = rayleigh t g w 0 s := by
  let c := (√(mass s))⁻¹
  obtain ⟨ha,hb,he⟩ := homogeneous t g w c s
  have hc : c^2 = (mass s)⁻¹ := by rw [show c = _ from rfl,inv_pow,Real.sq_sqrt h.le]
  rw [hc] at ha hb he
  refine ⟨_,ha.trans (inv_mul_cancel₀ h.ne'),?_,?_⟩
  · rw [hb,densities,div_eq_inv_mul]
  rw [he,rayleigh,div_eq_inv_mul]

theorem ground_exists (ht : 0 < t) (g v j : ℝ) : ∃ s, Minimizes t g v j s := by
  let w := v-2*g*j
  obtain ⟨x,hx,_,hmin⟩ := attain ht g w isClosed_univ
    ⟨trial 1 0 0,by norm_num [(trial_data 1 0 0).1],Set.mem_univ _⟩
  have hx0 : 0 < mass x := by rw [hx]; norm_num
  have he : rayleigh t g w 0 x = groundEnergy t g w 0 := by
    refine le_antisymm (le_groundEnergy ?_) (groundEnergy_le _ _ _ _ hx0)
    intro s hs
    obtain ⟨u,hu,_,he⟩ := normalized hs t g w
    rw [← he,rayleigh,hx,div_one]
    exact hmin u hu (Set.mem_univ _)
  refine ⟨translate (-j) x,by rw [translated_mass]; exact hx0,?_⟩
  rw [restore _ _ _ _ hx0,eliminate t g v j]
  exact congrArg (· - j^2) he

end
end DFT.Scope.Photon
