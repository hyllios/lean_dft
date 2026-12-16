/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Tail

/-!
# Compactness in the oscillator basis

Extract only the amplitudes. The lowered sequence is then determined
in each coordinate and boundedness puts its limit in the Hilbert space.

## Main results

* `orbital_compact` extracts a limit orbital retaining the probability.
* `state_compact` chooses a common subsequence for the two components.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

structure Converges (u : ℕ → Orbital) (x : Orbital) : Prop where
  amp : Pointwise (fun k => (u k).amp) x.amp
  lower : Pointwise (fun k => (u k).lower) x.lower
  prob : Tendsto (fun k => ‖(u k).amp‖^2) atTop (𝓝 (‖x.amp‖^2))

lemma Converges.comp {u : ℕ → Orbital} {x : Orbital} (h : Converges u x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Converges (fun k => u (φ k)) x :=
  ⟨fun i => (h.amp i).comp hφ.tendsto_atTop,fun i => (h.lower i).comp hφ.tendsto_atTop,
    h.prob.comp hφ.tendsto_atTop⟩

lemma mem_limit {u : ℕ → Ladder} {x : ℕ → ℂ} {B : ℝ} (hb : ∀ k, ‖u k‖ ≤ B)
    (hx : Tendsto (fun k => ⇑(u k)) atTop (𝓝 x)) : Memℓp x 2 := by
  apply lp.memℓp_of_tendsto (F := u) _ hx
  exact isBounded_iff_forall_norm_le.mpr ⟨B,Set.forall_mem_range.mpr hb⟩

theorem orbital_compact (u : ℕ → Orbital) {A B : ℝ}
    (ha : ∀ k, ‖(u k).amp‖ ≤ A) (hb : ∀ k, ‖(u k).lower‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (x : Orbital), StrictMono φ ∧ Converges (fun k => u (φ k)) x := by
  have hc := isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0 : ℂ) A
  have hi (k : ℕ) : ⇑(u k).amp ∈ Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) A) := by
    intro n _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (lp.norm_apply_le_norm (by norm_num) _ _).trans (ha k)
  obtain ⟨x,_,φ,hφ,hx⟩ := hc.tendsto_subseq hi
  let y (n : ℕ) := √(↑n+1) • x (n+1)
  have hy : Tendsto (fun k => ⇑(u (φ k)).lower) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro n
    simp only [Orbital.lower_apply]
    exact ((tendsto_pi_nhds.mp hx) (n+1)).const_smul _
  let v : Orbital := ⟨⟨x,mem_limit (fun k => ha (φ k)) hx⟩,
    ⟨y,mem_limit (fun k => hb (φ k)) hy⟩,fun _ => rfl⟩
  have hp : Pointwise (fun k => (u (φ k)).amp) v.amp := tendsto_pi_nhds.mp hx
  exact ⟨φ,v,hφ,hp,tendsto_pi_nhds.mp hy,probability_limit hp (fun k => hb (φ k))⟩

theorem state_compact (s : ℕ → State) {B : ℝ}
    (hm : ∀ k, mass (s k) = 1)
    (hb : ∀ k, ‖(s k).1.lower‖ ≤ B ∧ ‖(s k).2.lower‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (x : State), StrictMono φ ∧
      Converges (fun k => (s (φ k)).1) x.1 ∧ Converges (fun k => (s (φ k)).2) x.2 := by
  have ha (k : ℕ) : ‖(s k).1.amp‖ ≤ 1 ∧ ‖(s k).2.amp‖ ≤ 1 := by
    have hh := hm k
    unfold mass at hh
    constructor <;> nlinarith [sq_nonneg ‖(s k).1.amp‖,sq_nonneg ‖(s k).2.amp‖]
  obtain ⟨φ,x,hφ,hx⟩ := orbital_compact (fun k => (s k).1)
    (fun k => (ha k).1) (fun k => (hb k).1)
  obtain ⟨ψ,y,hψ,hy⟩ := orbital_compact (fun k => (s (φ k)).2)
    (fun k => (ha _).2) (fun k => (hb _).2)
  exact ⟨φ ∘ ψ,(x,y),hφ.comp hψ,hx.comp hψ,hy⟩

end
end DFT.Scope.Photon
