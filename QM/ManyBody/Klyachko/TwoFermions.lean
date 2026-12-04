/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.SeparatedConfigurations

/-!
# The odd-occupation inequality for two fermions

## Main results

* `exists_rdm1_of_odd_occupation_sum` realizes any ordered trace-two spectrum satisfying
  the odd-occupation bound, in both even and odd orbital dimensions.
-/

namespace QM.ManyBody.Klyachko

/-- The sum of the first, third, fifth, ... occupations, with zero-based Lean indices. -/
def oddOccupationSum {d : ℕ} (n : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val % 2 = 0), n i

private abbrev Second (d : ℕ) := {i : Fin d // i.val % 2 = 1}

private def prev {d : ℕ} (j : Second d) : Fin d := ⟨j.val.val - 1, by grind⟩
private def doublet {d : ℕ} (j : Second d) : Finset (Fin d) := {prev j, j.val}

private lemma doublet_card {d : ℕ} (j : Second d) : (doublet j).card = 2 := by
  have h : prev j ≠ j.val := by
    intro he
    have := congrArg Fin.val he
    simp [prev] at this
    omega
  simp [doublet, h]

private lemma doublet_unique {d : ℕ} {j k : Second d} {i : Fin d}
    (hj : i ∈ doublet j) (hk : i ∈ doublet k) : j = k := by
  simp only [doublet, Finset.mem_insert, Finset.mem_singleton] at hj hk
  apply Subtype.ext
  apply Fin.ext
  have hj' := j.property
  have hk' := k.property
  rcases hj with hj | hj <;> rcases hk with hk | hk <;>
    have h := congrArg Fin.val (hj.symm.trans hk) <;> (try dsimp only [prev] at h) <;> omega

/-- With trace two, the odd-occupation bound forces the diagonal to be a convex combination
of disjoint adjacent determinants. The realizing pure state has squared amplitudes equal
to the second occupation in each pair. The construction also covers odd dimension. -/
theorem exists_rdm1_of_odd_occupation_sum {d : ℕ} (n : Fin d → ℝ) (hn : Antitone n)
    (hpos : ∀ i, 0 ≤ n i) (hs : ∑ i, n i = 2) (hcut : oddOccupationSum n ≤ 1) :
    ∃ Ψ : Fock d, IsNState 2 Ψ ∧ rdm1 Ψ = Matrix.diagonal (fun i => (n i : ℂ)) := by
  classical
  let p (j : Second d) := n j.val
  let m (i : Fin d) := ∑ j : Second d, p j * (if i ∈ doublet j then 1 else 0)
  have hlo : 1 ≤ ∑ j, p j := by
    let A := Finset.univ.filter (fun i : Fin d => i.val % 2 = 0)
    have hA : Aᶜ = Finset.univ.filter (fun i : Fin d => i.val % 2 = 1) := by
      ext k; simp [A]
    have h := Finset.sum_add_sum_compl A n
    rw [hs, hA] at h
    change ∑ i ∈ A, n i ≤ 1 at hcut
    have he : ∑ j : Second d, p j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val % 2 = 1), n i := by
      exact (Finset.sum_subtype (Finset.univ.filter _) (by simp) n).symm
    rw [he]
    linarith
  have hle (i : Fin d) : m i ≤ n i := by
    by_cases h : ∃ j, i ∈ doublet j
    · obtain ⟨j, hj⟩ := h
      have hzero (k : Second d) (_ : k ∈ Finset.univ) (hne : k ≠ j) :
          p k * (if i ∈ doublet k then 1 else 0) = 0 := by
        simp [show i ∉ doublet k from fun hk => hne (doublet_unique hk hj)]
      rw [show m i = _ from Finset.sum_eq_single j hzero (by simp), ite_eq_left hj, mul_one]
      apply hn
      rcases (Finset.mem_insert.mp hj) with hi | hi
      · rw [hi]; exact Nat.sub_le ..
      · rw [Finset.mem_singleton.mp hi]
    · have hnone (j : Second d) : i ∉ doublet j := fun hj => h ⟨j, hj⟩
      simpa [m, hnone] using hpos i
  have hm : ∑ i, m i = (∑ j, p j) * 2 := by
    dsimp only [m]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    simp [Finset.sum_ite_mem, doublet_card]
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
  rw [hm, hs] at htotal
  have hp : ∑ j, p j = 1 := by linarith
  have heq : ∀ i, m i = n i := by
    have H := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hle i)).mp
      (show ∑ i, m i = ∑ i, n i by rw [hm, hs, hp, one_mul])
    exact fun i => H i (Finset.mem_univ _)
  have hsep (j k : Second d) (h : j ≠ k) : 2 ≤ (doublet j \ doublet k).card := by
    have hd : Disjoint (doublet j) (doublet k) :=
      Finset.disjoint_left.mpr fun _ hj hk => h (doublet_unique hj hk)
    rw [sdiff_eq_left.mpr hd, doublet_card]
  obtain ⟨Ψ, hΨ, hd, _⟩ := exists_rdm1_of_separated_configs doublet doublet_card hsep p
    (fun j => hpos j.val) hp
  exact ⟨Ψ, hΨ, by simpa only [heq] using
    (show rdm1 Ψ = Matrix.diagonal (fun i => (m i : ℂ)) from hd)⟩

end QM.ManyBody.Klyachko
