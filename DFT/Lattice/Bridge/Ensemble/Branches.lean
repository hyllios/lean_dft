/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Parity
import QM.Finite.Perturbation

/-!
# Local eigenbranches of the biased singlet dimer

Work in the parity eigenbasis at zero bias. The phase and scale of each
local eigenvector are fixed by keeping one coordinate equal to one.

## Main results

* `Dimer.in_parity_basis` identifies the biased Hamiltonian in these coordinates.
* `Dimer.local_branches` gives all three branches in increasing order near zero.
* `Dimer.Branch.component` gives the first change of a transverse component.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite HubbardDimer Filter Topology

abbrev Ket := Fin 3 → ℂ

def probe (t U : ℝ) : Mat := Matrix.of (line t U)

def biased (t U v : ℝ) :=
  diagonal (fun i => (symE t U i : ℂ)) + (v : ℂ) • probe t U

variable {t U : ℝ} {i j : Fin 3}

lemma probe_eq (t U : ℝ) :
    probe t U = !![(0 : ℂ),ionicAmp t U,0; ionicAmp t U,0,covAmp t U;
      0,covAmp t U,0] := by
  ext i j
  exact probe_table t U i j

theorem in_parity_basis (ht : 0 < t) (U v : ℝ) (i j : Fin 3) :
    star (symBasis ht U i).ofLp ⬝ᵥ
      (symH t U + (v : ℂ) • bias) *ᵥ (symBasis ht U j).ofLp = biased t U v i j := by
  rw [add_mulVec, smul_mulVec, sym_eigen, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_comm (star _) (symBasis ht U j).ofLp,
    ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp (symBasis ht U).orthonormal,
    biased, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, probe, of_apply,
    line, symBasis_eq, symBasis_eq]
  by_cases h : i = j <;> simp [h]

theorem sym_strict (ht : 0 < t) (U : ℝ) : StrictMono (symE t U) := by
  have hh := abs_lt.mp (abs_lt_cH (U := U) ht.ne')
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [symE,E0] at * <;> linarith

structure Branch (t U : ℝ) (i : Fin 3) where
  u : ℝ → Ket
  e : ℝ → ℝ
  cont : ContinuousAt u 0
  energy : ContinuousAt e 0
  start : u 0 = Pi.single i 1
  base : e 0 = symE t U i
  fixed : ∀ v, u v i = 1
  eqn : ∀ᶠ v in 𝓝 0, biased t U v *ᵥ u v = (e v : ℂ) • u v

lemma row_eq (v : ℝ) (x : Ket) (i : Fin 3) :
    (biased t U v *ᵥ x) i = symE t U i * x i + v * (probe t U *ᵥ x) i := by
  simp [biased, add_mulVec, smul_mulVec, mulVec_diagonal]

lemma biased_hermitian (t U v : ℝ) : (biased t U v).IsHermitian := by
  have h : (probe t U).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [probe_eq]
  exact (isHermitian_diagonal_of_self_adjoint _ (by ext; simp)).add
    (h.smul (by simp [IsSelfAdjoint]))

theorem branch_exists (ht : 0 < t) (U : ℝ) (i : Fin 3) : Nonempty (Branch t U i) := by
  obtain ⟨u,e,hu,hu₀,hn,he⟩ := exists_simpleEigenbranch (symE t U) i (probe t U)
    (fun j hj => (sym_strict ht U).injective.ne hj)
  have hc : ContinuousAt u 0 := continuousAt_pi.mpr fun j => (hu j).continuousAt
  have ha : e =ᶠ[𝓝 0] fun v => (symE t U i : ℂ) + v * (probe t U *ᵥ u v) i :=
    he.mono fun v hv => by simpa [hn] using (hv i).symm
  have hd : ContinuousAt e 0 := by
    apply ContinuousAt.congr _ ha.symm
    unfold mulVec dotProduct
    fun_prop
  refine ⟨⟨u,fun v => (e v).re,hc,
    Complex.continuous_re.continuousAt.comp hd,funext hu₀,?_,hn,?_⟩⟩
  · simp [ha.eq_of_nhds]
  filter_upwards [he] with v hv
  have heq : biased t U v *ᵥ u v = e v • u v := funext fun j => (row_eq ..).trans (hv j)
  have hne : u v ≠ 0 := by intro h; simpa [h] using hn v
  have ev : Module.End.HasEigenvalue (biased t U v).toLin' (e v) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector _ _ (u v) from
        ⟨Module.End.mem_eigenspace_iff.mpr heq, hne⟩)
  have hm := ev.mem_spectrum
  rw [Matrix.spectrum_toLin', (biased_hermitian t U v).spectrum_eq_image_range] at hm
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := hm
  rw [heq, ← hk]
  rfl

theorem local_branches (ht : 0 < t) (U : ℝ) :
    ∃ B : ∀ i, Branch t U i, ∀ᶠ v in 𝓝 0, StrictMono (fun i => (B i).e v) := by
  let B := fun i => Classical.choice (branch_exists ht U i)
  refine ⟨B,?_⟩
  simp only [StrictMono, eventually_all]
  exact fun i j h => (B i).energy.eventually_lt (B j).energy (by
    simp only [Branch.base]; exact sym_strict ht U h)

theorem Branch.component (ht : 0 < t) (b : Branch t U i) (h : i ≠ j) :
    Tendsto (fun v : ℝ => b.u v j / (v : ℂ)) (𝓝[≠] 0)
      (𝓝 (probe t U j i / ((symE t U i : ℂ) - symE t U j))) := by
  have hd : (symE t U i : ℂ) - symE t U j ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (sym_strict ht U).injective.ne h)
  have hn : ContinuousAt (fun v => (probe t U *ᵥ b.u v) j) 0 := by
    have hc (k : Fin 3) : ContinuousAt (fun v => b.u v k) 0 := continuousAt_pi.mp b.cont k
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    exact ((continuousAt_const.mul (hc 0)).add (continuousAt_const.mul (hc 1))).add
      (continuousAt_const.mul (hc 2))
  have he : ContinuousAt (fun v => (b.e v : ℂ) - symE t U j) 0 := by
    have := b.energy
    fun_prop
  have hl := hn.tendsto.div he.tendsto (by simpa [b.base] using hd)
  simp only [b.start, mulVec_single_one, b.base] at hl
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [b.eqn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (he.eventually_ne (by simpa [b.base] using hd)).filter_mono nhdsWithin_le_nhds]
    with v hv hv0 hne
  have hr := congrFun hv j
  rw [row_eq, Pi.smul_apply, smul_eq_mul] at hr
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hne (Complex.ofReal_ne_zero.mpr hv0)]
  linear_combination hr

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
