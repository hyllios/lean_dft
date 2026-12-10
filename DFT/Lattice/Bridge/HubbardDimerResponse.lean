/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Bridge.HubbardDimerAsymmetric

/-!
# Double excitation in the site-imbalance response of an asymmetric Hubbard dimer

The four configurations are ordered as in `hubD`. The two site potentials sum to zero.
We use unnormalized eigenvectors and divide each transition strength by both squared norms.
With squared frequency `z = ω²`, the Lehmann term of gap `d` and weight `w` is
`2 d w / (z - d²)`. Its residue as a function of frequency at `ω = d > 0` is `w`.

## Main results

* `interacting_spectrum` and `ks_spectrum` certify the full eigenpairs and transition weights.
* `dimer_density_match` identifies the same two site occupations for both ground states.
* `no_static_kernel` excludes every constant scalar Dyson kernel, already below both spectra.
-/

open Filter Topology Matrix DFT.Lattice.HK DFT.Lattice.Spin DFT.Lattice.TDDFT

namespace DFT.Lattice.Bridge.HubbardDimer.Response

noncomputable section

private abbrev Vec := Fin 4 → ℝ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev a := Real.sqrt 2
private abbrev b := Real.sqrt 187

/-- Kohn–Sham single-particle gap at half-imbalance `3/14`. -/
def gap : ℝ := 14 * a / b

/-- The dimer with hopping `1/√2` and centered site-potential difference `bias`. -/
def hamiltonian (U bias : ℝ) : Mat :=
  hamN (hubD (a / 2) U) occD ![bias / 2, -bias / 2]

/-- Interacting eigenvectors in increasing energy order. -/
def interactingStates : Mat :=
  ![![2 * a, 3, 3, a], tripD, ![2 * a, -1, -1, -a], ![a, -2, -2, 4 * a]]

/-- Noninteracting ground, triplet, single and double excitations. -/
def ksStates : Mat :=
  ![![17, b, b, 11], tripD, ![b, -3, -3, -b], ![11, -b, -b, 17]]

private def imbalance (x : Vec) : Vec := fun i => (occD 0 i - occD 1 i) * x i

/-- Squared imbalance matrix element between normalized versions of two eigenvectors. -/
def weight (x y : Vec) : ℝ :=
  (y ⬝ᵥ imbalance x) ^ 2 / ((x ⬝ᵥ x) * (y ⬝ᵥ y))

local macro "coordinates" : tactic => `(tactic|
  norm_num [hamiltonian, interactingStates, ksStates, tripD, hubD, hamN, occD,
    imbalance, weight, Matrix.mulVec, dotProduct, Matrix.diagonal, Fin.sum_univ_two,
    Fin.sum_univ_four, gap, Pi.smul_apply, Matrix.add_apply, dens, a, b])

private theorem radicals : a ^ 2 = 2 ∧ b ^ 2 = 187 ∧ 0 < b := by
  exact ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sqrt_pos.2 (by norm_num)⟩

/-- The levels in the full one-up, one-down sector; the triplet is dark. -/
theorem interacting_spectrum :
    (∀ i, hamiltonian (5 / 4) (-(3 / 4)) *ᵥ interactingStates i =
      (![(-1 : ℝ), 0, 1, 5 / 2] i) • interactingStates i) ∧
    (∀ i : Fin 3, weight (interactingStates 0) (interactingStates i.succ) =
      (![0, 25 / 21, 8 / 147] : Fin 3 → ℝ) i) := by
  obtain ⟨ha, _, _⟩ := radicals
  constructor
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;> coordinates <;> nlinarith
  · intro i
    have ha4 : a ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ha]; norm_num
    fin_cases i <;> coordinates <;> ring_nf <;> norm_num [ha4]

/-- The single excitation carries the whole noninteracting imbalance strength.
The doubly occupied upper orbital and the triplet have zero transition weight. -/
theorem ks_spectrum :
    (∀ i, hamiltonian 0 (-3 * a / b) *ᵥ ksStates i =
      (![-gap, 0, 0, gap] i) • ksStates i) ∧
    (∀ i : Fin 3, weight (ksStates 0) (ksStates i.succ) =
      (![0, 187 / 98, 0] : Fin 3 → ℝ) i) := by
  obtain ⟨_, hb, hpos⟩ := radicals
  constructor
  · intro i
    ext j
    fin_cases i <;> fin_cases j <;> coordinates <;>
      field_simp [ne_of_gt hpos] <;> nlinarith [congrArg (fun x : ℝ => a*x) hb]
  · intro i
    fin_cases i <;> coordinates
    ring_nf
    norm_num

/-- After normalization both ground states have occupations (17/14, 11/14). -/
theorem dimer_density_match :
    ∀ x ∈ [interactingStates 0, ksStates 0], ∀ j,
      dens occD x j / (x ⬝ᵥ x) = (![17 / 14, 11 / 14] : Fin 2 → ℝ) j := by
  intro x hx j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> fin_cases j <;> coordinates <;> ring_nf <;> norm_num

/-- Both eigenvector lists are bases, including the two independent states at zero KS energy. -/
theorem spectra_complete : interactingStates.det ≠ 0 ∧ ksStates.det ≠ 0 := by
  have gramI : interactingStates * interactingStatesᵀ =
      diagonal (![28, 2, 12, 42] : Vec) := by
    ext i j
    change interactingStates i ⬝ᵥ interactingStates j = _
    fin_cases i <;> fin_cases j <;>
      norm_num [dotProduct, Fin.sum_univ_four, diagonal,
        interactingStates, tripD, a] <;> ring_nf <;> norm_num
  have gramKS : ksStates * ksStatesᵀ = diagonal (![784, 2, 392, 784] : Vec) := by
    ext i j
    change ksStates i ⬝ᵥ ksStates j = _
    fin_cases i <;> fin_cases j <;>
      norm_num [dotProduct, Fin.sum_univ_four, diagonal,
        ksStates, tripD, b] <;> ring_nf
  constructor
  · intro h
    simpa [det_mul, det_transpose, h, det_diagonal, Fin.prod_univ_four] using congrArg det gramI
  · intro h
    simpa [det_mul, det_transpose, h, det_diagonal, Fin.prod_univ_four] using congrArg det gramKS

/-- K4's noninteracting inversion formula gives the site-potential difference. -/
theorem ks_bias_from_density :
    -2 * (a / 2) * (3 / 14) / Real.sqrt (1 - (3 / 14 : ℝ) ^ 2) = -3 * a / b := by
  rw [show 1 - (3 / 14 : ℝ) ^ 2 = 187 / 196 by norm_num, Real.sqrt_div (by norm_num)]
  norm_num
  ring

/-- The K4 theorem supplies a normalized reference ground state in the gauge with
zero potential on the second site and the same bias as the centered Hamiltonian. -/
theorem ks_reference :
    ∃ ψ, QM.Finite.IsGroundState (hamN (hubD (a / 2) 0) occD ![-3 * a / b, 0]) ψ ∧
      ψ ⬝ᵥ ψ = 1 ∧ dens occD ψ = ![17 / 14, 11 / 14] := by
  have h := (lieb_hubD_asymmetric_KS (t := a / 2) (x := 3 / 14) (by positivity) (by norm_num)).2
  rw [ks_bias_from_density] at h
  convert h using 1
  norm_num

/-- Lehmann response in squared frequency, from the ground row and three excited rows. -/
def response (states : Mat) (energies : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin 3, let d := energies i.succ - energies 0
               2 * d * weight (states 0) (states i.succ) / (z - d ^ 2)

/-- Interacting site-imbalance response. -/
def interactingResponse := response interactingStates ![-1, 0, 1, 5 / 2]
/-- Site-imbalance response at the K4 density-matched potential. -/
def ksResponse := response ksStates ![-gap, 0, 0, gap]

/-- The nonzero transition strengths give two terms for the interacting response and one for KS. -/
theorem response_formulas (z : ℝ) :
    interactingResponse z = (100 / 21) / (z - 4) + (8 / 21) / (z - 49 / 4) ∧
    ksResponse z = (2 * gap * (187 / 98)) / (z - gap ^ 2) := by
  constructor
  · simp [interactingResponse, response, interacting_spectrum.2, Fin.sum_univ_three]
    ring
  · simp [ksResponse, response, ks_spectrum.2, Fin.sum_univ_three]

private theorem scalar_residue (d w : ℝ) (hd : 0 < d) :
    Tendsto (fun ω : ℝ => (ω - d) * (2 * d * w / (ω ^ 2 - d ^ 2))) (𝓝[≠] d) (𝓝 w) := by
  have hc : ContinuousAt (fun ω : ℝ => 2 * d * w / (ω + d)) d := by
    fun_prop (disch := linarith)
  have he : 2 * d * w / (d + d) = w := by field_simp; ring
  rw [← he]
  apply hc.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hn : ω - d ≠ 0 := sub_ne_zero.mpr (show ω ≠ d from hω)
  rw [sq_sub_sq]
  by_cases hp : ω + d = 0
  · simp [hp]
  · field_simp
    ring

private theorem regular_residue (d q w : ℝ) (h : d ^ 2 ≠ q) :
    Tendsto (fun ω : ℝ => (ω - d) * (w / (ω ^ 2 - q))) (𝓝[≠] d) (𝓝 0) := by
  have hc : ContinuousAt (fun ω : ℝ => (ω - d) * (w / (ω ^ 2 - q))) d := by
    fun_prop (disch := exact sub_ne_zero.mpr h)
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {d}ᶜ))

/-- Simple-pole residues in physical frequency, including the sole bright KS excitation. -/
theorem frequency_residues :
    Tendsto (fun ω : ℝ => (ω - 2) * interactingResponse (ω ^ 2)) (𝓝[≠] 2) (𝓝 (25 / 21)) ∧
    Tendsto (fun ω : ℝ => (ω - 7 / 2) * interactingResponse (ω ^ 2)) (𝓝[≠] (7 / 2)) (𝓝 (8 / 147)) ∧
    Tendsto (fun ω : ℝ => (ω - gap) * ksResponse (ω ^ 2)) (𝓝[≠] gap) (𝓝 (187 / 98)) := by
  constructor
  · simp_rw [(response_formulas _).1, mul_add]
    convert (scalar_residue 2 (25 / 21) (by norm_num)).add
      (regular_residue 2 (49/4) (8/21) (by norm_num)) using 1 <;> norm_num
  constructor
  · simp_rw [(response_formulas _).1, mul_add]
    convert (regular_residue (7 / 2) 4 (100 / 21) (by norm_num)).add
      (scalar_residue (7/2) (8/147) (by norm_num)) using 1 <;> norm_num
  · simp_rw [(response_formulas _).2]
    exact scalar_residue gap (187 / 98) (by unfold gap; positivity)

/-- Away from the bare and shifted poles the scalar Dyson formula shifts the squared KS gap. -/
theorem dressed_ks (f z : ℝ) (hbare : z ≠ gap ^ 2)
    (hshift : z ≠ gap ^ 2 + f * (2 * gap * (187 / 98))) :
    ksResponse z / (1 - f * ksResponse z) =
      (2 * gap * (187 / 98)) / (z - (gap ^ 2 + f * (2 * gap * (187 / 98)))) := by
  rw [(response_formulas z).2]
  generalize 2 * gap * (187 / 98) = A at *
  have h : (z - gap ^ 2) - f * A ≠ 0 := by intro he; apply hshift; linarith
  field_simp [sub_ne_zero.mpr hbare, sub_ne_zero.mpr hshift, h]
  ring

/-- A constant scalar kernel cannot satisfy the Dyson equation even throughout the
regular interval `0 < ω² < 1`. Every dressed one-pole response obeys an affine
denominator identity there. Testing at three frequencies rules out that identity. -/
theorem no_static_kernel (f : ℝ) :
    ¬ ∀ z ∈ Set.Ioo (0 : ℝ) 1, interactingResponse z =
      ksResponse z + ksResponse z * f * interactingResponse z := by
  intro h
  have hg : 1 < gap ^ 2 := by
    unfold gap
    rw [div_pow, mul_pow, radicals.1, radicals.2.1]
    norm_num
  let A := 2 * gap * (187 / 98)
  let B := gap ^ 2 + A * f
  have affine (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      ((100 / 21) / (z - 4) + (8 / 21) / (z - 49 / 4)) * (z - B) = A := by
    have e := h z hz
    rw [(response_formulas z).2] at e
    change interactingResponse z =
      A / (z - gap ^ 2) + A / (z - gap ^ 2) * f * interactingResponse z at e
    field_simp [sub_ne_zero.mpr (hz.2.trans hg).ne] at e
    rw [← (response_formulas z).1]
    dsimp only [B]
    linear_combination e
  have h₁ := affine (1/4) (by constructor <;> norm_num)
  have h₂ := affine (1/2) (by constructor <;> norm_num)
  have h₃ := affine (3/4) (by constructor <;> norm_num)
  norm_num at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

end
end DFT.Lattice.Bridge.HubbardDimer.Response
