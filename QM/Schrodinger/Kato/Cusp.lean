/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Schrodinger.Molecular
import QM.Schrodinger.Kato.HydrogenCusp
import ForMathlib.Analysis.LaplacianCalculus

/-!
# Kato's cusp conditions for molecules

A6 Tier 3 (blueprint section "Kato's theorem for molecules"). Following Fournais,
Hoffmann-Ostenhof, Hoffmann-Ostenhof and Sørensen (Commun. Math. Phys. 255 (2005), p. 3), the
Jastrow factor
`F(x) = -Σ_{i,k} Z_k |x_i - R_k| + ½ Σ_{i<j} |x_i - x_j|`
carries the whole Coulomb singularity of a molecular eigenfunction: `ψ = e^F φ` with `φ` of class
`C^{1,α}`. This file proves that such a factorisation implies Kato's cusp conditions
(Kato 1957, Theorem IIb, eq. (2.13)) at every two-particle coalescence point.

## Main results

* `ForMathlib.hasDerivWithinAt_sphericalAvg_exp_mul`: the average of `e^{c|y - x₀|} g(y)` with `g`
  differentiable at `x₀` has right derivative `c g(x₀)` at `0`.
* `setPos`: move electron `i` to `y`, keeping the others.
* `jastrow`: the Jastrow factor (blueprint `def:jastrow`).
* `laplacian_jastrow`, `contDiffAt_jastrow`, `norm_gradient_jastrow_le`: `F` is `C²` away from the
  coalescence set, `|∇F|` is bounded, and `½ ΔF = V` (blueprint `lem:jastrow-laplacian`).
* `jastrow_gauge`: `ψ = e^F φ` solves `-½Δψ + Vψ = Eψ` iff
  `-½Δφ - ⟪∇F, ∇φ⟫ - ½|∇F|² φ = E φ` (blueprint `thm:jastrow-gauge`).
* `cusp_of_split`: the generic cusp argument along a line of configurations.
* `kato_nuclear_cusp`, `kato_electron_cusp`: Kato's cusp conditions from the factorisation
  (blueprint `thm:kato-cusp-factor`).
-/

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem

open MeasureTheory Set Filter Topology Real Metric

namespace ForMathlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A radial factor comes out of the spherical average. -/
lemma sphericalAvg_exp_mul (c : ℝ) (g : E → ℝ) (x₀ : E) (r : ℝ) :
    sphericalAvg (fun y => exp (c * ‖y - x₀‖) * g y) x₀ r =
      exp (c * |r|) * sphericalAvg g x₀ r := by
  unfold sphericalAvg
  have : ∀ ω : sphere (0 : E) 1, exp (c * ‖x₀ + r • (ω : E) - x₀‖) * g (x₀ + r • (ω : E)) =
      exp (c * |r|) * g (x₀ + r • (ω : E)) := fun ω => by
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs, mul_one]
  simp_rw [this]
  exact integral_const_mul _ _

/-- `r ↦ e^{c|r|}` has right derivative `c` at `0`. -/
lemma hasDerivWithinAt_exp_mul_abs (c : ℝ) :
    HasDerivWithinAt (fun r : ℝ => exp (c * |r|)) c (Ici 0) 0 := by
  have h : HasDerivAt (fun r : ℝ => exp (c * r)) (exp (c * 0) * (c * 1)) 0 :=
    HasDerivAt.exp (HasDerivAt.const_mul c (hasDerivAt_id (x := (0 : ℝ))))
  simp only [mul_zero, exp_zero, mul_one, one_mul] at h
  exact h.hasDerivWithinAt.congr (fun r hr => by rw [abs_of_nonneg (mem_Ici.mp hr)]) (by simp)

/-- **The cusp of a radial exponential factor**: if `g` is differentiable at `x₀` and continuous
on a punctured neighbourhood, the spherical average of `e^{c|y - x₀|} g(y)` about `x₀` has right
derivative `c g(x₀)` at `0`. -/
theorem hasDerivWithinAt_sphericalAvg_exp_mul [Nontrivial E] (c : ℝ) {g : E → ℝ} {x₀ : E}
    (hg : DifferentiableAt ℝ g x₀) (hc : ∀ᶠ y in 𝓝[≠] x₀, ContinuousAt g y) :
    HasDerivWithinAt (sphericalAvg (fun y => exp (c * ‖y - x₀‖) * g y) x₀) (c * g x₀)
      (Ici 0) 0 := by
  have h := (hasDerivWithinAt_exp_mul_abs c).mul (hasDerivWithinAt_sphericalAvg_zero hg hc)
  rw [funext (sphericalAvg_exp_mul c g x₀)]
  convert h using 1
  simp

end ForMathlib

namespace QM.Schrodinger.Kato

open ForMathlib

variable {N K : ℕ}

/-! ### Moving one electron -/

/-- The configuration `x` with electron `i` moved to `y`. -/
noncomputable def setPos (i : Fin N) (y : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3)) :
    Space (N * 3) :=
  x + ∑ α, (y α - coord i α x) • Space.basis (idx i α)

lemma coord_setPos (i : Fin N) (y : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3)) (j : Fin N)
    (β : Fin 3) : coord j β (setPos i y x) = if j = i then y β else coord j β x := by
  simp only [coord, setPos, inner_add_right, inner_sum, inner_smul_right, inner_basis_idx]
  by_cases h : j = i
  · subst h
    simp only [true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  · simp [h]

@[simp] lemma pos_setPos_self (i : Fin N) (y : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3)) :
    pos i (setPos i y x) = y := by
  ext β; simp [pos, coord_setPos]

lemma pos_setPos_of_ne {i j : Fin N} (h : j ≠ i) (y : EuclideanSpace ℝ (Fin 3))
    (x : Space (N * 3)) : pos j (setPos i y x) = pos j x := by
  ext β; simp [pos, coord_setPos, h]

lemma pos_setPos (i : Fin N) (y : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3)) (j : Fin N) :
    pos j (setPos i y x) = if j = i then y else pos j x := by
  split_ifs with h
  · subst h; exact pos_setPos_self _ _ _
  · exact pos_setPos_of_ne h _ _

lemma setPos_pos_self (i : Fin N) (x : Space (N * 3)) : setPos i (pos i x) x = x := by
  simp [setPos, pos, coord]

lemma contDiff_setPos (i : Fin N) (x : Space (N * 3)) :
    ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin 3) => setPos i y x := by
  unfold setPos; fun_prop

lemma contDiff_pos (i : Fin N) : ContDiff ℝ ⊤ (pos (N := N) i) := by
  unfold pos coord; fun_prop

/-! ### The Jastrow factor -/

/-- Pairs `i < j` of electrons. -/
abbrev ElecPair (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- **Jastrow factor** (blueprint `def:jastrow`):
`F(x) = -Σ_{i,k} Z_k |x_i - R_k| + ½ Σ_{i<j} |x_i - x_j|`. -/
noncomputable def jastrow (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    (x : Space (N * 3)) : ℝ :=
  -(∑ i, ∑ k, Z k * ‖pos i x - R k‖) + (1 / 2) * ∑ p : ElecPair N, ‖pos p.1.1 x - pos p.1.2 x‖

lemma continuous_normPos_sub (j : Fin N) (v : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun x : Space (N * 3) => ‖pos j x - v‖ :=
  ((contDiff_pos j).continuous.sub continuous_const).norm

lemma continuous_normPos_pair (a b : Fin N) :
    Continuous fun x : Space (N * 3) => ‖pos a x - pos b x‖ :=
  ((contDiff_pos a).continuous.sub (contDiff_pos b).continuous).norm

lemma differentiableAt_normPos_sub {j : Fin N} {v : EuclideanSpace ℝ (Fin 3)} {X : Space (N * 3)}
    (h : pos j X ≠ v) : DifferentiableAt ℝ (fun x : Space (N * 3) => ‖pos j x - v‖) X :=
  DifferentiableAt.norm ℝ
    ((((contDiff_pos j).differentiable (by simp)).differentiableAt).sub_const v)
    (sub_ne_zero.mpr h)

lemma differentiableAt_normPos_pair {a b : Fin N} {X : Space (N * 3)} (h : pos a X ≠ pos b X) :
    DifferentiableAt ℝ (fun x : Space (N * 3) => ‖pos a x - pos b x‖) X :=
  DifferentiableAt.norm ℝ
    ((((contDiff_pos a).differentiable (by simp)).differentiableAt).sub
      (((contDiff_pos b).differentiable (by simp)).differentiableAt))
    (sub_ne_zero.mpr h)

/-- `Σ_q f q = f q₀ + Σ_q (if q = q₀ then 0 else f q)`. -/
lemma sum_eq_add_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (q₀ : ι) :
    ∑ q, f q = f q₀ + ∑ q, (if q = q₀ then 0 else f q) := by
  have : ∀ q, (if q = q₀ then (0 : ℝ) else f q) = f q - if q₀ = q then f q else 0 := fun q => by
    by_cases h : q = q₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-! ### Kato's cusp conditions from the factorisation -/

/-- The generic cusp argument: along a differentiable map `m` with `m a = X`, if the Jastrow-type
exponent splits as `c |y - a| + J_r(m y)` with `J_r` continuous and differentiable at `X`, and
`φ` is
differentiable at `X` and continuous near `X`, then the spherical average of
`ψ ∘ m = e^{J ∘ m} (φ ∘ m)` about `a` has right derivative `c ψ(X)` at `0`. -/
theorem cusp_of_split {m : EuclideanSpace ℝ (Fin 3) → Space (N * 3)}
    {a : EuclideanSpace ℝ (Fin 3)} {X : Space (N * 3)} (hm : Differentiable ℝ m) (hma : m a = X)
    {J Jr φ : Space (N * 3) → ℝ} {c : ℝ} (hJ : ∀ y, J (m y) = c * ‖y - a‖ + Jr (m y))
    (hJr : DifferentiableAt ℝ Jr X) (hJrc : Continuous Jr) (hφ : DifferentiableAt ℝ φ X)
    (hφc : ∀ᶠ x in 𝓝 X, ContinuousAt φ x) :
    HasDerivWithinAt (sphericalAvg (fun y => exp (J (m y)) * φ (m y)) a)
      (c * (exp (J X) * φ X)) (Ici 0) 0 := by
  have hfun : (fun y => exp (J (m y)) * φ (m y)) =
      fun y => exp (c * ‖y - a‖) * (exp (Jr (m y)) * φ (m y)) := by
    funext y; rw [hJ, exp_add]; ring
  have hJX : J X = Jr X := by rw [← hma, hJ, sub_self, norm_zero, mul_zero, zero_add]
  rw [hfun, hJX]
  have hma' : DifferentiableAt ℝ m a := hm a
  have hg : DifferentiableAt ℝ (fun y => exp (Jr (m y)) * φ (m y)) a := by
    rw [← hma] at hJr hφ
    exact ((hJr.comp a hma').exp).mul (hφ.comp a hma')
  have hmt : Tendsto m (𝓝 a) (𝓝 X) := hma ▸ hm.continuous.tendsto a
  have hc : ∀ᶠ y in 𝓝[≠] a, ContinuousAt (fun y => exp (Jr (m y)) * φ (m y)) y := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hmt.eventually hφc] with y hy
    exact (ContinuousAt.comp (g := Real.exp) Real.continuous_exp.continuousAt
      (hJrc.comp hm.continuous).continuousAt).mul
      (ContinuousAt.comp (g := φ) hy hm.continuous.continuousAt)
  have := hasDerivWithinAt_sphericalAvg_exp_mul c hg hc
  simpa [hma] using this

/-- The Jastrow factor without the electron–nucleus term `(i, k)`. -/
noncomputable def jastrowRestN (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    (i : Fin N) (k : Fin K) (x : Space (N * 3)) : ℝ :=
  -(∑ q : Fin N × Fin K, if q = (i, k) then 0 else Z q.2 * ‖pos q.1 x - R q.2‖) +
    (1 / 2) * ∑ p : ElecPair N, ‖pos p.1.1 x - pos p.1.2 x‖

lemma jastrow_eq_restN (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) (i : Fin N)
    (k : Fin K) (x : Space (N * 3)) :
    jastrow R Z x = -Z k * ‖pos i x - R k‖ + jastrowRestN R Z i k x := by
  unfold jastrow jastrowRestN
  rw [← Fintype.sum_prod_type' (fun j k' => Z k' * ‖pos j x - R k'‖),
    sum_eq_add_sum_ite (fun q : Fin N × Fin K => Z q.2 * ‖pos q.1 x - R q.2‖) (i, k)]
  ring

/-- **Kato's nuclear cusp** (blueprint `thm:kato-cusp-factor` (1)). Let `X` be a configuration with
electron `i` at nucleus `k` and no other coalescence, and let `ψ = e^F φ` with `F` the Jastrow
factor and `φ` differentiable at `X` and continuous near `X`. Averaging `ψ` over electron `i` on
the sphere of radius `r` about `R_k`, the others fixed, gives right derivative `-Z_k ψ(X)` at
`0`. -/
theorem kato_nuclear_cusp (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {φ : Space (N * 3) → ℝ} {X : Space (N * 3)} {i : Fin N} {k : Fin K} (hik : pos i X = R k)
    (hN : ∀ j k', (j, k') ≠ (i, k) → pos j X ≠ R k')
    (hE : ∀ p : ElecPair N, pos p.1.1 X ≠ pos p.1.2 X)
    (hφ : DifferentiableAt ℝ φ X) (hφc : ∀ᶠ x in 𝓝 X, ContinuousAt φ x) :
    HasDerivWithinAt
      (sphericalAvg (fun y => exp (jastrow R Z (setPos i y X)) * φ (setPos i y X)) (R k))
      (-Z k * (exp (jastrow R Z X) * φ X)) (Ici 0) 0 := by
  refine cusp_of_split (m := fun y => setPos i y X)
    ((contDiff_setPos i X).differentiable (by simp)) (by rw [← hik, setPos_pos_self])
    (Jr := jastrowRestN R Z i k) (fun y => by rw [jastrow_eq_restN R Z i k, pos_setPos_self])
    ?_ ?_ hφ hφc
  · unfold jastrowRestN
    refine (DifferentiableAt.neg ?_).add ((DifferentiableAt.fun_sum fun p _ =>
      differentiableAt_normPos_pair (hE p)).const_mul _)
    refine DifferentiableAt.fun_sum fun q _ => ?_
    by_cases hq : q = (i, k)
    · simp only [hq, ↓reduceIte]; exact differentiableAt_const _
    · simp only [hq, ↓reduceIte]
      exact (differentiableAt_normPos_sub (hN q.1 q.2 hq)).const_mul _
  · unfold jastrowRestN
    refine (continuous_finsetSum _ fun q _ => ?_).neg.add
      ((continuous_finsetSum _ fun p _ => continuous_normPos_pair _ _).const_mul _)
    by_cases hq : q = (i, k)
    · simp only [hq, ↓reduceIte]; exact continuous_const
    · simp only [hq, ↓reduceIte]; exact (continuous_normPos_sub _ _).const_mul _

/-- Move electrons `i` and `j` to `c ± s/2`, with `c` their midpoint in `x`; then
`x_i - x_j = s` and the midpoint is unchanged. -/
noncomputable def pairPos (i j : Fin N) (s : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3)) :
    Space (N * 3) :=
  setPos j ((1 / 2 : ℝ) • (pos i x + pos j x) - (1 / 2 : ℝ) • s)
    (setPos i ((1 / 2 : ℝ) • (pos i x + pos j x) + (1 / 2 : ℝ) • s) x)

lemma pos_pairPos (i j : Fin N) (s : EuclideanSpace ℝ (Fin 3)) (x : Space (N * 3))
    (l : Fin N) : pos l (pairPos i j s x) =
      if l = j then (1 / 2 : ℝ) • (pos i x + pos j x) - (1 / 2 : ℝ) • s
      else if l = i then (1 / 2 : ℝ) • (pos i x + pos j x) + (1 / 2 : ℝ) • s
      else pos l x := by
  unfold pairPos
  rw [pos_setPos, pos_setPos]

lemma pos_pairPos_sub {i j : Fin N} (hij : i ≠ j) (s : EuclideanSpace ℝ (Fin 3))
    (x : Space (N * 3)) : pos i (pairPos i j s x) - pos j (pairPos i j s x) = s := by
  simp only [pos_pairPos, hij, ↓reduceIte]
  module

lemma pairPos_zero {i j : Fin N} {x : Space (N * 3)} (h : pos i x = pos j x) :
    pairPos i j 0 x = x := by
  unfold pairPos
  have hc : (1 / 2 : ℝ) • (pos i x + pos j x) = pos i x := by rw [← h]; module
  rw [smul_zero, add_zero, sub_zero, hc, setPos_pos_self, h, setPos_pos_self]

lemma contDiff_pairPos (i j : Fin N) (x : Space (N * 3)) :
    ContDiff ℝ ⊤ fun s : EuclideanSpace ℝ (Fin 3) => pairPos i j s x := by
  unfold pairPos setPos coord; fun_prop

/-- The Jastrow factor without the electron–electron term `p₀`. -/
noncomputable def jastrowRestE (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    (p₀ : ElecPair N) (x : Space (N * 3)) : ℝ :=
  -(∑ i, ∑ k, Z k * ‖pos i x - R k‖) +
    (1 / 2) * ∑ p : ElecPair N, if p = p₀ then 0 else ‖pos p.1.1 x - pos p.1.2 x‖

lemma jastrow_eq_restE (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) (p₀ : ElecPair N)
    (x : Space (N * 3)) :
    jastrow R Z x = (1 / 2) * ‖pos p₀.1.1 x - pos p₀.1.2 x‖ + jastrowRestE R Z p₀ x := by
  unfold jastrow jastrowRestE
  rw [sum_eq_add_sum_ite (fun p : ElecPair N => ‖pos p.1.1 x - pos p.1.2 x‖) p₀]
  ring

/-- **Kato's electron–electron cusp** (blueprint `thm:kato-cusp-factor` (2)). Let `X` be a
configuration with electrons `i < j` coinciding and no other coalescence, and let `ψ = e^F φ` with
`F` the Jastrow factor and `φ` differentiable at `X` and continuous near `X`. Averaging `ψ` over
`x_i - x_j` on the sphere of radius `r` about `0`, with the midpoint and the other electrons fixed,
gives right derivative `½ ψ(X)` at `0`. -/
theorem kato_electron_cusp (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {φ : Space (N * 3) → ℝ} {X : Space (N * 3)} (p₀ : ElecPair N)
    (hX : pos p₀.1.1 X = pos p₀.1.2 X) (hN : ∀ l k, pos l X ≠ R k)
    (hE : ∀ p : ElecPair N, p ≠ p₀ → pos p.1.1 X ≠ pos p.1.2 X)
    (hφ : DifferentiableAt ℝ φ X) (hφc : ∀ᶠ x in 𝓝 X, ContinuousAt φ x) :
    HasDerivWithinAt
      (sphericalAvg (fun s => exp (jastrow R Z (pairPos p₀.1.1 p₀.1.2 s X)) *
        φ (pairPos p₀.1.1 p₀.1.2 s X)) 0)
      ((1 / 2) * (exp (jastrow R Z X) * φ X)) (Ici 0) 0 := by
  have hij : p₀.1.1 ≠ p₀.1.2 := p₀.2.ne
  refine cusp_of_split (m := fun s => pairPos p₀.1.1 p₀.1.2 s X)
    ((contDiff_pairPos _ _ X).differentiable (by simp)) (pairPos_zero hX)
    (Jr := jastrowRestE R Z p₀)
    (fun s => by rw [jastrow_eq_restE R Z p₀, pos_pairPos_sub hij, sub_zero]) ?_ ?_ hφ hφc
  · have hS : DifferentiableAt ℝ (fun x => ∑ l, ∑ k, Z k * ‖pos l x - R k‖) X :=
      DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_sum fun k _ =>
        (differentiableAt_normPos_sub (hN l k)).const_mul _
    have hP : DifferentiableAt ℝ (fun x : Space (N * 3) => ∑ p : ElecPair N,
        if p = p₀ then 0 else ‖pos p.1.1 x - pos p.1.2 x‖) X := by
      refine DifferentiableAt.fun_sum fun p _ => ?_
      by_cases hp : p = p₀
      · simp only [hp, ↓reduceIte]; exact differentiableAt_const _
      · simp only [hp, ↓reduceIte]; exact differentiableAt_normPos_pair (hE p hp)
    exact hS.neg.add (hP.const_mul _)
  · unfold jastrowRestE
    refine (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
      (continuous_normPos_sub _ _).const_mul _).neg.add
      ((continuous_finsetSum _ fun p _ => ?_).const_mul _)
    by_cases hp : p = p₀
    · simp only [hp, ↓reduceIte]; exact continuous_const
    · simp only [hp, ↓reduceIte]; exact continuous_normPos_pair _ _

/-! ### The Jastrow factor inverts the Coulomb potential -/

open Laplacian InnerProductSpace

/-- `pos j` as a continuous linear map. -/
noncomputable def posCLM (j : Fin N) : Space (N * 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := pos j
      map_add' := fun x y => by ext α; simp [pos, coord]
      map_smul' := fun c x => by ext α; simp [pos, coord] }

@[simp] lemma posCLM_apply (j : Fin N) (x : Space (N * 3)) : posCLM j x = pos j x := rfl

/-- `Σ_α w_α e_{jα}`, the adjoint of `pos j` applied to `w`. -/
noncomputable def posAdj (j : Fin N) (w : EuclideanSpace ℝ (Fin 3)) : Space (N * 3) :=
  ∑ α, w α • Space.basis (idx j α)

lemma inner_posAdj (a b : Fin N) (w v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (posAdj a w) (posAdj b v) = if a = b then inner ℝ w v else 0 := by
  simp only [posAdj, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_basis_idx,
    RCLike.conj_to_real]
  by_cases h : a = b
  · subst h
    simp only [true_and, mul_ite, mul_one, mul_zero, ↓reduceIte, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [Finset.sum_ite_eq', mul_comm]
  · simp [h]

lemma adjoint_posCLM (j : Fin N) (w : EuclideanSpace ℝ (Fin 3)) :
    ContinuousLinearMap.adjoint (posCLM j) w = posAdj j w := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, posAdj, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [inner_smul_left, pos, coord, mul_comm]

lemma laplacian_normPos_sub {j : Fin N} {v : EuclideanSpace ℝ (Fin 3)} {x : Space (N * 3)}
    (hx : pos j x ≠ v) :
    (Δ (fun y : Space (N * 3) => ‖pos j y - v‖) : Space (N * 3) → ℝ) x =
      2 / ‖pos j x - v‖ := by
  have h := ForMathlib.laplacian_norm_clm_sub (posCLM j) (lam := 1) (fun w => by
    rw [adjoint_posCLM, ← real_inner_self_eq_norm_sq, inner_posAdj]
    simp) v hx
  simp only [posCLM_apply, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h]; norm_num

lemma laplacian_normPos_pair {a b : Fin N} (hab : a ≠ b) {x : Space (N * 3)}
    (hx : pos a x ≠ pos b x) :
    (Δ (fun y : Space (N * 3) => ‖pos a y - pos b y‖) : Space (N * 3) → ℝ) x =
      4 / ‖pos a x - pos b x‖ := by
  have h := ForMathlib.laplacian_norm_clm_sub (posCLM a - posCLM b) (lam := 2) (fun w => by
    have hn : ∀ c : Fin N, ‖posAdj c w‖ ^ 2 = ‖w‖ ^ 2 := fun c => by
      rw [← real_inner_self_eq_norm_sq, inner_posAdj]; simp
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, adjoint_posCLM, adjoint_posCLM,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_posAdj, hab, Ne.symm hab, ↓reduceIte,
      real_inner_self_eq_norm_sq]
    rw [hn, hn]; ring) 0 (by simpa [sub_eq_zero] using hx)
  simp only [FunLike.coe_sub, Pi.sub_apply, posCLM_apply, sub_zero,
    finrank_euclideanSpace,
    Fintype.card_fin] at h
  rw [h]; norm_num

lemma contDiffAt_normPos_sub {j : Fin N} {v : EuclideanSpace ℝ (Fin 3)} {x : Space (N * 3)}
    (hx : pos j x ≠ v) : ContDiffAt ℝ 2 (fun y : Space (N * 3) => ‖pos j y - v‖) x :=
  (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
    (((contDiff_pos j).of_le le_top).sub contDiff_const).contDiffAt

lemma contDiffAt_normPos_pair {a b : Fin N} {x : Space (N * 3)} (hx : pos a x ≠ pos b x) :
    ContDiffAt ℝ 2 (fun y : Space (N * 3) => ‖pos a y - pos b y‖) x :=
  (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x
    (((contDiff_pos a).of_le le_top).sub ((contDiff_pos b).of_le le_top)).contDiffAt

/-- The nuclear and electronic parts of the Jastrow factor. -/
noncomputable def jastrowN (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    (x : Space (N * 3)) : ℝ := ∑ i, ∑ k, Z k * ‖pos i x - R k‖

noncomputable def jastrowE (x : Space (N * 3)) : ℝ :=
  ∑ p : ElecPair N, ‖pos p.1.1 x - pos p.1.2 x‖

lemma jastrow_eq_N_E (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ) :
    jastrow R Z = (fun x => (-1) * jastrowN R Z x) + fun x => (1 / 2) * jastrowE (N := N) x := by
  funext x; simp [jastrow, jastrowN, jastrowE]

lemma contDiffAt_jastrowN (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {x : Space (N * 3)} (hN : ∀ j k, pos j x ≠ R k) : ContDiffAt ℝ 2 (jastrowN R Z) x :=
  ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
    contDiffAt_const.mul (contDiffAt_normPos_sub (hN j k))

lemma contDiffAt_jastrowE {x : Space (N * 3)} (hE : ∀ p : ElecPair N, pos p.1.1 x ≠ pos p.1.2 x) :
    ContDiffAt ℝ 2 (jastrowE (N := N)) x :=
  ContDiffAt.sum fun p _ => contDiffAt_normPos_pair (hE p)

/-- The Jastrow factor is smooth (of class `C²`) away from the coalescence set. -/
lemma contDiffAt_jastrow (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {x : Space (N * 3)} (hN : ∀ j k, pos j x ≠ R k)
    (hE : ∀ p : ElecPair N, pos p.1.1 x ≠ pos p.1.2 x) : ContDiffAt ℝ 2 (jastrow R Z) x := by
  rw [jastrow_eq_N_E]
  exact (contDiffAt_const.mul (contDiffAt_jastrowN R Z hN)).add
    (contDiffAt_const.mul (contDiffAt_jastrowE hE))

/-- `‖x_j‖ ≤ ‖x‖`: the position of one electron is a coordinate projection (Bessel). -/
lemma norm_pos_le (j : Fin N) (z : Space (N * 3)) : ‖pos j z‖ ≤ ‖z‖ := by
  have hon : Orthonormal ℝ fun α : Fin 3 => Space.basis (idx j α) :=
    Space.basis.orthonormal.comp _ (idx_injective j)
  have h := hon.sum_inner_products_le (x := z) (s := Finset.univ)
  have : ‖pos j z‖ ^ 2 = ∑ α, ‖inner ℝ (Space.basis (idx j α)) z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [← this] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma pos_sub (j : Fin N) (x y : Space (N * 3)) : pos j x - pos j y = pos j (x - y) := by
  rw [← posCLM_apply, ← posCLM_apply, ← posCLM_apply, map_sub]

/-- **The gradient of the Jastrow factor is bounded** (blueprint `lem:jastrow-laplacian`):
`F` is Lipschitz, so `‖∇F‖ ≤ Σ_{i,k} |Z_k| + #{i<j}` everywhere. -/
theorem norm_gradient_jastrow_le (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    (x : Space (N * 3)) :
    ‖gradient (jastrow R Z) x‖ ≤
      (∑ _i : Fin N, ∑ k, |Z k|) + (Fintype.card (ElecPair N) : ℝ) := by
  set C := (∑ _i : Fin N, ∑ k, |Z k|) + (Fintype.card (ElecPair N) : ℝ)
  have hC : 0 ≤ C := by positivity
  have hlip : ∀ y, ‖jastrow R Z y - jastrow R Z x‖ ≤ C * ‖y - x‖ := by
    intro y
    have hN : ∀ i k, |Z k * ‖pos i y - R k‖ - Z k * ‖pos i x - R k‖| ≤ |Z k| * ‖y - x‖ :=
      fun i k => by
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [sub_sub_sub_cancel_right, pos_sub]; exact norm_pos_le _ _
    have hE : ∀ p : ElecPair N, |‖pos p.1.1 y - pos p.1.2 y‖ - ‖pos p.1.1 x - pos p.1.2 x‖| ≤
        2 * ‖y - x‖ := fun p => by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show pos p.1.1 y - pos p.1.2 y - (pos p.1.1 x - pos p.1.2 x) =
        (pos p.1.1 y - pos p.1.1 x) - (pos p.1.2 y - pos p.1.2 x) by abel, pos_sub, pos_sub]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_pos_le p.1.1 (y - x), norm_pos_le p.1.2 (y - x)]
    rw [Real.norm_eq_abs]
    have heq : jastrow R Z y - jastrow R Z x =
        -(∑ i, ∑ k, (Z k * ‖pos i y - R k‖ - Z k * ‖pos i x - R k‖)) +
          (1 / 2) * ∑ p : ElecPair N,
            (‖pos p.1.1 y - pos p.1.2 y‖ - ‖pos p.1.1 x - pos p.1.2 x‖) := by
      simp only [jastrow, Finset.sum_sub_distrib]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |∑ i, ∑ k, (Z k * ‖pos i y - R k‖ - Z k * ‖pos i x - R k‖)| ≤
        (∑ _i : Fin N, ∑ k, |Z k|) * ‖y - x‖ := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hN i k)
    have h2 : |∑ p : ElecPair N,
        (‖pos p.1.1 y - pos p.1.2 y‖ - ‖pos p.1.1 x - pos p.1.2 x‖)| ≤
        (Fintype.card (ElecPair N) : ℝ) * (2 * ‖y - x‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun p _ => hE p).trans ?_
      simp
    nlinarith [norm_nonneg (y - x)]
  have h := norm_fderiv_le_of_lip' (𝕜 := ℝ) hC (Eventually.of_forall hlip)
  simpa [gradient] using h

/-- **The Jastrow factor inverts the Coulomb potential** (blueprint `lem:jastrow-laplacian`):
away from the coalescence set, `½ ΔF = V`, with `V` the molecular potential
(`c_{ik} = -Z_k`, `c_{ij} = 1`). -/
theorem laplacian_jastrow (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {x : Space (N * 3)} (hN : ∀ j k, pos j x ≠ R k)
    (hE : ∀ p : ElecPair N, pos p.1.1 x ≠ pos p.1.2 x) :
    (1 / 2) * (Δ (jastrow R Z) : Space (N * 3) → ℝ) x =
      molecularPotential R (fun _ k => -Z k) (fun _ _ => 1) x := by
  have h1 := contDiffAt_const (c := (-1 : ℝ)) |>.mul (contDiffAt_jastrowN R Z hN)
  have h2 := contDiffAt_const (c := (1 / 2 : ℝ)) |>.mul (contDiffAt_jastrowE hE)
  rw [jastrow_eq_N_E, h1.laplacian_add h2,
    ForMathlib.laplacian_const_mul _ (contDiffAt_jastrowN R Z hN),
    ForMathlib.laplacian_const_mul _ (contDiffAt_jastrowE hE)]
  have hΔN : (Δ (jastrowN R Z) : Space (N * 3) → ℝ) x =
      ∑ j, ∑ k, Z k * (2 / ‖pos j x - R k‖) := by
    unfold jastrowN
    rw [ForMathlib.laplacian_finset_sum _ fun j _ => ContDiffAt.sum fun k _ =>
      contDiffAt_const.mul (contDiffAt_normPos_sub (hN j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ForMathlib.laplacian_finset_sum _ fun k _ =>
      contDiffAt_const.mul (contDiffAt_normPos_sub (hN j k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ForMathlib.laplacian_const_mul _ (contDiffAt_normPos_sub (hN j k)),
      laplacian_normPos_sub (hN j k)]
  have hΔE : (Δ (jastrowE (N := N)) : Space (N * 3) → ℝ) x =
      ∑ p : ElecPair N, 4 / ‖pos p.1.1 x - pos p.1.2 x‖ := by
    unfold jastrowE
    rw [ForMathlib.laplacian_finset_sum _ fun p _ => contDiffAt_normPos_pair (hE p)]
    exact Finset.sum_congr rfl fun p _ => laplacian_normPos_pair p.2.ne (hE p)
  rw [hΔN, hΔE, molecularPotential, mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    ring

/-- **The factor `e^F` removes the Coulomb singularity** (blueprint `thm:jastrow-gauge`). Away
from the coalescence set, for `φ` of class `C²` at `x` and `ψ = e^F φ`,
`-½Δψ + Vψ = Eψ` at `x` iff `-½Δφ - ⟪∇F, ∇φ⟫ - ½‖∇F‖² φ = Eφ` at `x`. -/
theorem jastrow_gauge (R : Fin K → EuclideanSpace ℝ (Fin 3)) (Z : Fin K → ℝ)
    {φ : Space (N * 3) → ℝ} {x : Space (N * 3)} (hN : ∀ j k, pos j x ≠ R k)
    (hE : ∀ p : ElecPair N, pos p.1.1 x ≠ pos p.1.2 x) (hφ : ContDiffAt ℝ 2 φ x) (E : ℝ) :
    (-(1 / 2) * (Δ (fun y => exp (jastrow R Z y) * φ y) : Space (N * 3) → ℝ) x +
        molecularPotential R (fun _ k => -Z k) (fun _ _ => 1) x * (exp (jastrow R Z x) * φ x) =
        E * (exp (jastrow R Z x) * φ x)) ↔
      (-(1 / 2) * (Δ φ : Space (N * 3) → ℝ) x -
        inner ℝ (gradient (jastrow R Z) x) (gradient φ x) -
        (1 / 2) * ‖gradient (jastrow R Z) x‖ ^ 2 * φ x = E * φ x) := by
  have hF := contDiffAt_jastrow R Z hN hE
  have hexp : ContDiffAt ℝ 2 (fun y => exp (jastrow R Z y)) x :=
    Real.contDiff_exp.contDiffAt.comp x hF
  have hgrad : gradient (fun y => exp (jastrow R Z y)) x =
      exp (jastrow R Z x) • gradient (jastrow R Z) x := by
    simp only [gradient]
    rw [((hF.differentiableAt (by norm_num)).hasFDerivAt.exp).fderiv, map_smul]
  rw [ForMathlib.laplacian_mul hexp hφ, ForMathlib.laplacian_exp_comp hF, hgrad,
    inner_smul_left, ← laplacian_jastrow R Z hN hE, conj_trivial]
  have he : exp (jastrow R Z x) ≠ 0 := (exp_pos _).ne'
  constructor
  · intro h
    apply mul_left_cancel₀ he
    linear_combination h
  · intro h
    linear_combination exp (jastrow R Z x) * h

end QM.Schrodinger.Kato
