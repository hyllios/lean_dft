/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TDDFT.RingInputDifference
import DFT.Continuum.Torus.TDDFT.RingDriveContinuity

/-!
# Regularity of the initial vector potential on a ring

Dividing the difference of the initial paramagnetic and physical currents by
twice the positive density preserves H². This gives the spatial regularity needed
for the initial change of gauge.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex ForMathlib UnitAddTorus Set MeasureTheory

private theorem conv_summable {v g : Fn 1} (hv : Summable v) (hg : MemL2 g) (k : Mom 1) :
    Summable (fun l => v (k-l) * g l) :=
  ((Equiv.subLeft k).summable_iff.mpr (summable_mul_sub hv hg k)).congr
    fun l => by simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]

/-- The Fourier product rule when the multiplier and its derivative have
absolutely convergent series. -/
theorem dx_product_of_summable {n g : Fn 1} (ns : Summable n) (ds : Summable (dx n))
    (hg : MemHs 1 g) : dx (product n g) = product (dx n) g + product n (dx g) := by
  funext k
  rw [Pi.add_apply, product, product, ← (conv_summable ds hg.memL2 k).tsum_add
    (conv_summable ns (dx_bound 0 hg).1.memL2 k)]
  change derivativeSymbol k * (∑' l, n (k-l)*g l) = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro l
  simp only [dx, derivativeSymbol, Pi.sub_apply, Int.cast_sub]
  ring

/-- The distributional product rule for a smooth density multiplier and an H¹ field. -/
theorem dx_product {n g : Fn 1} (hn : MemHs 4 n) (hg : MemHs 1 g) :
    dx (product n g) = product (dx n) g + product n (dx g) :=
  dx_product_of_summable (summable_of_memHs_two (by decide) (memHs_mono (by decide) hn))
    (summable_of_memHs_two (by decide) (memHs_mono (by decide) (dx_bound 3 hn).1)) hg

/-- An H¹ derivative and an L² function give H². -/
theorem memHs_two_of_dx {g : Fn 1} (hg : MemL2 g) (hd : MemHs 1 (dx g)) : MemHs 2 g := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (add_nonneg zero_le_one (sq_nonneg _))
    (sq_nonneg _)) (fun k => ?_) (hg.add hd)
  have sym : ‖derivativeSymbol k‖^2 = kSq k := by
    simp [derivativeSymbol, kSq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast, mul_pow, sq_abs]
  simp only [dx, norm_mul, mul_pow, sym, pow_one]
  nlinarith only [mul_nonneg (kSq_nonneg k) (sq_nonneg ‖g k‖)]

/-- Division by a positive H⁴ density preserves two derivatives. -/
theorem divideForce_h2 {n F : Fn 1} {c : ℝ} (hc : 0 < c)
    (hp : ∀ x, c ≤ (pointValue n x).re) (hn : MemHs 4 n) (hF : MemHs 2 F) :
    MemHs 2 (divideForce n F) := by
  let g := divideForce n F
  obtain ⟨_, _, divide⟩ := drive_bound hc (nx_normHsSq_nonneg 4 n)
  obtain ⟨hg, _, eqn, _⟩ := divide n F hn le_rfl hp (memHs_mono (by decide) hF)
  have hx := (dx_bound 1 hF).1
  have dn := memHs_mono (by decide : 1 ≤ 3) (dx_bound 3 hn).1
  have prod := (product_bound.choose_spec.2 _ _ dn hg).1
  let R := dx F - product (dx n) g
  obtain ⟨hR, _, er, _⟩ := divide n R hn le_rfl hp (hx.sub prod)
  have law := dx_product hn hg
  rw [eqn] at law
  have matchDx : product n (dx g) = R := by
    dsimp only [R]
    rw [law]
    abel
  have same := product_injective (summable_of_memHs_two (by decide) (memHs_mono (by decide) hn))
    hc hp (dx_bound 0 hg).1.memL2 hR.memL2 (matchDx.trans er.symm)
  exact memHs_two_of_dx hg.memL2 (same ▸ hR)

/-- The initial vector potential obtained from the physical current is real and belongs to H². -/
theorem initial_potential_h2 {N : ℕ} [NeZero N] {ψ : Wf N 1} {n J : Fn 1} {c : ℝ}
    (hc : 0 < c) (hp : ∀ x, c ≤ (pointValue n x).re) (hn : MemHs 4 n) (rn : IsReal n)
    (hJ : MemHs 3 J) (rJ : IsReal J) (hψ : MemH12 ψ) :
    let F := (1/2 : ℝ) • (paramagnetic ψ - J)
    let A := divideForce n F
    MemHs 2 A ∧ IsReal A ∧ product n A = F := by
  intro F A
  have hf : MemHs 2 F := ((paramagnetic_memHs hψ).sub (memHs_mono (by decide) hJ)).smul _
  have rf : IsReal F := by
    intro k
    have diff := ((paramagnetic_real ψ).sub rJ) k
    simp only [F, Pi.smul_apply, Complex.real_smul, diff, map_mul, Complex.conj_ofReal]
  have spec := divideForce_spec (summable_of_memHs_two (by decide) (memHs_mono (by decide) hn))
    (memHs_mono (by decide : 1 ≤ 2) hf) hc hp
  exact ⟨divideForce_h2 hc hp hn hf, spec.2.2.2 rn rf, spec.2.1⟩

/-- The original position-space initial state and prescribed current determine exactly
one initial field. This field is real, belongs to H², and realizes the measured current. -/
theorem Data.initial_field {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
    {J n n' n'' : ℝ → Field} {T c : ℝ} (hd : Data fermionic ψ₀ J n n' n'' T c) :
    ∃ A : Field, MemHs 2 (mFourierCoeff A) ∧ IsReal (mFourierCoeff A) ∧
      HasCurrent ψ₀ A (J 0) ∧ ∀ B : Field, HasCurrent ψ₀ B (J 0) → B = A := by
  let ρ := mFourierCoeff (n 0)
  let j := mFourierCoeff (J 0)
  let φ := toWf ψ₀
  have ht : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hd.T_pos.le⟩
  obtain ⟨v, _, _, B, _, reg⟩ := hd.uniform_inputs
  let u := Inputs.mk ρ j (mFourierCoeff (v 0))
  have hi : u.translate 0 = u := by
    have z (g : Fn 1) : translateField 0 g = g := by ext k; simp [translateField, translationPhase]
    cases u
    simp [Inputs.translate, z]
  have hu : u.Regular c B := hi ▸ reg 0 ht 0
  have hm : MemH12 φ := (memH12Pos_iff φ (memL2N_toWf ψ₀)).mp (by
    rw [wfToL2_toWf']; exact hd.mem_H12)
  let f := (1/2 : ℝ) • (paramagnetic φ - j)
  let b := divideForce ρ f
  have ⟨hb, rb, prod⟩ := initial_potential_h2 hd.c_pos hu.floor hu.n_hs hu.n_real
    hu.j_hs hu.j_real hm
  let A := fnToL2 b hb.memL2
  have coeff : mFourierCoeff A = b := funext (mFourierCoeff_fnToL2 b hb.memL2)
  have hs := summable_of_memHs_two (by decide : 1 ≤ 3) (memHs_two_of_memHs_four hu.n_hs)
  let R := contOfCoeff ρ hs
  have re : ⇑(n 0) =ᵐ[torusMeasure (Fin 1)] R := by
    have e : n 0 = ContinuousMap.toLp 2 (torusMeasure (Fin 1)) ℂ R :=
      (fnToL2_mFourierCoeff (n 0) hu.n_hs.memL2).symm.trans (fnToL2_eq_toLp ρ hs hu.n_hs.memL2)
    exact (Filter.EventuallyEq.of_eq (congrArg (fun z : Field => (z : _ → ℂ)) e)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin 1)) (𝕜 := ℂ) R)
  have grad (a : Fin 1) := hd.mem_H2 (Pi.single (0, a) 1) (by simp)
  choose g hg using grad
  let jp x : ℂ := (currentFn ψ₀ (fun a => g a) 0 x : ℝ)
  have jpCo k : mFourierCoeff jp k = paramagnetic φ k := by
    have e := paramagnetic_position (memL2N_toWf ψ₀) g (by rwa [wfToL2_toWf']) k
    simpa only [wfToL2_toWf'] using e
  have jint : Integrable jp (torusMeasure (Fin 1)) := (integrable_currentFn ψ₀ g 0).ofReal
  have law : (fun x => R x * A x) =ᵐ[torusMeasure (Fin 1)]
      fun x => (1/2 : ℂ) * (jp x-J 0 x) := by
    apply ae_eq_of_mFourierCoeff_eq (integrable_cont_mul R (integrable_torusL2 A))
      ((jint.sub (integrable_torusL2 (J 0))).const_mul _)
    intro k
    rw [mFourierCoeff_const_mul']
    change _ = _ * mFourierCoeff (jp - ⇑(J 0)) k
    rw [mFourierCoeff_sub jint (integrable_torusL2 (J 0)), jpCo]
    change mFourierCoeff (fun x => contOfCoeff ρ hs x * fnToL2 b hb.memL2 x) k = _
    rw [← product_position hs hb.memL2, prod]
    simp [Complex.real_smul, u, j]
  have cur : HasCurrent ψ₀ A (J 0) := by
    refine ⟨g 0, hg 0, ?_⟩
    filter_upwards [law, re, hd.init_density] with x hl hr hden
    change J 0 x = jp x - 2 * (densityFn ψ₀ x : ℂ) * A x
    rw [← hr, hden] at hl
    linear_combination 2 * hl
  refine ⟨A, coeff ▸ hb, coeff ▸ rb, cur, fun b hb => ?_⟩
  have pos : ∀ᵐ x ∂torusMeasure (Fin 1), densityFn ψ₀ x ≠ 0 := by
    filter_upwards [hd.init_density, hd.positivity 0 ht] with x he hp
    rw [he] at hp
    exact ne_of_gt (hd.c_pos.trans_le hp.1)
  apply Lp.ext
  filter_upwards [hb.field_eq (g 0) (hg 0) pos, cur.field_eq (g 0) (hg 0) pos] with x hx hy
  exact hx.trans hy.symm

end DFT.Continuum.Torus.TDDFT.RingCurrent
