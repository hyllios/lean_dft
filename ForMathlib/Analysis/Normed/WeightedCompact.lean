/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Compactness in weighted `ℓ²` spaces: Rellich and Arzelà–Ascoli

Let `ι` be a countable index set and `w, w' : ι → ℝ` nonnegative weights with `w' > 0` such that
`w' / w → ∞` in the sense that `{i | w' i ≤ R * w i}` is finite for every `R`. For `c : ι → ℂ`
write `∑' i, w i * ‖c i‖ ^ 2` for the (squared) `w`-weighted `ℓ²` norm. Typical example: Fourier
coefficients on a torus with `w = ⟨k⟩^{2s}`, `w' = ⟨k⟩^{2s'}`, `s < s'` (compactness of
`H^{s'} ⊂ H^s`).

The proofs avoid any normed-space structure on the weighted spaces: everything is reduced to
coefficientwise convergence (a diagonal argument in the countable product `ℚ × ι → ℂ`) and to the
splitting "finitely many low modes + high modes, where `w ≤ w' / R`".

## Main results

* `ForMathlib.summable_and_tsum_le_of_finset`: the splitting
  `∑ w |d|² ≤ ∑_{i ∈ S} w |dᵢ|² + R⁻¹ ∑ w' |d|²` when `{w' ≤ R w} ⊆ S`.
* `ForMathlib.summable_and_tsum_le_of_tendsto`: lower semicontinuity (Fatou) of weighted norms
  under coefficientwise convergence.
* `ForMathlib.exists_pos_tsum_weighted_lt`: interpolation: smallness in a weight `w₀ > 0` and a
  bound in `w'` give smallness in `w`.
* `ForMathlib.eventually_tsum_weighted_lt`: uniform coefficientwise convergence plus a uniform
  `w'` bound give uniform convergence in the `w` norm.
* `ForMathlib.uniformCauchySeqOn_Icc_of_dense`: an equicontinuous sequence of complex curves on
  `[0,T]` that is Cauchy on a dense subset is uniformly Cauchy.
* `ForMathlib.exists_subseq_tendstoUniformlyOn_weighted` (**Arzelà–Ascoli**): curves on `[0,T]`
  bounded in the `w'` norm and equicontinuous in a `w₀` norm (`w₀ > 0`, `w₀ ≤ w'`) have a
  subsequence converging uniformly on `[0,T]` in the `w` norm; the limit is bounded in `w'` and
  continuous in `w`.
* `ForMathlib.exists_subseq_tendsto_weighted` (**Rellich**): a `w'`-bounded sequence has a
  subsequence converging in the `w` norm.
-/

namespace ForMathlib

open Filter Set Topology

variable {ι : Type*}

/-! ## Elementary weighted estimates -/

/-- `∑ w |a - b|² ≤ 2 ∑ w |a|² + 2 ∑ w |b|²`, with summability. -/
theorem summable_and_tsum_sub_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ι → ℂ}
    (ha : Summable fun i => w i * ‖a i‖ ^ 2) (hb : Summable fun i => w i * ‖b i‖ ^ 2) :
    (Summable fun i => w i * ‖(a - b) i‖ ^ 2) ∧
      ∑' i, w i * ‖(a - b) i‖ ^ 2 ≤ 2 * ∑' i, w i * ‖a i‖ ^ 2 + 2 * ∑' i, w i * ‖b i‖ ^ 2 := by
  have hle : ∀ i, w i * ‖(a - b) i‖ ^ 2 ≤ 2 * (w i * ‖a i‖ ^ 2) + 2 * (w i * ‖b i‖ ^ 2) := by
    intro i
    have h : ‖a i - b i‖ ^ 2 ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2 := by
      nlinarith [norm_sub_le (a i) (b i), norm_nonneg (a i - b i), norm_nonneg (a i),
        norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]
    have h' := mul_le_mul_of_nonneg_left h (hw i)
    simp only [Pi.sub_apply]
    linarith
  have hg := (ha.mul_left 2).add (hb.mul_left 2)
  have hs : Summable fun i => w i * ‖(a - b) i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) hle hg
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans (le_of_eq ?_)⟩
  rw [(ha.mul_left 2).tsum_add (hb.mul_left 2), tsum_mul_left, tsum_mul_left]

/-- **Splitting off finitely many modes.** If `{i | w' i ≤ R * w i} ⊆ S` with `R > 0`, then
`∑ w |d|² ≤ ∑_{i ∈ S} w |dᵢ|² + R⁻¹ ∑ w' |d|²`; in particular `w`-summability follows from
`w'`-summability. -/
theorem summable_and_tsum_le_of_finset {w w' : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    {R : ℝ} (hR : 0 < R) {S : Finset ι} (hS : {i | w' i ≤ R * w i} ⊆ S) {d : ι → ℂ}
    (hd : Summable fun i => w' i * ‖d i‖ ^ 2) :
    (Summable fun i => w i * ‖d i‖ ^ 2) ∧
      ∑' i, w i * ‖d i‖ ^ 2 ≤ ∑ i ∈ S, w i * ‖d i‖ ^ 2 + R⁻¹ * ∑' i, w' i * ‖d i‖ ^ 2 := by
  classical
  have hfs : Summable fun i => if i ∈ S then w i * ‖d i‖ ^ 2 else 0 :=
    summable_of_ne_finset_zero (s := S) (fun i hi => ite_eq_right hi)
  have hg := hfs.add (hd.mul_left R⁻¹)
  have hle : ∀ i, w i * ‖d i‖ ^ 2 ≤
      (if i ∈ S then w i * ‖d i‖ ^ 2 else 0) + R⁻¹ * (w' i * ‖d i‖ ^ 2) := by
    intro i
    have h1 : 0 ≤ R⁻¹ * (w' i * ‖d i‖ ^ 2) :=
      mul_nonneg (inv_nonneg.2 hR.le) (mul_nonneg (hw' i) (sq_nonneg _))
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]; linarith
    · rw [ite_eq_right hi, zero_add]
      have hlt : R * w i < w' i := by
        by_contra h
        exact hi (hS (not_lt.1 h))
      have hwi : w i ≤ R⁻¹ * w' i := by rw [le_inv_mul_iff₀ hR]; exact hlt.le
      calc w i * ‖d i‖ ^ 2 ≤ (R⁻¹ * w' i) * ‖d i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hwi (sq_nonneg _)
        _ = R⁻¹ * (w' i * ‖d i‖ ^ 2) := by ring
  have hs : Summable fun i => w i * ‖d i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) hle hg
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans (le_of_eq ?_)⟩
  rw [hfs.tsum_add (hd.mul_left R⁻¹), tsum_mul_left,
    tsum_eq_sum (s := S) fun i hi => ite_eq_right hi]
  congr 1
  exact Finset.sum_congr rfl fun i hi => ite_eq_left hi

/-- `w'`-summability implies `w`-summability when `{i | w' i ≤ w i}` is finite. -/
theorem summable_weighted_of_finite {w w' : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hfin : {i | w' i ≤ w i}.Finite) {d : ι → ℂ} (hd : Summable fun i => w' i * ‖d i‖ ^ 2) :
    Summable fun i => w i * ‖d i‖ ^ 2 := by
  refine (summable_and_tsum_le_of_finset hw hw' one_pos (S := hfin.toFinset) (fun i hi => ?_)
    hd).1
  simpa using hi

/-- **Lower semicontinuity** (Fatou): a coefficientwise limit of functions with weighted norm
`≤ B` has weighted norm `≤ B`. -/
theorem summable_and_tsum_le_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {f : β → ι → ℂ} {c : ι → ℂ} {B : ℝ}
    (hlim : ∀ i, Tendsto (fun n => f n i) l (𝓝 (c i)))
    (hf : ∀ᶠ n in l, (Summable fun i => w i * ‖f n i‖ ^ 2) ∧ ∑' i, w i * ‖f n i‖ ^ 2 ≤ B) :
    (Summable fun i => w i * ‖c i‖ ^ 2) ∧ ∑' i, w i * ‖c i‖ ^ 2 ≤ B := by
  have hsum : ∀ u : Finset ι, ∑ i ∈ u, w i * ‖c i‖ ^ 2 ≤ B := by
    intro u
    have ht : Tendsto (fun n => ∑ i ∈ u, w i * ‖f n i‖ ^ 2) l
        (𝓝 (∑ i ∈ u, w i * ‖c i‖ ^ 2)) :=
      tendsto_finsetSum u fun i _ => ((hlim i).norm.pow 2).const_mul (w i)
    refine le_of_tendsto ht (hf.mono fun n hn => ?_)
    exact (hn.1.sum_le_tsum u fun i _ => mul_nonneg (hw i) (sq_nonneg _)).trans hn.2
  have h0 : 0 ≤ fun i => w i * ‖c i‖ ^ 2 := fun i => mul_nonneg (hw i) (sq_nonneg _)
  exact ⟨summable_of_sum_le h0 hsum, Real.tsum_le_of_sum_le h0 hsum⟩

/-- `W ε / (2 (W + 1)) < ε / 2` for `W ≥ 0`, `ε > 0`. -/
private theorem mul_div_two_mul_lt {W ε : ℝ} (hW : 0 ≤ W) (hε : 0 < ε) :
    W * (ε / (2 * (W + 1))) < ε / 2 := by
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **Interpolation** (low modes / high modes): if `w₀ > 0` and `w'/w → ∞`, then for every
`ε > 0` and `M` there is `δ > 0` such that `∑ w' |d|² ≤ M` and `∑ w₀ |d|² ≤ δ` imply
`∑ w |d|² < ε`. -/
theorem exists_pos_tsum_weighted_lt {w₀ w w' : ι → ℝ} (hw₀ : ∀ i, 0 < w₀ i) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∀ i, 0 ≤ w' i) (hfin : ∀ R : ℝ, {i | w' i ≤ R * w i}.Finite) (M : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ι → ℂ, (Summable fun i => w' i * ‖d i‖ ^ 2) →
      ∑' i, w' i * ‖d i‖ ^ 2 ≤ M → (Summable fun i => w₀ i * ‖d i‖ ^ 2) →
        ∑' i, w₀ i * ‖d i‖ ^ 2 ≤ δ → ∑' i, w i * ‖d i‖ ^ 2 < ε := by
  classical
  set R : ℝ := 2 * (|M| + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  set S := (hfin R).toFinset
  set C := ∑ i ∈ S, w i / w₀ i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (hw₀ i).le
  refine ⟨ε / (2 * (C + 1)), by positivity, fun d hd hdM hd₀ hdδ => ?_⟩
  obtain ⟨-, hsplit⟩ := summable_and_tsum_le_of_finset hw hw' hR (S := S)
    (fun i hi => by simpa [S] using hi) hd
  have hlow : ∑ i ∈ S, w i * ‖d i‖ ^ 2 ≤ C * (ε / (2 * (C + 1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : w₀ i * ‖d i‖ ^ 2 ≤ ε / (2 * (C + 1)) :=
      (hd₀.le_tsum i fun j _ => mul_nonneg (hw₀ j).le (sq_nonneg _)).trans hdδ
    calc w i * ‖d i‖ ^ 2 = w i / w₀ i * (w₀ i * ‖d i‖ ^ 2) := by
          field_simp [(hw₀ i).ne']
      _ ≤ w i / w₀ i * (ε / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (hw i) (hw₀ i).le)
  have hhigh : R⁻¹ * ∑' i, w' i * ‖d i‖ ^ 2 ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hR]
    have hRε : R * (ε / 2) = |M| + 1 := by rw [hRdef]; field_simp
    rw [hRε]
    linarith [le_abs_self M]
  linarith [mul_div_two_mul_lt hC hε]

/-- **Uniform convergence upgrade**: uniform coefficientwise convergence on a set `s` plus a
uniform `w'` bound give uniform convergence on `s` in the `w` norm. -/
theorem eventually_tsum_weighted_lt {β α : Type*} {l : Filter β} {w w' : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hfin : ∀ R : ℝ, {i | w' i ≤ R * w i}.Finite)
    {f : β → α → ι → ℂ} {F : α → ι → ℂ} {s : Set α} {B : ℝ}
    (hf : ∀ n, ∀ a ∈ s,
      (Summable fun i => w' i * ‖f n a i‖ ^ 2) ∧ ∑' i, w' i * ‖f n a i‖ ^ 2 ≤ B)
    (hF : ∀ a ∈ s, (Summable fun i => w' i * ‖F a i‖ ^ 2) ∧ ∑' i, w' i * ‖F a i‖ ^ 2 ≤ B)
    (hcoef : ∀ i, TendstoUniformlyOn (fun n a => f n a i) (fun a => F a i) l s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ a ∈ s, ∑' i, w i * ‖(f n a - F a) i‖ ^ 2 < ε := by
  classical
  set R : ℝ := 8 * (|B| + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  set S := (hfin R).toFinset
  set W := ∑ i ∈ S, w i
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  set η := Real.sqrt (ε / (2 * (W + 1)))
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hev : ∀ᶠ n in l, ∀ i ∈ S, ∀ a ∈ s, dist (F a i) (f n a i) < η :=
    (Filter.eventually_all_finset S).2 fun i _ => Metric.tendstoUniformlyOn_iff.1 (hcoef i) η hη
  filter_upwards [hev] with n hn a ha
  obtain ⟨hfs, hfb⟩ := hf n a ha
  obtain ⟨hFs, hFb⟩ := hF a ha
  obtain ⟨hds, hdb⟩ := summable_and_tsum_sub_le hw' hfs hFs
  obtain ⟨-, hsplit⟩ := summable_and_tsum_le_of_finset hw hw' hR (S := S)
    (fun i hi => by simpa [S] using hi) hds
  have hlow : ∑ i ∈ S, w i * ‖(f n a - F a) i‖ ^ 2 ≤ W * (ε / (2 * (W + 1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : ‖(f n a - F a) i‖ ^ 2 ≤ ε / (2 * (W + 1)) := by
      have h2 := hn i hi a ha
      rw [dist_comm, dist_eq_norm] at h2
      exact ((Real.lt_sqrt (norm_nonneg _)).1 h2).le
    exact mul_le_mul_of_nonneg_left h1 (hw i)
  have hhigh : R⁻¹ * ∑' i, w' i * ‖(f n a - F a) i‖ ^ 2 ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hR]
    have hRε : R * (ε / 2) = 4 * (|B| + 1) := by rw [hRdef]; field_simp; ring
    rw [hRε]
    linarith [le_abs_self B]
  linarith [mul_div_two_mul_lt hW hε]

/-! ## Arzelà–Ascoli on `[0,T]` -/

/-- An equicontinuous sequence of complex curves on `[0,T]` (`‖fₙ(t) - fₙ(s)‖² ≤ K |t - s|`)
which is Cauchy at every point of a dense subset `E ⊆ [0,T]` is uniformly Cauchy on `[0,T]`. -/
theorem uniformCauchySeqOn_Icc_of_dense {f : ℕ → ℝ → ℂ} {T K : ℝ} {E : Set ℝ}
    (hEsub : E ⊆ Icc 0 T) (hE : ∀ t ∈ Icc 0 T, ∀ δ > 0, ∃ s ∈ E, |t - s| < δ)
    (hK : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f n t - f n s‖ ^ 2 ≤ K * |t - s|)
    (hconv : ∀ s ∈ E, CauchySeq fun n => f n s) :
    UniformCauchySeqOn f atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set δ : ℝ := (ε / 3) ^ 2 / (|K| + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hclose : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| < δ →
      dist (f n t) (f n s) < ε / 3 := by
    intro n s hs t ht hts
    have h2 : K * |t - s| < (ε / 3) ^ 2 := by
      calc K * |t - s| ≤ |K| * |t - s| :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
        _ ≤ |K| * δ := mul_le_mul_of_nonneg_left hts.le (abs_nonneg _)
        _ < (ε / 3) ^ 2 := by
            rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg K, pow_pos (div_pos hε three_pos) 2]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((hK n s hs t ht).trans_lt h2)
  have hcover : Icc 0 T ⊆ ⋃ s : E, Metric.ball (s : ℝ) δ := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hE t ht δ hδ
    exact mem_iUnion.2 ⟨⟨s, hs⟩, by rw [Metric.mem_ball, Real.dist_eq]; exact hts⟩
  obtain ⟨G, hG⟩ := isCompact_Icc.elim_finite_subcover (fun s : E => Metric.ball (s : ℝ) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hev : ∀ᶠ N in atTop, ∀ s ∈ G, ∀ m ≥ N, ∀ n ≥ N,
      dist (f m (s : ℝ)) (f n (s : ℝ)) < ε / 3 := by
    refine (G.eventually_all).2 fun s _ => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (hconv s s.2) (ε / 3) (by positivity)
    exact eventually_atTop.2 ⟨N, fun N' hN' m hm n hn => hN m (hN'.trans hm) n (hN'.trans hn)⟩
  obtain ⟨N, hN⟩ := hev.exists
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  obtain ⟨s, hsG, hts⟩ := mem_iUnion₂.1 (hG ht)
  rw [Metric.mem_ball, Real.dist_eq] at hts
  have hsI := hEsub s.2
  have h1 := hclose m s hsI t ht hts
  have h2 := hN s hsG m hm n hn
  have h3 := hclose n s hsI t ht hts
  calc dist (f m t) (f n t) ≤ dist (f m t) (f m s) + dist (f m s) (f n s) + dist (f n s) (f n t) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm (f n s)]; gcongr
    _ = ε := by ring

/-- **Arzelà–Ascoli in weighted `ℓ²`.** Let `w₀ > 0`, `w₀ ≤ w'`, `w ≥ 0` and `w'/w → ∞`. Curves
`uₙ : ℝ → ι → ℂ` with `∑ w' |uₙ(t)|² ≤ B` and `∑ w₀ |uₙ(t) - uₙ(s)|² ≤ L |t - s|` on `[0,T]`
have a subsequence `u ∘ φ` and a limit `U` such that: `u (φ n) t → U t` coefficientwise,
`∑ w' |U(t)|² ≤ B`, `u ∘ φ → U` uniformly on `[0,T]` in the `w` norm, and `U` is continuous on
`[0,T]` in the `w` norm. -/
theorem exists_subseq_tendstoUniformlyOn_weighted [Countable ι] {w₀ w w' : ι → ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (hw₀' : ∀ i, w₀ i ≤ w' i) (hw : ∀ i, 0 ≤ w i)
    (hfin : ∀ R : ℝ, {i | w' i ≤ R * w i}.Finite) {T B L : ℝ} {u : ℕ → ℝ → ι → ℂ}
    (hB : ∀ n, ∀ t ∈ Icc 0 T,
      (Summable fun i => w' i * ‖u n t i‖ ^ 2) ∧ ∑' i, w' i * ‖u n t i‖ ^ 2 ≤ B)
    (hL : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ∑' i, w₀ i * ‖(u n t - u n s) i‖ ^ 2 ≤ L * |t - s|) :
    ∃ (φ : ℕ → ℕ) (U : ℝ → ι → ℂ), StrictMono φ ∧
      (∀ t ∈ Icc 0 T, ∀ i, Tendsto (fun n => u (φ n) t i) atTop (𝓝 (U t i))) ∧
      (∀ t ∈ Icc 0 T,
        (Summable fun i => w' i * ‖U t i‖ ^ 2) ∧ ∑' i, w' i * ‖U t i‖ ^ 2 ≤ B) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∑' i, w i * ‖(u (φ n) t - U t) i‖ ^ 2 < ε) ∧
      (∀ t ∈ Icc 0 T,
        Tendsto (fun s => ∑' i, w i * ‖(U s - U t) i‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0)) := by
  classical
  by_cases hT : 0 ≤ T
  swap
  · have he : Icc (0 : ℝ) T = ∅ := Icc_eq_empty hT
    exact ⟨id, 0, strictMono_id, by simp [he]⟩
  have hw' : ∀ i, 0 < w' i := fun i => (hw₀ i).trans_le (hw₀' i)
  have hw'0 : ∀ i, 0 ≤ w' i := fun i => (hw' i).le
  have hw₀0 : ∀ i, 0 ≤ w₀ i := fun i => (hw₀ i).le
  have hB₀ : ∀ n, ∀ t ∈ Icc 0 T, Summable fun i => w₀ i * ‖u n t i‖ ^ 2 := fun n t ht =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hw₀0 j) (sq_nonneg _))
      (fun j => mul_le_mul_of_nonneg_right (hw₀' j) (sq_nonneg _)) (hB n t ht).1
  -- coefficient bounds
  have hcoef_le : ∀ n, ∀ t ∈ Icc 0 T, ∀ i, ‖u n t i‖ ≤ Real.sqrt (B / w' i) := by
    intro n t ht i
    obtain ⟨hs, hb⟩ := hB n t ht
    have h1 : w' i * ‖u n t i‖ ^ 2 ≤ B :=
      (hs.le_tsum i fun j _ => mul_nonneg (hw'0 j) (sq_nonneg _)).trans hb
    have h2 : ‖u n t i‖ ^ 2 ≤ B / w' i := by rw [le_div_iff₀ (hw' i)]; linarith
    simpa [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt h2
  -- coefficientwise modulus of continuity
  have hmod : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ i,
      ‖u n t i - u n s i‖ ^ 2 ≤ L / w₀ i * |t - s| := by
    intro n s hs t ht i
    obtain ⟨hts, -⟩ := summable_and_tsum_sub_le hw₀0 (hB₀ n t ht) (hB₀ n s hs)
    have h1 : w₀ i * ‖(u n t - u n s) i‖ ^ 2 ≤ L * |t - s| :=
      (hts.le_tsum i fun j _ => mul_nonneg (hw₀0 j) (sq_nonneg _)).trans (hL n s hs t ht)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw₀ i)]
    simp only [Pi.sub_apply] at h1
    linarith
  -- rational times, clamped to `[0,T]`
  let τ : ℚ → ℝ := fun q => max 0 (min T q)
  have hτ : ∀ q, τ q ∈ Icc 0 T := fun q => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hτd : ∀ t ∈ Icc 0 T, ∀ q : ℚ, |t - τ q| ≤ |t - q| := by
    rintro t ⟨h0, h1⟩ q
    rcases le_total (q : ℝ) 0 with hq | hq
    · have : τ q = 0 := by simp [τ, min_eq_right (hq.trans hT), hq]
      rw [this, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    rcases le_total (q : ℝ) T with hq' | hq'
    · have : τ q = q := by simp [τ, min_eq_right hq', max_eq_right hq]
      rw [this]
    · have : τ q = T := by simp [τ, min_eq_left hq', max_eq_right hT]
      rw [this, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  -- diagonal argument in the countable product `ℚ × ι → ℂ`
  have hK : IsCompact (Set.pi univ fun j : ℚ × ι => Metric.closedBall (0 : ℂ)
      (Real.sqrt (B / w' j.2))) :=
    isCompact_univ_pi fun j => isCompact_closedBall _ _
  obtain ⟨g, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n j => u n (τ j.1) j.2)
    (fun n j _ => by rw [mem_closedBall_zero_iff]; exact hcoef_le n _ (hτ j.1) j.2)
  have hlimq : ∀ q : ℚ, ∀ i, Tendsto (fun n => u (φ n) (τ q) i) atTop (𝓝 (g (q, i))) :=
    fun q i => tendsto_pi_nhds.1 hlim (q, i)
  -- each coefficient converges uniformly on `[0,T]`
  have hUC : ∀ i, UniformCauchySeqOn (fun n t => u (φ n) t i) atTop (Icc 0 T) := by
    intro i
    refine uniformCauchySeqOn_Icc_of_dense (E := range τ) (K := L / w₀ i) ?_ ?_ ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact hτ q
    · intro t ht δ hδ
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
      exact ⟨τ q, ⟨q, rfl⟩, (hτd t ht q).trans_lt (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
    · intro n s hs t ht
      exact hmod (φ n) s hs t ht i
    · rintro _ ⟨q, rfl⟩
      exact (hlimq q i).cauchySeq
  let U : ℝ → ι → ℂ := fun t i => limUnder atTop fun n => u (φ n) t i
  have hUlim : ∀ t ∈ Icc 0 T, ∀ i, Tendsto (fun n => u (φ n) t i) atTop (𝓝 (U t i)) :=
    fun t ht i => ((hUC i).cauchySeq ht).tendsto_limUnder
  have hUunif : ∀ i,
      TendstoUniformlyOn (fun n t => u (φ n) t i) (fun t => U t i) atTop (Icc 0 T) :=
    fun i => (hUC i).tendstoUniformlyOn_of_tendsto fun t ht => hUlim t ht i
  have hUB : ∀ t ∈ Icc 0 T,
      (Summable fun i => w' i * ‖U t i‖ ^ 2) ∧ ∑' i, w' i * ‖U t i‖ ^ 2 ≤ B := fun t ht =>
    summable_and_tsum_le_of_tendsto hw'0 (hUlim t ht) (Eventually.of_forall fun n => hB (φ n) t ht)
  refine ⟨φ, U, hφ, hUlim, hUB, fun ε hε => ?_, fun t ht => ?_⟩
  · exact eventually_tsum_weighted_lt hw hw'0 hfin (f := fun n t => u (φ n) t)
      (fun n t ht => hB (φ n) t ht) hUB hUunif hε
  -- continuity of the limit in the `w` norm, by interpolation
  have hU₀ : ∀ s ∈ Icc 0 T, (Summable fun i => w₀ i * ‖(U s - U t) i‖ ^ 2) ∧
      ∑' i, w₀ i * ‖(U s - U t) i‖ ^ 2 ≤ L * |s - t| := fun s hs =>
    summable_and_tsum_le_of_tendsto hw₀0 (f := fun n => u (φ n) s - u (φ n) t)
      (fun i => (hUlim s hs i).sub (hUlim t ht i))
      (Eventually.of_forall fun n =>
        ⟨(summable_and_tsum_sub_le hw₀0 (hB₀ (φ n) s hs) (hB₀ (φ n) t ht)).1,
          hL (φ n) t ht s hs⟩)
  have hU' : ∀ s ∈ Icc 0 T, (Summable fun i => w' i * ‖(U s - U t) i‖ ^ 2) ∧
      ∑' i, w' i * ‖(U s - U t) i‖ ^ 2 ≤ 4 * B := fun s hs => by
    obtain ⟨h1, h2⟩ := summable_and_tsum_sub_le hw'0 (hUB s hs).1 (hUB t ht).1
    exact ⟨h1, by linarith [(hUB s hs).2, (hUB t ht).2]⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_tsum_weighted_lt hw₀ hw hw'0 hfin (4 * B) hε
  refine ⟨δ / (|L| + 1), by positivity, fun s hs hst => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _))]
  refine hδε _ (hU' s hs).1 (hU' s hs).2 (hU₀ s hs).1 ((hU₀ s hs).2.trans ?_)
  rw [Real.dist_eq] at hst
  calc L * |s - t| ≤ |L| * |s - t| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
    _ ≤ |L| * (δ / (|L| + 1)) := mul_le_mul_of_nonneg_left hst.le (abs_nonneg _)
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg L]

/-- **Rellich in weighted `ℓ²`.** If `w' > 0`, `w ≥ 0` and `w'/w → ∞`, every sequence bounded by
`B` in the `w'` norm has a subsequence converging coefficientwise and in the `w` norm to a limit
bounded by `B` in the `w'` norm. -/
theorem exists_subseq_tendsto_weighted [Countable ι] {w w' : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw' : ∀ i, 0 < w' i) (hfin : ∀ R : ℝ, {i | w' i ≤ R * w i}.Finite) {B : ℝ}
    {c : ℕ → ι → ℂ}
    (hc : ∀ n, (Summable fun i => w' i * ‖c n i‖ ^ 2) ∧ ∑' i, w' i * ‖c n i‖ ^ 2 ≤ B) :
    ∃ (φ : ℕ → ℕ) (c' : ι → ℂ), StrictMono φ ∧
      (∀ i, Tendsto (fun n => c (φ n) i) atTop (𝓝 (c' i))) ∧
      ((Summable fun i => w' i * ‖c' i‖ ^ 2) ∧ ∑' i, w' i * ‖c' i‖ ^ 2 ≤ B) ∧
      Tendsto (fun n => ∑' i, w i * ‖(c (φ n) - c') i‖ ^ 2) atTop (𝓝 0) := by
  have hI : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  obtain ⟨φ, U, hφ, hlim, hUB, hunif, -⟩ := exists_subseq_tendstoUniformlyOn_weighted (w₀ := w')
    hw' (fun i => le_rfl) hw hfin (T := 0) (L := 0) (u := fun n _ => c n)
    (fun n _ _ => hc n) (fun n s _ t _ => by simp)
  refine ⟨φ, U 0, hφ, hlim 0 hI, hUB 0 hI, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif ε hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (tsum_nonneg fun i => mul_nonneg (hw i) (sq_nonneg _))]
  exact hN n hn 0 hI

end ForMathlib
