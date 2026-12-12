/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ResponseTrial

/-!
# Weighted bounds for exchange between neutral assignments

In opposite electron assignments at least one electron is far from its
assigned nucleus. Eighth moments of the two states control their overlap
after translation and exchange.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- Product of radial weights relative to the assigned nuclei. -/
noncomputable def orbitalWeight (x : S) : ℝ := (1+‖pos 0 x‖)*(1+‖pos 1 x‖)

lemma orbitalWeight_one (x : S) : 1 ≤ orbitalWeight x := by
  dsimp [orbitalWeight]; nlinarith [norm_nonneg (pos (0 : Fin 2) x),norm_nonneg (pos (1 : Fin 2) x),
    mul_nonneg (norm_nonneg (pos (0 : Fin 2) x)) (norm_nonneg (pos (1 : Fin 2) x))]

lemma orbitalWeight_pos_le (x : S) (i : Fin 2) : ‖pos i x‖ ≤ orbitalWeight x := by
  have h : ‖pos 0 x‖+‖pos 1 x‖ ≤ orbitalWeight x := by dsimp [orbitalWeight]; nlinarith [mul_nonneg (norm_nonneg (pos (0 : Fin 2) x)) (norm_nonneg (pos (1 : Fin 2) x))]
  fin_cases i
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h

lemma measurable_orbitalWeight : Measurable orbitalWeight := by
  have hp (i : Fin 2) : Measurable (pos i : S → E) := (posCLM i).continuous.measurable
  unfold orbitalWeight; fun_prop

/-- Finite squared L² norm after multiplication by the eighth radial weight. -/
def HasExchangeMoment (u : H) (B : ℝ) : Prop :=
  Integrable (fun x => orbitalWeight x^16 * ‖u x‖^2) ∧ (∫ x, orbitalWeight x^16 * ‖u x‖^2) ≤ B

private lemma moment_of_major {u : H} {f : S → ℝ} (hf : Integrable f)
    (h : ∀ᵐ x, orbitalWeight x^16 * ‖u x‖^2 ≤ f x) {B : ℝ} (hb : (∫ x, f x) ≤ B) :
    HasExchangeMoment u B := by
  have hi := hf.mono' ((measurable_orbitalWeight.pow_const 16).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable u).norm.pow 2)) (h.mono fun x hx => by
      change ‖orbitalWeight x^16 * ‖u x‖^2‖ ≤ f x
      simpa only [Real.norm_of_nonneg (mul_nonneg (Even.pow_nonneg (by decide : Even 16) _) (sq_nonneg _))] using hx)
  exact ⟨hi,(integral_mono_ae hi hf h).trans hb⟩

lemma HasExchangeMoment.sub {u v : H} {A B : ℝ} (hu : HasExchangeMoment u A) (hv : HasExchangeMoment v B) :
    HasExchangeMoment (u-v) (2*(A+B)) := by
  let f (x : S) := orbitalWeight x^16 * ‖u x‖^2
  let g (x : S) := orbitalWeight x^16 * ‖v x‖^2
  have i : Integrable (fun x => 2*(f x+g x)) := (hu.1.add hv.1).const_mul 2
  apply moment_of_major i
  · filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx,Pi.sub_apply]
    have q := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u x) (v x)) 2
    have d : ‖u x-v x‖^2 ≤ 2*(‖u x‖^2+‖v x‖^2) := by nlinarith only [q,sq_nonneg (‖u x‖-‖v x‖)]
    have b := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ orbitalWeight x^16)
    dsimp [f,g]; linarith only [b]
  · rw [integral_const_mul,integral_add (f := f) hu.1 hv.1]
    linarith only [hu.2,hv.2]

lemma HasExchangeMoment.smul {u : H} {B : ℝ} (hu : HasExchangeMoment u B) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    HasExchangeMoment (c • u) B := by
  apply moment_of_major hu.1 _ hu.2
  filter_upwards [Lp.coeFn_smul c u] with x hx
  rw [hx,Pi.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hc) 2) (by positivity)

/-- The two electron labels exchanged. -/
def swapElectrons : Equiv.Perm (Fin 2) := Equiv.swap 0 1

lemma exchange_swap_ae (u : H) :
    ⇑(exchange swapElectrons u) =ᵐ[volume] fun x => u (electronPerm swapElectrons x) :=
  Lp.coeFn_compMeasurePreserving u (electronPerm swapElectrons).measurePreserving

private lemma exchange_translate_ae (a : S) (v : H) :
    ⇑(exchange swapElectrons (translateState a v)) =ᵐ[volume]
      fun x => v (electronPerm swapElectrons x-a) := by
  let P := electronPerm swapElectrons
  have he := exchange_swap_ae (translateState a v)
  have ht := (P.measurePreserving).quasiMeasurePreserving.ae_eq_comp (translateState_ae a v)
  filter_upwards [he,ht] with x hx hy
  exact hx.trans hy

private lemma exchange_far (z : E) (x : S) : ‖z‖ ≤ orbitalWeight (x-posAdj (1 : Fin 2) z) + orbitalWeight (electronPerm swapElectrons x-posAdj (1 : Fin 2) z) := by
    have p : pos 0 (x-posAdj (1 : Fin 2) z) = pos 0 x := by rw [← pos_sub (N := 2),pos_posAdj]; simp
    have q : pos 1 (electronPerm swapElectrons x-posAdj (1 : Fin 2) z) = pos 0 x-z := by rw [← pos_sub (N := 2),pos_posAdj]; change pos 1 (electronPerm swapElectrons x) - (if (1:Fin 2) = 1 then z else 0) = _; rw [pos_electronPerm swapElectrons 1 x]; simp [swapElectrons]
    have tri := norm_sub_le (pos 0 x) (pos 0 x-z)
    rw [sub_sub_cancel] at tri
    exact tri.trans (add_le_add (p ▸ orbitalWeight_pos_le (x-posAdj (1 : Fin 2) z) 0) (q ▸ orbitalWeight_pos_le (electronPerm swapElectrons x-posAdj (1 : Fin 2) z) 1))

private lemma exchange_scalar {r s Z U V : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hz : 0 ≤ Z) (hU : 0 ≤ U) (hV : 0 ≤ V) (zle : Z ≤ r+s) :
    Z^8 * (U*V) ≤ 2^8*(r^16*U^2+s^16*V^2) := by
    rcases le_total r s with h | h
    · have h₁ := pow_le_pow_left₀ hz (by linarith : Z ≤ 2*s) 8
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hU hV)
      have lo := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n := 16)) (sq_nonneg U)
      nlinarith only [h₂,lo,sq_nonneg (U-s^8*V),sq_nonneg U,sq_nonneg (s^8*V)]
    · have h₁ := pow_le_pow_left₀ hz (by linarith : Z ≤ 2*r) 8
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hU hV)
      have lo := mul_le_mul_of_nonneg_right (one_le_pow₀ hs (n := 16)) (sq_nonneg V)
      nlinarith only [h₂,lo,sq_nonneg (r^8*U-V),sq_nonneg V,sq_nonneg (r^8*U)]

private lemma overlap_integral_bound (i j : H) (f g : S → ℝ) (Z : ℝ)
    (hi : Integrable f) (hj : Integrable g)
    (h : ∀ᵐ x, Z^8*(‖i x‖*‖j x‖) ≤ 2^8*(f x+g x)) :
    Z^8*‖inner ℂ i j‖ ≤ 2^8*((∫ x, f x)+(∫ x, g x)) := by
  have ih : Integrable (fun x => conj (i x)*j x) := (Lp.memLp i).star.integrable_mul (Lp.memLp j)
  have im : Integrable (fun x => (2:ℝ)^8*(f x+g x)) := (hi.add hj).const_mul _
  have bound := integral_mono_ae (ih.norm.const_mul (Z^8)) im (by
    filter_upwards [h] with x hx
    change Z^8*‖conj (i x)*j x‖ ≤ _
    rw [norm_mul,Complex.norm_conj]
    exact hx)
  change (∫ x, Z^8*‖conj (i x)*j x‖) ≤ ∫ x, (2:ℝ)^8*(f x+g x) at bound
  rw [integral_const_mul,integral_const_mul,integral_add hi hj] at bound
  rw [inner_eq_integral_conj_mul]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans bound

-- The comparison combines two pullbacks of six-dimensional L² representatives and weighted integrals.
set_option maxHeartbeats 800000 in
/-- Overlap bound between oppositely assigned, translated states. -/
theorem exchange_moment_bound (z : E) {u v : H} {A B : ℝ} (hu : HasExchangeMoment u A) (hv : HasExchangeMoment v B) :
    let a := posAdj (1 : Fin 2) z
    ‖z‖^8 * ‖inner ℂ (translateState a u) (exchange swapElectrons (translateState a v))‖ ≤ 2^8*(A+B) := by
  intro a
  let T (x : S) := x-a
  let P := electronPerm swapElectrons
  let L (x : S) := P x-a
  have tm : MeasurePreserving T volume volume := measurePreserving_sub_right volume a
  have lm : MeasurePreserving L volume volume := tm.comp P.measurePreserving
  have te : MeasurableEmbedding T := (Homeomorph.subRight a).measurableEmbedding
  have le : MeasurableEmbedding L := te.comp P.toHomeomorph.measurableEmbedding
  let f (x : S) := orbitalWeight x^16*‖u x‖^2
  let g (x : S) := orbitalWeight x^16*‖v x‖^2
  have pt (x : S) : ‖z‖^8 * (‖u (T x)‖*‖v (L x)‖) ≤ 2^8*(f (T x)+g (L x)) := by
    exact exchange_scalar (orbitalWeight_one _) (orbitalWeight_one _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (exchange_far z x)
  let i := translateState a u
  let j := exchange swapElectrons (translateState a v)
  have ae := exchange_translate_ae a v
  have hf : Integrable (f ∘ T) := (tm.integrable_comp_emb te).2 hu.1
  have hg : Integrable (g ∘ L) := (lm.integrable_comp_emb le).2 hv.1
  have bound := overlap_integral_bound i j (f ∘ T) (g ∘ L) ‖z‖ hf hg (by
    filter_upwards [translateState_ae a u,ae] with x h₁ h₂
    rw [show i x = u (T x) from h₁,h₂]
    exact pt x)
  change _ ≤ 2^8*((∫ x, f (T x))+(∫ x, g (L x))) at bound
  rw [tm.integral_comp te f,lm.integral_comp le g] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) (by positivity))

/-- The two relative configurations cannot both lie in the R/4 ball
after the neutral assignments are interchanged. -/
private lemma assignment_separation (z : E) (x : S) :
    ‖z‖ ≤ ‖x-posAdj (1 : Fin 2) z‖ + ‖electronPerm swapElectrons x-posAdj (1 : Fin 2) z‖ := by
  let a := posAdj (1 : Fin 2) z
  have p : pos 0 (x-a) = pos 0 x := by rw [← pos_sub (N := 2),pos_posAdj]; simp
  have q : pos 1 (electronPerm swapElectrons x-a) = pos 0 x-z := by
    rw [← pos_sub (N := 2),pos_posAdj,pos_electronPerm swapElectrons 1 x]
    simp [swapElectrons]
  have tri := norm_sub_le (pos 0 x) (pos 0 x-z)
  rw [sub_sub_cancel] at tri
  exact tri.trans (add_le_add (p ▸ norm_pos_le 0 (x-a)) (q ▸ norm_pos_le 1 (electronPerm swapElectrons x-a)))

/-- Projection onto the relative configuration ball used for the neutral assignments. -/
noncomputable def assignmentCut (R : ℝ) : H →L[ℂ] H :=
  regionCut (Metric.isClosed_closedBall (x := (0:S)) (ε := R/4)).measurableSet

private lemma assignmentCut_ae (R : ℝ) (u : H) :
    ⇑(assignmentCut R u) =ᵐ[volume] (Metric.closedBall (0:S) (R/4)).indicator ⇑u := regionCut_ae _ _

theorem assignmentCut_eq_self {R : ℝ} (u : H) (hu : ∀ᵐ x, R/4 < ‖x‖ → u x = 0) :
    assignmentCut R u = u := by
  apply Lp.ext
  filter_upwards [assignmentCut_ae R u,hu] with x he h
  rw [he]
  by_cases hx : x ∈ Metric.closedBall (0:S) (R/4)
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    exact (h (lt_of_not_ge (fun q => hx (mem_closedBall_zero_iff.mpr q)))).symm

/-- An orbital moment bounds the discarded part in L² with eighth-order
decay in the separation. -/
theorem assignmentCut_error {u : H} {B : ℝ} (hu : HasExchangeMoment u B) {R : ℝ} (hR : 0 ≤ R) :
    R^8 * ‖u-assignmentCut R u‖ ≤ 8^8*Real.sqrt B := by
  have w (x : S) : ‖x‖ ≤ 2*orbitalWeight x := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity [orbitalWeight_one x])).mp
    rw [norm_sq_eq_sum_pos (N := 2),Fin.sum_univ_two]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (orbitalWeight_pos_le x 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (orbitalWeight_pos_le x 1) 2,sq_nonneg (orbitalWeight x)]
  let d := u-assignmentCut R u
  have he : ∀ᵐ x, R^16*‖d x‖^2 ≤ 8^16*(orbitalWeight x^16*‖u x‖^2) := by
    filter_upwards [Lp.coeFn_sub u (assignmentCut R u),assignmentCut_ae R u] with x hd hc
    change d x = _ at hd
    rw [hd,Pi.sub_apply,hc]
    by_cases h : x ∈ Metric.closedBall (0:S) (R/4)
    · rw [Set.indicator_of_mem h,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
      positivity
    · rw [Set.indicator_of_notMem h,sub_zero]
      rw [mem_closedBall_zero_iff,not_le] at h
      have q := pow_le_pow_left₀ hR (by linarith [w x] : R ≤ 8*orbitalWeight x) 16
      rw [mul_pow] at q
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right q (sq_nonneg ‖u x‖)
  have ih := (Lp.memLp d).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have bound : R^16*‖d‖^2 ≤ 8^16*B := by
    rw [norm_sq_eq_integral,← integral_const_mul]
    exact (integral_mono_ae (ih.const_mul _) (hu.1.const_mul _) he).trans
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
  have hb : 0 ≤ B := (integral_nonneg (fun _ => mul_nonneg (Even.pow_nonneg (by decide : Even 16) _) (sq_nonneg _))).trans hu.2
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hR _) (norm_nonneg _)) (by positivity : 0 ≤ (8:ℝ)^8*Real.sqrt B)).mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Real.sq_sqrt hb]
  exact bound

/-- Disjoint assignment balls eliminate the exchange overlap of the two
truncated vectors exactly. -/
private lemma assignmentCut_orthogonal (z : E) (hz : 0 < ‖z‖) (u v : H) :
    let a := posAdj (1 : Fin 2) z
    inner ℂ (translateState a (assignmentCut ‖z‖ u))
      (exchange swapElectrons (translateState a (assignmentCut ‖z‖ v))) = 0 := by
  intro a
  let T (x : S) := x-a
  let L (x : S) := electronPerm swapElectrons x-a
  have tm : MeasurePreserving T volume volume := measurePreserving_sub_right volume a
  have lm : MeasurePreserving L volume volume := tm.comp (electronPerm swapElectrons).measurePreserving
  rw [inner_eq_integral_conj_mul]
  apply integral_eq_zero_of_ae
  filter_upwards [translateState_ae a (assignmentCut ‖z‖ u),exchange_translate_ae a (assignmentCut ‖z‖ v),
    tm.quasiMeasurePreserving.ae_eq_comp (assignmentCut_ae ‖z‖ u),
    lm.quasiMeasurePreserving.ae_eq_comp (assignmentCut_ae ‖z‖ v)] with x ht hl h₁ h₂
  rw [ht,hl]
  change ((assignmentCut ‖z‖ u) (T x)) = _ at h₁
  change ((assignmentCut ‖z‖ v) (L x)) = _ at h₂
  change conj ((assignmentCut ‖z‖ u) (T x)) * (assignmentCut ‖z‖ v) (L x) = 0
  rw [h₁,h₂]
  by_cases h : T x ∈ Metric.closedBall (0:S) (‖z‖/4)
  · have far : L x ∉ Metric.closedBall (0:S) (‖z‖/4) := by
      rw [mem_closedBall_zero_iff] at h ⊢
      have sep : ‖z‖ ≤ ‖T x‖+‖L x‖ := assignment_separation z x
      linarith
    simp [far]
  · simp [h]

/-- Exchange between opposite assignments is controlled by their L² tails
outside the disjoint relative balls. -/
theorem exchange_bound_of_assignment_tails (z : E) (hz : 0 < ‖z‖) (u v : H) :
    let a := posAdj (1 : Fin 2) z
    ‖inner ℂ (translateState a u) (exchange swapElectrons (translateState a v))‖ ≤
      ‖u-assignmentCut ‖z‖ u‖*‖v‖ + ‖u‖*‖v-assignmentCut ‖z‖ v‖ := by
  intro a
  let U := assignmentCut ‖z‖ u
  let V := assignmentCut ‖z‖ v
  let T := translateState a
  let P := exchange swapElectrons
  have zero : inner ℂ (T U) (P (T V)) = 0 := assignmentCut_orthogonal z hz u v
  have eq : inner ℂ (T u) (P (T v)) =
      inner ℂ (T (u-U)) (P (T v)) + inner ℂ (T U) (P (T (v-V))) := by
    rw [map_sub,map_sub,map_sub,inner_sub_left,inner_sub_right,zero,sub_zero,sub_add_cancel]
  rw [eq]
  have cs (x y : H) : ‖inner ℂ (T x) (P (T y))‖ ≤ ‖x‖*‖y‖ := by
    simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (T x) (P (T y))
  exact (norm_add_le _ _).trans (add_le_add (cs _ _) ((cs _ _).trans
    (mul_le_mul_of_nonneg_right (norm_regionCut_le _ _) (norm_nonneg _))))

end QM.Dispersion
