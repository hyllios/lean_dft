/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Form
import ForMathlib.Analysis.HydrogenLower

/-!
# Two-centre Coulomb lower bounds

Complete a square with a field adapted to the sum and difference of the
two distances. The resulting local-energy test separates into one radial
and one angular inequality.
-/

namespace QM.Schrodinger.HVZ.IonBarta
open MeasureTheory Filter Set SchwartzMap QuantumMechanics SpaceDHilbertSpace
open scoped Topology InnerProductSpace
local notation "X" => Space 3
local notation "F" => 𝓢(X,ℂ)
local notation "e" => (Space.basis (d := 3))

private noncomputable def B (b c t : ℝ) := b*t/(1+c*t^2)
private noncomputable def D (b c t : ℝ) := b*(1-c*t^2)/(1+c*t^2)^2

private def Test (R P a b c : ℝ) : Prop :=
  ∀ ξ t : ℝ, 1 ≤ ξ → |t| ≤ 1 →
    (P - R*a^2)*(ξ^2-1) + 2*(a-1)*ξ +
    ((P - R*(B b c t)^2 - D b c t)*(1-t^2) + 2*B b c t*t) ≥ 0

private lemma small {R : ℝ} (hl : 0.69 ≤ R) (hu : R ≤ 1) : Test R (0.5+0.27685*R) 0.825 0.23 0 := by
  intro ξ t hx ht
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have hx2 : 0 ≤ ξ^2-1 := by nlinarith
  have rad : 0.096 ≤ 0.5+0.27685*R-R*0.825^2 := by linarith
  have ang : 0.46 ≤ 0.5+0.27685*R-0.23 := by linarith
  simp only [B,D,zero_mul,add_zero,sub_zero,one_pow,mul_one,div_one]
  nlinarith only [mul_le_mul_of_nonneg_right rad hx2,sq_nonneg (ξ-1.823),hx,
    mul_le_mul_of_nonneg_right ang (sub_nonneg.mpr ht2),
    mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)),
    sq_nonneg (t^2-1/2)]

private lemma poly1 {z : ℝ} (hu : z ≤ 1) :
    0 ≤ ((0.5+0.27685*5)*(1+0.65*z)^2 - 5*0.78^2*z - 0.78*(1-0.65*z))*(1-z)
      + 2*0.78*z*(1+0.65*z) - 0.935*(1+0.65*z)^2 := by
  rcases le_total z (1/2) with h|h
  · nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h),sq_nonneg (z-0.384),h,sq_nonneg z]
  · nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))
      (show 0 ≤ 0.796095625*z-0.3063896875 by linarith),h,hu]

private lemma poly2 {z : ℝ} (hu : z ≤ 1) :
    0 ≤ ((0.5+0.27685*7)*(1+1*z)^2 - 7*1^2*z - 1*(1-1*z))*(1-z)
      + 2*1*z*(1+1*z) - 0.95*(1+1*z)^2 := by
  rcases le_total z (1/2) with h|h
  · nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h),sq_nonneg (z-0.363),h,sq_nonneg z]
  · nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu))
      (show 0 ≤ 2.43795*z-0.955125 by linarith),h,hu]


private lemma angular {R L b c m t : ℝ} (hc : 0 ≤ c) (hb : b^2 ≤ 4*0.27685*c)
    (hr : L ≤ R) (ht : t^2 ≤ 1)
    (h : 0 ≤ ((0.5+0.27685*L)*(1+c*t^2)^2 - L*b^2*t^2 - b*(1-c*t^2))*(1-t^2)
      + 2*b*t^2*(1+c*t^2) - m*(1+c*t^2)^2) :
    m ≤ (0.5+0.27685*R-R*(B b c t)^2-D b c t)*(1-t^2)+2*B b c t*t := by
  have hp : 0 < 1+c*t^2 := by positivity
  have hz : 0 ≤ 0.27685*(1+c*t^2)^2-b^2*t^2 := by
    nlinarith only [sq_nonneg (1-c*t^2),mul_le_mul_of_nonneg_right hb (sq_nonneg t)]
  unfold B D
  field_simp
  nlinarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hz) (sub_nonneg.mpr ht)]

private lemma medium {R : ℝ} (hl : 5 ≤ R) (hu : R ≤ 7) : Test R (0.5+0.27685*R) 0.54 0.78 0.65 := by
  intro ξ t hx ht
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have h := angular (by norm_num) (by norm_num) hl ht2 (poly1 ht2)
  have rad : 0.396 ≤ 0.5+0.27685*R-R*0.54^2 := by linarith
  nlinarith only [h,sq_nonneg (ξ-1.162),hx,
    mul_le_mul_of_nonneg_right rad (show 0 ≤ ξ^2-1 by nlinarith)]

private lemma large {R : ℝ} (hl : 7 ≤ R) : Test R (0.5+0.27685*R) 0.526 1 1 := by
  intro ξ t hx ht
  have ht2 : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
  have h := angular (by norm_num) (by norm_num) hl ht2 (poly2 ht2)
  have rad : 0.5 ≤ 0.5+0.27685*R-R*0.526^2 := by linarith
  nlinarith only [h,sq_nonneg (ξ-1),hx,
    mul_le_mul_of_nonneg_right rad (show 0 ≤ ξ^2-1 by nlinarith)]

private noncomputable def U (p : X) (i : Fin 3) (x : X) := inner ℝ (e i) (x-p)/‖x-p‖
private noncomputable def T (p q : X) (R : ℝ) (x : X) := (‖x-p‖-‖x-q‖)/R
private noncomputable def W (p q : X) (R a b c : ℝ) (i : Fin 3) (x : X) :=
  (a-B b c (T p q R x))*U p i x + (a+B b c (T p q R x))*U q i x
private noncomputable def J (p q : X) (R a b c : ℝ) (i : Fin 3) (x : X) :=
  (a-B b c (T p q R x))*((1-U p i x^2)/‖x-p‖) +
  (a+B b c (T p q R x))*((1-U q i x^2)/‖x-q‖) -
  D b c (T p q R x)/R*(U p i x-U q i x)^2

private lemma line (x p : X) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => x+t • e i-p) (e i) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x).sub_const p

private lemma dist_jet {x p : X} (h : x ≠ p) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x+t • e i-p‖) (U p i x) 0 := by
  have hp : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have d := (line x p i).norm_sq.sqrt (by simpa using (sq_pos_of_pos hp).ne')
  simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero] at d
  convert d using 1
  rw [U,real_inner_comm]
  field_simp

private lemma unit_jet {x p : X} (h : x ≠ p) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => U p i (x+t • e i)) ((1-U p i x^2)/‖x-p‖) 0 := by
  have hp : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have d := ((hasDerivAt_const (0:ℝ) (e i)).inner ℝ (line x p i)).fun_div (dist_jet h i)
    (by simpa using hp.ne')
  simp only [zero_smul,add_zero,inner_zero_left,real_inner_self_eq_norm_sq,Space.basis.norm_eq_one,one_pow] at d
  convert d using 1 <;> try rfl
  unfold U
  field_simp

variable {R a b c : ℝ} {p q : X}

private lemma jet (hc : 0 ≤ c) {x : X} (hp : x ≠ p) (hq : x ≠ q) (i : Fin 3) :
    HasLineDerivAt ℝ (W p q R a b c i) (J p q R a b c i x) x (e i) := by
  have dt : HasDerivAt (fun t : ℝ => T p q R (x+t • e i)) ((U p i x-U q i x)/R) 0 :=
    ((dist_jet hp i).sub (dist_jet hq i)).div_const R
  have db : HasDerivAt (fun t : ℝ => B b c (T p q R (x+t • e i)))
      (D b c (T p q R x) * ((U p i x-U q i x)/R)) 0 := by
    have d := (dt.const_mul b).fun_div (((dt.pow 2).const_mul c).const_add 1) (by simp only [Pi.pow_apply]; positivity)
    simp only [Pi.pow_apply,zero_smul,add_zero] at d
    convert d using 1 <;> try rfl
    unfold D
    ring
  have d := (((hasDerivAt_const (0:ℝ) a).sub db).mul (unit_jet hp i)).add
    (((hasDerivAt_const (0:ℝ) a).add db).mul (unit_jet hq i))
  simp only [Pi.sub_apply,Pi.add_apply,zero_smul,add_zero] at d
  unfold HasLineDerivAt
  convert d using 1 <;> try rfl
  unfold J
  ring

private lemma unit_abs (p x : X) (i : Fin 3) : |U p i x| ≤ 1 := by
  unfold U
  rw [abs_div,abs_of_nonneg (norm_nonneg _)]
  by_cases h : x = p
  · simp [h]
  rw [div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  simpa using norm_inner_le_norm (𝕜 := ℝ) (e i) (x-p)

private lemma geom (hr : 0 < R) (hd : ‖p-q‖ = R) (x : X) :
    1 ≤ (‖x-p‖+‖x-q‖)/R ∧ |T p q R x| ≤ 1 := by
  rw [le_div_iff₀ hr,one_mul,T,abs_div,abs_of_pos hr,div_le_one hr,← hd]
  exact ⟨by simpa only [norm_sub_rev p x] using norm_sub_le_norm_sub_add_norm_sub p x q,
    by simpa only [sub_sub_sub_cancel_left,norm_sub_rev q p] using abs_norm_sub_norm_le (x-p) (x-q)⟩

private lemma params (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) {t : ℝ} (ht : |t| ≤ 1) :
    |a-B b c t| ≤ 2 ∧ |a+B b c t| ≤ 2 ∧ |D b c t| ≤ 1 := by
  have hn : 1 ≤ 1+c*t^2 := by simp [mul_nonneg hc (sq_nonneg t)]
  have hw : |B b c t| ≤ 1 := by
    rw [B,abs_div,abs_mul,abs_of_pos (by linarith : 0 < 1+c*t^2),div_le_one (by linarith)]
    exact (mul_le_mul hb ht (abs_nonneg _) (by norm_num)).trans (by simpa using hn)
  refine ⟨(abs_sub _ _).trans (by linarith),(abs_add_le _ _).trans (by linarith),?_⟩
  rw [D,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1+c*t^2),div_le_one (by positivity)]
  have h : |1-c*t^2| ≤ 1+c*t^2 := abs_le.mpr (by constructor <;> linarith)
  exact (mul_le_mul hb h (abs_nonneg _) (by norm_num)).trans (by nlinarith)

private lemma W_abs (hr : 0 < R) (hd : ‖p-q‖ = R)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) (i : Fin 3) (x : X) :
    |W p q R a b c i x| ≤ 4 := by
  obtain ⟨hl,hu,_⟩ := params ha hb hc (geom hr hd x).2
  unfold W
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hl (unit_abs p x i) (abs_nonneg _) (by norm_num))
    (mul_le_mul hu (unit_abs q x i) (abs_nonneg _) (by norm_num))).trans (by norm_num)

private lemma J_int (hr : 0 < R) (hd : ‖p-q‖ = R)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) (f : F)
    (ip : Integrable fun x => ‖f x‖^2 / ‖x-p‖) (iq : Integrable fun x => ‖f x‖^2 / ‖x-q‖)
    (i : Fin 3) : Integrable (fun x => J p q R a b c i x * ‖f x‖^2) := by
  apply (((ip.const_mul 2).add (iq.const_mul 2)).add
    ((integrable_norm_sq_schwartz f).const_mul (4/R))).mono'
  · have um (y : X) : Measurable (U y i) := by unfold U; fun_prop
    have tm : Measurable (T p q R) := by unfold T; fun_prop
    have bm : Measurable (fun x => B b c (T p q R x)) := by unfold B; fun_prop
    have dm : Measurable (fun x => D b c (T p q R x)) := by unfold D; fun_prop
    have um₁ := um p
    have um₂ := um q
    unfold J
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  obtain ⟨hl,hu,hj⟩ := params ha hb hc (geom hr hd x).2
  have side (y : X) (m : ℝ) (hm : |m| ≤ 2) :
      |m*((1-U y i x^2)/‖x-y‖)| ≤ 2*(1/‖x-y‖) := by
    have h := unit_abs y x i
    rw [abs_mul,abs_div,abs_of_nonneg (norm_nonneg _)]
    apply mul_le_mul hm _ (by positivity) (by norm_num)
    have hu : (U y i x)^2 ≤ 1 := by nlinarith [sq_abs (U y i x),abs_nonneg (U y i x)]
    exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> nlinarith)) (norm_nonneg _)
  have diff : |U p i x-U q i x| ≤ 2 :=
    (abs_sub ..).trans (by linarith [unit_abs p x i,unit_abs q x i])
  have last : |D b c (T p q R x)/R*(U p i x-U q i x)^2| ≤ 4/R := by
    rw [abs_mul,abs_div,abs_of_pos hr,abs_pow]
    apply (mul_le_mul (div_le_div_of_nonneg_right hj hr.le)
      (pow_le_pow_left₀ (abs_nonneg _) diff 2) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (‖f x‖))]
  unfold J
  apply (mul_le_mul_of_nonneg_right ((abs_sub ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (side p _ hl) (side q _ hu))) last)) (sq_nonneg _)).trans
  exact le_of_eq (by simp only [Pi.add_apply]; ring)

private lemma ae_coord (j : Fin 3) (y : X) :
    ∀ᵐ x : X, inner ℝ (e j) x ≠ inner ℝ (e j) y := by
  have h : ∀ᵐ z : EuclideanSpace ℝ (Fin 3), z j ≠ inner ℝ (e j) y :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).quasiMeasurePreserving.ae
      (p := fun z => z j ≠ inner ℝ (e j) y)
      (Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j (inner ℝ (e j) y))
  simpa only [OrthonormalBasis.repr_apply_apply] using
    (Space.basis (d := 3)).measurePreserving_repr.quasiMeasurePreserving.ae h

private lemma ibp (hc : 0 ≤ c) (i : Fin 3) (f : F)
    (hj : Integrable fun x => J p q R a b c i x * ‖f x‖^2)
    (hw : ∀ x, |W p q R a b c i x| ≤ 4) :
    (∫ x, J p q R a b c i x * ‖f x‖^2) ≤
    (∫ x, W p q R a b c i x ^ 2 * ‖f x‖^2) + (∫ x, ‖dB i f x‖^2) := by
  obtain ⟨j,_,hne⟩ := (Finset.univ : Finset (Fin 3)).exists_mem_ne (by decide) i
  let S := {x : X | inner ℝ (e j) x ≠ inner ℝ (e j) p ∧ inner ℝ (e j) x ≠ inner ℝ (e j) q}
  have hae : ∀ᵐ x : X, x ∈ S := (ae_coord j p).and (ae_coord j q)
  let w := W p q R a b c i
  let d := J p q R a b c i
  let g := S.indicator w
  let k := S.indicator d
  have hgw : g =ᵐ[volume] w := hae.mono fun _ hx => indicator_of_mem hx _
  have hkd : k =ᵐ[volume] d := hae.mono fun _ hx => indicator_of_mem hx _
  have deriv (x : X) : HasLineDerivAt ℝ g (k x) x (e i) := by
    have stay (t : ℝ) : x + t • e i ∈ S ↔ x ∈ S := by
      simp only [S,mem_ofPred,inner_add_right,real_inner_smul_right,
        (Space.basis (d := 3)).orthonormal.2 hne,mul_zero,add_zero]
    by_cases h : x ∈ S
    · have hp : x ≠ p := fun he => h.1 (by rw [he])
      have hq : x ≠ q := fun he => h.2 (by rw [he])
      simpa [HasLineDerivAt,g,k,w,d,stay,h] using jet (R := R) (a := a) (b := b) hc hp hq i
    · simp [HasLineDerivAt,g,k,stay,h,indicator_of_notMem,hasDerivAt_const]
  have wm : Measurable w := by unfold w W B T U; fun_prop
  have im := integrable_norm_sq_schwartz f
  have iw : Integrable (fun x => w x * ‖f x‖^2) := by
    simpa only [mul_comm (w _)] using im.bdd_mul wm.aestronglyMeasurable (ae_of_all _ hw)
  have iw2 : Integrable (fun x => w x ^ 2 * ‖f x‖^2) := by
    simpa only [mul_assoc, ← sq,mul_comm (w _),mul_comm (w _ ^ 2)] using iw.bdd_mul wm.aestronglyMeasurable (ae_of_all _ hw)
  let C := fun x => 2 * inner ℝ (f x) (dB i f x)
  have ic : Integrable C := by
    apply ((im.add (integrable_norm_sq_schwartz (dB i f)))).mono'
    · unfold C
      fun_prop
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by
      simp only [C,Pi.add_apply]
      constructor <;> nlinarith [norm_add_sq_real (f x) (dB i f x),
        norm_sub_sq_real (f x) (dB i f x),sq_nonneg ‖f x+dB i f x‖,sq_nonneg ‖f x-dB i f x‖])
  have icw : Integrable (fun x => w x * C x) := by
    simpa only [mul_comm (w _)] using ic.bdd_mul wm.aestronglyMeasurable (ae_of_all _ hw)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (f := g) (f' := k)
    (g := fun x => ‖f x‖^2) (g' := C)
    (hj.congr (hkd.symm.mul (EventuallyEq.refl _ _)))
    (icw.congr (hgw.symm.mul (EventuallyEq.refl _ _)))
    (iw.congr (hgw.symm.mul (EventuallyEq.refl _ _))) (fun x _ => deriv x)
    (fun x _ => by simpa [C,dB_apply,mul_add] using (show DifferentiableAt ℝ (⇑f) x from f.differentiableAt).hasFDerivAt.norm_sq.hasLineDerivAt (e i))
  have eq : (∫ x, w x * C x) = -(∫ x, d x * ‖f x‖^2) :=
    (integral_congr_ae (hgw.symm.mul (EventuallyEq.refl _ _))).trans
      (h.trans (congrArg Neg.neg (integral_congr_ae (hkd.mul (EventuallyEq.refl _ _)))))
  change (∫ x, d x * ‖f x‖^2) ≤ (∫ x, w x ^ 2 * ‖f x‖^2) + _
  rw [← neg_neg (∫ x, d x * ‖f x‖^2),← eq,← integral_neg,← integral_add iw2 (integrable_norm_sq_schwartz _)]
  apply integral_mono icw.neg (iw2.add (integrable_norm_sq_schwartz _))
  intro x
  have z := sq_nonneg ‖w x • f x + dB i f x‖
  rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left] at z
  dsimp only [C,Pi.neg_apply,Pi.add_apply]
  linarith only [z]

private lemma U_sq {x p : X} (hp : x ≠ p) :
    ∑ i, U p i x^2 = 1 := by
  simp only [U,div_pow,← Finset.sum_div,OrthonormalBasis.sum_sq_inner_right]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)))

private lemma U_pair (hd : ‖p-q‖ = R) (x : X) :
    ∑ i, U p i x*U q i x =
      (‖x-p‖^2+‖x-q‖^2-R^2)/(2*‖x-p‖*‖x-q‖) := by
  have he := norm_sub_sq_real (x-p) (x-q)
  rw [sub_sub_sub_cancel_left,norm_sub_rev q p,hd] at he
  simp only [U,div_mul_div_comm,← Finset.sum_div]
  simp_rw [fun i => real_inner_comm (x-p) (e i)]
  rw [OrthonormalBasis.sum_inner_mul_inner,show ‖x-p‖^2+‖x-q‖^2-R^2 =
    2*inner ℝ (x-p) (x-q) by linarith]
  ring

private lemma sums {x : X} (hp : x ≠ p) (hq : x ≠ q) :
    (∑ i, (J p q R a b c i x - (W p q R a b c i x)^2)) =
    let l := B b c (T p q R x)
    let k := ∑ i, U p i x*U q i x
    (a-l)*(2/‖x-p‖)+(a+l)*(2/‖x-q‖) -
      D b c (T p q R x)/R*(2-2*k) -
      ((a-l)^2+(a+l)^2+2*(a-l)*(a+l)*k) := by
  let l := B b c (T p q R x)
  have ws (i : Fin 3) : (W p q R a b c i x)^2 =
      (a-l)^2*U p i x^2 + (a+l)^2*U q i x^2 + 2*(a-l)*(a+l)*(U p i x*U q i x) := by
    unfold W l
    ring
  have ds (i : Fin 3) : (U p i x-U q i x)^2 = U p i x^2 + U q i x^2 - 2*(U p i x*U q i x) := by ring
  simp only [ws,J,ds,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_div,U_sq hp,U_sq hq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold l
  norm_num

variable {P : ℝ}

private lemma algebra {r s : ℝ} (hr : 0 < R) (hu : 0 < r) (hv : 0 < s) (l d : ℝ)
    (h : (P-R*a^2)*(((r+s)/R)^2-1)+2*(a-1)*((r+s)/R)+
      ((P-R*l^2-d)*(1-((r-s)/R)^2)+2*l*((r-s)/R)) ≥ 0) :
    let k := (r^2+s^2-R^2)/(2*r*s)
    2/r+2/s-(4*P/R) ≤
      (a-l)*(2/r)+(a+l)*(2/s)-d/R*(2-2*k)-((a-l)^2+(a+l)^2+2*(a-l)*(a+l)*k) := by
  dsimp only
  field_simp at h ⊢
  linarith only [h]

private lemma local_bound (hr : 0 < R) (hd : ‖p-q‖ = R) (ht : Test R P a b c)
    {x : X} (hp : x ≠ p) (hq : x ≠ q) :
    2/‖x-p‖+2/‖x-q‖-(4*P/R) ≤ ∑ i, (J p q R a b c i x - W p q R a b c i x^2) := by
  rw [sums hp hq]
  dsimp only
  rw [U_pair hd]
  have h := geom hr hd x
  exact algebra hr (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
    _ _ (ht _ _ h.1 h.2)

private lemma form_test (hr : 0 < R) (hd : ‖p-q‖ = R)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c) (ht : Test R P a b c)
    (f : F) (hn : (∫ x, ‖f x‖^2) = 1)
    (ip : Integrable fun x => ‖f x‖^2 / ‖x-p‖) (iq : Integrable fun x => ‖f x‖^2 / ‖x-q‖) :
    (∫ x, ‖f x‖^2 / ‖x-p‖) + (∫ x, ‖f x‖^2 / ‖x-q‖) ≤ kinForm f + 2*P/R := by
  let L := fun i x => J p q R a b c i x * ‖f x‖^2 - W p q R a b c i x^2 * ‖f x‖^2
  have im := integrable_norm_sq_schwartz f
  have ij := J_int hr hd ha hb hc f ip iq
  have hw := W_abs hr hd ha hb hc
  have iw (i) : Integrable (fun x => W p q R a b c i x^2 * ‖f x‖^2) := by
    have wm : Measurable (W p q R a b c i) := by unfold W B T U; fun_prop
    have h := im.bdd_mul (wm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun x => show |W p q R a b c i x^2| ≤ 4^2 by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i x) _))
    simpa only [mul_comm (W p q R a b c i _ ^ 2)] using h
  have il (i) : Integrable (L i) := (ij i).sub (iw i)
  have each (i) : (∫ x, L i x) ≤ ∫ x, ‖dB i f x‖^2 := by
    unfold L
    rw [integral_sub (ij i) (iw i)]
    linarith only [ibp hc i f (ij i) (hw i)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← integral_finsetSum _ (fun i _ => il i)] at sum
  have left := ((ip.const_mul 2).add (iq.const_mul 2)).sub (im.const_mul (4*P/R))
  have h := integral_mono_ae left (integrable_finsetSum Finset.univ (fun i _ => il i))
  have low : (∫ x, (2*(‖f x‖^2/‖x-p‖)+2*(‖f x‖^2/‖x-q‖))-(4*P/R)*‖f x‖^2) ≤
      ∫ x, ∑ i, L i x := by
    apply h
    filter_upwards [ae_coord 0 p,ae_coord 0 q] with x hp hq
    have hpt := local_bound hr hd ht (x := x) (fun he => hp (by rw [he])) (fun he => hq (by rw [he]))
    convert mul_le_mul_of_nonneg_right hpt (sq_nonneg ‖f x‖) using 1
    · simp only [Pi.sub_apply,Pi.add_apply]
      ring
    · simp only [Finset.sum_mul,sub_mul,L]
  have ii : Integrable (fun x => 2*(‖f x‖^2/‖x-p‖)+2*(‖f x‖^2/‖x-q‖)) :=
    (ip.const_mul 2).add (iq.const_mul 2)
  rw [integral_sub ii (im.const_mul _),
    integral_add (ip.const_mul 2) (iq.const_mul 2),integral_const_mul,integral_const_mul,
    integral_const_mul,hn] at low
  unfold kinForm
  rw [show 4*P/R = 2*(2*P/R) by ring] at low
  linarith only [low,sum]

/-- Two-centre lower bound outside the open interval from one to five bohr.
The two integrability hypotheses concern just the Coulomb attractions. -/
theorem exclusion (hr : 0.69 ≤ R) (hd : ‖p-q‖ = R) (hout : R ≤ 1 ∨ 5 ≤ R)
    (f : F) (hn : (∫ x, ‖f x‖^2) = 1)
    (ip : Integrable fun x => ‖f x‖^2 / ‖x-p‖) (iq : Integrable fun x => ‖f x‖^2 / ‖x-q‖) :
    (∫ x, ‖f x‖^2 / ‖x-p‖) + (∫ x, ‖f x‖^2 / ‖x-q‖) ≤ kinForm f + 0.5537 + 1/R := by
  have hp : 0 < R := by linarith
  rw [show kinForm f + 0.5537 + 1/R = kinForm f + 2*(0.5+0.27685*R)/R by field_simp; ring]
  rcases hout with h|h
  · exact form_test hp hd (by norm_num) (by norm_num) (by norm_num) (small hr h) f hn ip iq
  rcases le_total R 7 with hl|hl
  · exact form_test hp hd (by norm_num) (by norm_num) (by norm_num) (medium h hl) f hn ip iq
  · exact form_test hp hd (by norm_num) (by norm_num) (by norm_num) (large hl) f hn ip iq

private lemma radial {k : ℝ} (hk : 0.5 ≤ k)
    (hang : ∀ t : ℝ, t^2 ≤ 1 →
      1 ≤ (R/4+k-R*(B b c t)^2-D b c t)*(1-t^2)+2*B b c t*t) :
    Test R (R/4+k) 0.5 b c := by
  intro ξ t hx ht
  have h := hang t (by nlinarith [sq_abs t,abs_nonneg t])
  nlinarith only [h,sq_nonneg (ξ-1),mul_le_mul_of_nonneg_right hk
    (show 0 ≤ ξ^2-1 by nlinarith)]

private lemma tail_test (hr : 6 ≤ R) : Test R (R/4+0.75) 0.5 1 1 := by
  apply radial (by norm_num)
  intro t ht
  have h : 0 ≤ (1-t^2)*((1.5*t^2-0.5)^2+(R-6)/4*(1-t^2)^2) :=
    mul_nonneg (sub_nonneg.mpr ht) (by have : 0 ≤ R-6 := sub_nonneg.mpr hr; positivity)
  unfold B D
  field_simp
  linarith only [h]

private lemma short_test (hr : 0 < R) (hu : R ≤ 6) :
    Test R (R/4+(1+0.6/R)) 0.5 0.75 0.5 := by
  let k := 1+0.6/R
  let u := min R 2.6
  have hk : 1.1 ≤ k := by
    have hh : 0.1 ≤ 0.6/R := (le_div_iff₀ hr).mpr (by linarith)
    unfold k
    linarith
  have h0 : 0 ≤ u := le_min hr.le (by norm_num)
  have h1 : u ≤ 2.6 := min_le_right ..
  have h2 : u ≤ R := min_le_left ..
  have h3 : 1.75 ≤ k+u/4 := by
    rcases min_choice R 2.6 with h|h
    · change u = R at h
      rw [h]
      unfold k
      field_simp
      nlinarith [sq_nonneg (R-1.5)]
    · change u = 2.6 at h
      linarith
  apply radial (show 0.5 ≤ k by linarith)
  intro t ht
  have z := sub_nonneg.mpr ht
  have w : 0 ≤ 1-0.25*t^2 := by linarith
  have h : 0 ≤ (1-t^2)*((k+u/4-1.75)*(1-t^2) + (2*k-1.875-u/16)*t^2 +
      (k/4+u/16)*t^4 + (R-u)/4*(1-t^2)*(1-0.25*t^2)) := by
    have : 0 ≤ k+u/4-1.75 := by linarith
    have : 0 ≤ 2*k-1.875-u/16 := by linarith
    have : 0 ≤ R-u := by linarith
    have : 0 ≤ k := by linarith
    positivity
  unfold B D
  field_simp
  linarith only [h]

/-- Uniform two-centre form estimate. Beyond six bohr the electronic
correction is bounded by 3/(2R), with no quadratic remainder. -/
theorem form_lower (hr : 0 < R) (hd : ‖p-q‖ = R)
    (f : F) (hn : (∫ x, ‖f x‖^2) = 1)
    (ip : Integrable fun x => ‖f x‖^2 / ‖x-p‖) (iq : Integrable fun x => ‖f x‖^2 / ‖x-q‖) :
    (∫ x, ‖f x‖^2 / ‖x-p‖) + (∫ x, ‖f x‖^2 / ‖x-q‖) ≤
      kinForm f + min 2 (2*(R/4+(if 6 ≤ R then 0.75 else 1+0.6/R))/R) := by
  rw [← min_add_add_left]
  apply le_min
  · have ht : Test R R 1 0 0 := by
      intro ξ t hx ht
      simp only [B,D,zero_mul,zero_div,one_pow,mul_one,sub_self,sub_zero,mul_zero,zero_add]
      nlinarith [mul_nonneg hr.le (show 0 ≤ 1-t^2 by nlinarith [sq_abs t,abs_nonneg t])]
    simpa only [mul_div_cancel_right₀ _ hr.ne'] using
      form_test hr hd (by norm_num) (by norm_num) (by norm_num) ht f hn ip iq
  · by_cases h : 6 ≤ R
    · simp only [h,ite_true]
      exact form_test hr hd (by norm_num) (by norm_num) (by norm_num) (tail_test h) f hn ip iq
    · simp only [h,ite_false]
      exact form_test hr hd (by norm_num) (by norm_num) (by norm_num)
        (short_test hr (le_of_not_ge h)) f hn ip iq

end QM.Schrodinger.HVZ.IonBarta
