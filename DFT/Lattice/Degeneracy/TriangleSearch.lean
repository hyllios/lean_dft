/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.Degeneracy.Triangle

/-!
# The two constrained searches on a symmetry line of the fermion triangle

In configuration order 12, 13, 23 the three moduli are w, r, w.
The internal Hamiltonian includes the same additive offset as `triangle`.

## Main results

* `real_search` gives the real pure minimum, including the switch of signs.
* `ensemble_search` gives the convexified energy, also attained by one complex vector.
* `supporting_fields` classifies the potentials in the gauge where the first site is zero.
-/

namespace DFT.Lattice.Degeneracy.TriangleLine

noncomputable section
open Matrix DFT.Scope DFT.Lattice.HK DFT.Lattice.KohnSham QM.Finite

abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def line (w r : ℝ) : Vec := ![w^2 + r^2, 2*w^2, w^2 + r^2]

variable {w r : ℝ}

private lemma pdens (x : Vec) : triangle.densPure x = DFT.Lattice.HK.dens occ3 x := by
  unfold triangle
  exact latticeScope_densPure _ _ _

private lemma mdens (G : Mat) : triangle.dens G = ensDens occ3 G := by
  unfold triangle
  exact latticeScope_dens _ _

private lemma formula (x : Vec) :
    expv triangle.H0 x = 3 * (x ⬝ᵥ x) + (x 0 - x 1 + x 2)^2 := by
  rw [expv_eq_qf]
  change qf H0tri x = _
  simp [qf, H0tri, mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma signs {a b c : ℝ} (ha : a^2 = w^2) (hb : b^2 = r^2) (hc : c^2 = w^2)
    (hw : 0 ≤ w) (hr : 0 ≤ r) :
    min (r^2) ((2*w-r)^2) ≤ (a-b+c)^2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h | h <;> rw [h] <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h | h <;> rw [h] <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h | h <;> rw [h] <;>
    apply min_le_iff.mpr <;> first | left; nlinarith | right; nlinarith

private lemma pure_trial {a : ℝ} (ha : a^2 = w^2) (hn : 2*w^2+r^2 = 1) :
    ![w,r,a] ∈ unitVecs ∧ triangle.densPure ![w,r,a] = line w r := by
  rw [pdens, mem_unitVecs_iff]
  constructor
  · norm_num [dotProduct, Fin.sum_univ_three]
    nlinarith
  · funext i
    fin_cases i <;> norm_num [DFT.Lattice.HK.dens, occ3, line, Fin.sum_univ_three] <;> linarith

theorem real_search (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) :
    triangle.Fp (line w r) = ((3 + min (r^2) ((2*w-r)^2) : ℝ) : EReal) := by
  have up (a : ℝ) (ha : a^2 = w^2) :
      triangle.Fp (line w r) ≤ ((3 + (w-r+a)^2 : ℝ) : EReal) := by
    obtain ⟨hu,hd⟩ := pure_trial ha hn
    have hl := triangle.Fp_le hu
    rw [hd, formula, mem_unitVecs_iff.mp hu, mul_one] at hl
    exact hl
  apply le_antisymm
  · rcases le_total (r^2) ((2*w-r)^2) with h|h
    · rw [min_eq_left h, show r^2 = (w-r+ -w)^2 by ring]
      exact up (-w) (by ring)
    · rw [min_eq_right h, show 2*w-r = w-r+w by ring]
      exact up w rfl
  · obtain ⟨hu,hd⟩ := pure_trial (a := w) rfl hn
    obtain ⟨x,hx,he,hf⟩ := triangle.Fp_attained ⟨_,hu,hd⟩
    rw [hf, formula, mem_unitVecs_iff.mp hx, mul_one, EReal.coe_le_coe_iff]
    rw [pdens] at he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    norm_num [DFT.Lattice.HK.dens, occ3, line, Fin.sum_univ_three] at h0 h1 h2
    exact add_le_add_right (signs (by linarith) (by linarith) (by linarith) hw hr) _

private lemma populations {G : Mat} (hd : triangle.dens G = line w r) :
    G 0 0 = w^2 ∧ G 1 1 = r^2 ∧ G 2 2 = w^2 := by
  rw [mdens] at hd
  have h0 := congrFun hd 0
  have h1 := congrFun hd 1
  have h2 := congrFun hd 2
  norm_num [ensDens, occ3, line, Fin.sum_univ_three] at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma measure (G : Mat) (h0 : G 0 0 = w^2) (h1 : G 1 1 = r^2) (h2 : G 2 2 = w^2) :
    triangle.dens G = line w r := by
  rw [mdens]
  funext i
  fin_cases i <;> norm_num [ensDens, occ3, line, Fin.sum_univ_three, h0, h1, h2] <;> ring

private lemma trace_cost (G : Mat) :
    trv triangle.H0 G = 3 * G.trace + qf G ![1,-1,1] := by
  change trv H0tri G = _
  simp [trv, trace, Matrix.mul_apply, qf, mulVec, dotProduct, H0tri, Fin.sum_univ_three]
  ring

/-- Two real parts of a single complex preparation, with t the common real end amplitude. -/
def trial (w r t : ℝ) : Mat :=
  !![w^2, r*t, 2*t^2-w^2; r*t, r^2, r*t; 2*t^2-w^2, r*t, w^2]

theorem two_vectors (t s : ℝ) (hs : t^2+s^2 = w^2) :
    trial w r t = vecMulVec ![t,r,t] ![t,r,t] + vecMulVec ![s,0,-s] ![s,0,-s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [trial, vecMulVec] <;> nlinarith

theorem trial_cost (hn : 2*w^2+r^2 = 1) {t : ℝ} (ht : t^2 ≤ w^2) :
    trial w r t ∈ densMats ∧ triangle.dens (trial w r t) = line w r ∧
    trv triangle.H0 (trial w r t) = 3 + (r-2*t)^2 := by
  have ht1 : (trial w r t).trace = 1 := by
    norm_num [trace, trial, Fin.sum_univ_three]
    linarith
  refine ⟨⟨?_,ht1⟩,measure _ rfl rfl rfl,?_⟩
  · have hs : t^2 + Real.sqrt (w^2-t^2)^2 = w^2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr ht)]
      ring
    rw [two_vectors _ _ hs]
    simpa using (posSemidef_vecMulVec_self_star ![t,r,t]).add
      (posSemidef_vecMulVec_self_star ![Real.sqrt (w^2-t^2),0,-Real.sqrt (w^2-t^2)])
  · rw [trace_cost, ht1]
    simp [qf, mulVec, dotProduct, trial, Fin.sum_univ_three]
    ring

private lemma positive {G : Mat} (h : G ∈ densMats) (x : Vec) : 0 ≤ qf G x := by
  simpa [qf] using h.1.dotProduct_mulVec_nonneg x

private lemma empty {G : Mat} (h : G ∈ densMats) (i : Fin 3) (hz : G i i = 0) :
    ∀ j, G j i = 0 := by
  have h0 : G *ᵥ Pi.single i 1 = 0 :=
    h.1.dotProduct_mulVec_zero_iff.mp (by simp [hz])
  intro j
  simpa using congrFun h0 j

/-- A sum of two nonnegative terms when r ≥ 2w. -/
theorem triangle_squares (G : Mat) (w r : ℝ) :
    2*r*w*qf G ![1,-1,1] + 2*(r-2*w)*(r*(G 0 0 + G 2 2) - w*G 1 1) =
    qf G ![r,-2*w,r] + r*(r-2*w)*qf G ![1,0,-1] := by
  simp [qf, mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma scaled_lower {G : Mat} (hg : G ∈ densMats) (hr : 0 ≤ r) (h : 2*w ≤ r) :
    0 ≤ r*w*qf G ![1,-1,1] + (r-2*w)*(r*(G 0 0 + G 2 2) - w*G 1 1) := by
  have hh := add_nonneg (positive hg ![r,-2*w,r])
    (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr h)) (positive hg ![1,0,-1]))
  rw [← triangle_squares] at hh
  linarith

private lemma lower (hw : 0 ≤ w) (hr : 0 ≤ r) {G : Mat} (hg : G ∈ densMats)
    (hd : triangle.dens G = line w r) :
    3 + (max 0 (r-2*w))^2 ≤ trv triangle.H0 G := by
  rw [trace_cost, hg.2, mul_one]
  apply add_le_add_right
  rcases le_or_gt r (2*w) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    exact positive hg _
  rw [max_eq_right (sub_nonneg.mpr h.le)]
  obtain ⟨h0,h1,h2⟩ := populations hd
  rcases hw.eq_or_lt with he|hp
  · subst w
    have hz := empty hg 0 (by simpa using h0)
    have hy := empty hg 2 (by simpa using h2)
    have heq (i j : Fin 3) : G i j = G j i := hg.1.isHermitian.apply j i
    simp [qf, mulVec, dotProduct, Fin.sum_univ_three, hz, hy, h1, heq 0 1, heq 2 1]
  · have hh := scaled_lower hg hr h.le
    rw [h0,h1,h2] at hh
    apply le_of_mul_le_mul_left _ (mul_pos (show 0 < r by linarith) hp)
    linarith

private lemma best (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) :
    trial w r (min w (r/2)) ∈ densMats ∧ triangle.dens (trial w r (min w (r/2))) = line w r ∧
    trv triangle.H0 (trial w r (min w (r/2))) = 3 + (max 0 (r-2*w))^2 := by
  have he : r - 2*min w (r/2) = max 0 (r-2*w) := by
    rcases le_total w (r/2) with h|h
    · rw [min_eq_left h,max_eq_right (by linarith)]
    · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  rw [← he]
  exact trial_cost hn (pow_le_pow_left₀ (le_min hw (by positivity)) (min_le_left _ _) 2)

theorem ensemble_search (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) :
    triangle.Fe (line w r) = ((3 + (max 0 (r-2*w))^2 : ℝ) : EReal) := by
  obtain ⟨hg,hd,he⟩ := best hw hr hn
  have hu := triangle.Fe_le hg
  rw [hd,he] at hu
  refine le_antisymm hu ?_
  obtain ⟨G,hG,hρ,hf⟩ := triangle.Fe_attained ⟨_,hg,hd⟩
  rw [hf,EReal.coe_le_coe_iff]
  exact lower hw hr hG hρ

/-- Complex pure states encoded by their real and imaginary parts. -/
theorem complex_search (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) :
    IsLeast {e : ℝ | ∃ x y : Vec, x ⬝ᵥ x + y ⬝ᵥ y = 1 ∧
        triangle.densPure x + triangle.densPure y = line w r ∧
        expv triangle.H0 x + expv triangle.H0 y = e}
      (3 + (max 0 (r-2*w))^2) := by
  have pair (x y : Vec) :
      let G := vecMulVec x (star x) + vecMulVec y (star y)
      G.trace = x ⬝ᵥ x + y ⬝ᵥ y ∧
      triangle.dens G = triangle.densPure x + triangle.densPure y ∧
      trv triangle.H0 G = expv triangle.H0 x + expv triangle.H0 y := by
    simp only [triangle.dens_add, triangle.dens_pure, trv_add_right, trv_pure]
    simp [trace_vecMulVec]
  constructor
  · let t := min w (r/2)
    let s := Real.sqrt (w^2-t^2)
    have ht : t^2 ≤ w^2 := pow_le_pow_left₀ (le_min hw (by positivity)) (min_le_left _ _) 2
    have hs : t^2+s^2 = w^2 := by rw [Real.sq_sqrt (sub_nonneg.mpr ht)]; ring
    obtain ⟨hg,hd,he⟩ := best hw hr hn
    obtain ⟨hn',hd',he'⟩ := pair ![t,r,t] ![s,0,-s]
    simp only [star_trivial, ← two_vectors t s hs] at hn' hd' he'
    exact ⟨_,_,hn'.symm.trans hg.2, hd'.symm.trans hd, he'.symm.trans he⟩
  · rintro _ ⟨x,y,hxy,hd,rfl⟩
    obtain ⟨ht,hd',he⟩ := pair x y
    rw [← he]
    exact lower hw hr ⟨(posSemidef_vecMulVec_self_star x).add
      (posSemidef_vecMulVec_self_star y), ht.trans hxy⟩ (hd'.trans hd)

private lemma transfer (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1)
    {v : Vec} {G : Mat} (hg : triangle.IsEnsGS v G) (hd : triangle.dens G = line w r) :
    triangle.IsEnsGS v (trial w r (min w (r/2))) := by
  obtain ⟨ht,hρ,he⟩ := best hw hr hn
  refine ⟨ht, le_antisymm ?_ (triangle.E_le_trv _ ht)⟩
  rw [← hg.2, triangle.trv_ham, triangle.trv_ham, hd, hρ, he]
  exact add_le_add_left (lower hw hr hg.1 hd) _

private lemma field_matrix (V W : ℝ) :
    triangle.ham ![0,V,W] = !![4+V,-1,1;-1,4+W,-1;1,-1,4+V+W] := by
  unfold triangle
  rw [latticeScope_ham]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hamN, H0tri, occ3, Fin.sum_univ_three]; ring

private lemma field_cost (G : Mat) (V W : ℝ) :
    trv (triangle.ham ![0,V,W]) G =
      trv triangle.H0 G + V*(G 0 0 + G 2 2) + W*(G 1 1 + G 2 2) := by
  rw [triangle.trv_ham, mdens]
  simp [dotProduct, ensDens, occ3, Fin.sum_univ_three]
  ring

/-- All potentials in the gauge where the first site energy vanishes. -/
def Fields (w r V W : ℝ) : Prop :=
  W = 0 ∧ 0 < w ∧
    (if r = 0 then V ≤ 0 else if r ≤ 2*w then V = 0 else r*w*V = (r-2*w)*(r+w))

private lemma necessary (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) (V W : ℝ)
    (hg : triangle.IsEnsGS ![0,V,W] (trial w r (min w (r/2)))) : Fields w r V W := by
  let e := triangle.E ![0,V,W]
  let t := min w (r/2)
  have he : triangle.ham ![0,V,W] * trial w r t = e • trial w r t :=
    IsEnsGS.ham_mul triangle hg
  rw [field_matrix] at he
  have h0 := congrFun (congrFun he 0) 0
  have h1 := congrFun (congrFun he 1) 1
  have h2 := congrFun (congrFun he 2) 2
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, trial] at h0 h1 h2
  have hp : 0 < w := by
    by_contra! h
    have hh := congrFun (congrFun he 0) 1
    have ht : t = 0 := by simp [t, le_antisymm h hw]; positivity
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, trial, ht] at hh
    nlinarith
  have hW : W = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
    linarith
  refine ⟨hW,hp,?_⟩
  subst W
  split_ifs with hz h
  · have hh : e ≤ 3 + V/2 := by
      let x : Vec := ![1/Real.sqrt 2,1/Real.sqrt 2,0]
      have hx : x ∈ unitVecs := by
        rw [mem_unitVecs_iff]
        norm_num [x, dotProduct, Fin.sum_univ_three, ← pow_two]
      have hl := triangle.E_le ![0,V,0] hx
      rw [field_matrix, expv_eq_qf] at hl
      apply hl.trans
      simp [qf, x, mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    have ht : t = 0 := by simp [t,hz,hw]
    rw [ht] at h0
    have ha : e = 3 + V := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
      linarith
    linarith
  · have ht : t = r/2 := min_eq_right (by linarith)
    rw [ht] at h0 h1
    have ha : e = 3 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hz)
      linarith
    rw [ha] at h0
    apply mul_right_cancel₀ (pow_ne_zero 2 hp.ne')
    linarith
  · have ht : t = w := min_eq_left (by linarith)
    rw [ht] at h0 h1
    have ha : (e-3-V)*w = 2*w-r := by
      apply mul_right_cancel₀ hp.ne'
      linarith
    have hb : (e-3)*r = r-2*w := by
      apply mul_right_cancel₀ hz
      linarith
    linear_combination w * hb - r * ha

private lemma sufficient (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) (V W : ℝ)
    (hv : Fields w r V W) :
    triangle.IsEnsGS ![0,V,W] (trial w r (min w (r/2))) := by
  obtain ⟨rfl,hp,hv⟩ := hv
  obtain ⟨ht,hd,he⟩ := best hw hr hn
  refine ⟨ht,le_antisymm ?_ (triangle.E_le_trv _ ht)⟩
  obtain ⟨x,hx,hxe⟩ := triangle.exists_isGS ![0,V,0]
  let G := vecMulVec x (star x)
  have hg : G ∈ densMats := pure_mem_densMats hx
  have heq : triangle.E ![0,V,0] = trv (triangle.ham ![0,V,0]) G :=
    hxe.symm.trans (trv_pure _ _).symm
  rw [heq, field_cost, field_cost, he, trace_cost, hg.2]
  obtain ⟨h0,_,h2⟩ := populations hd
  rw [h0,h2]
  have htr := hg.2
  simp only [trace, diag_apply, Fin.sum_univ_three] at htr
  have hq := positive hg ![1,-1,1]
  split_ifs at hv with hz h
  · subst r
    rw [max_eq_left (by linarith : 0-2*w ≤ 0)]
    have hh : 0 ≤ G 1 1 := hg.1.diag_nonneg
    have hu : G 0 0 + G 2 2 ≤ w^2 + w^2 := by linarith
    linarith [mul_le_mul_of_nonpos_left hu hv]
  · rw [hv, max_eq_left (by linarith : r-2*w ≤ 0)]
    linarith
  · have hs : 2*w < r := not_le.mp h
    rw [max_eq_right (sub_nonneg.mpr hs.le)]
    have hid : r*w*(qf G ![1,-1,1] + V*(G 0 0 + G 2 2) - ((r-2*w)^2 + V*(w^2+w^2))) =
        r*w*qf G ![1,-1,1] + (r-2*w)*(r*(G 0 0 + G 2 2) - w*G 1 1) := by
      linear_combination (G 0 0 + G 2 2 - 2*w^2) * hv + w*(r-2*w) * htr - w*(r-2*w) * hn
    have hh := scaled_lower hg hr hs.le
    rw [← hid] at hh
    have hl := nonneg_of_mul_nonneg_right hh (mul_pos (lt_of_le_of_ne hr (Ne.symm hz)) hp)
    linarith

theorem supporting_fields (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) (V W : ℝ) :
    (∃ G, triangle.IsEnsGS ![0,V,W] G ∧ triangle.dens G = line w r) ↔ Fields w r V W := by
  constructor
  · rintro ⟨G,hg,hd⟩
    exact necessary hw hr hn V W (transfer hw hr hn hg hd)
  · intro h
    exact ⟨_,sufficient hw hr hn V W h,(best hw hr hn).2.1⟩

/-- Exactly the open segment needs a mixture if the vectors must be real. -/
theorem strict_interval (hw : 0 ≤ w) (hr : 0 ≤ r) (hn : 2*w^2+r^2 = 1) :
    triangle.Fe (line w r) < triangle.Fp (line w r) ↔ 0 < r ∧ r < 2*w := by
  rw [ensemble_search hw hr hn, real_search hw hr hn, EReal.coe_lt_coe_iff,
    add_lt_add_iff_left, lt_min_iff]
  rcases le_or_gt r (2*w) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨hr.lt_of_ne (by rintro rfl; norm_num at ha),
        h.lt_of_ne (by intro he; rw [he, sub_self] at hb; norm_num at hb)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨by positivity, pow_pos (sub_pos.mpr hb) 2⟩
  · rw [max_eq_right (sub_nonneg.mpr h.le), show (r-2*w)^2 = (2*w-r)^2 by ring]
    simp [not_lt.mpr h.le]

end
end DFT.Lattice.Degeneracy.TriangleLine
