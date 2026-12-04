/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.InputDifference
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Flow.DriveContinuity
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.UniformControl

/-!
# Local stability of the coupled force

The explicit force is compared on two trial states, two circulations and two sets of
laboratory data. The difference estimate in L² allows one fewer spatial derivative of
the translated data than an estimate in H¹ would require.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex

private structure FieldDifference (f g : Fn 1) (e : ℝ) : Prop where
  mem : MemL2 (f-g)
  bound : normL2Sq (f-g) ≤ e

private theorem FieldDifference.add {f g p q : Fn 1} {a b : ℝ}
    (h : FieldDifference f g a) (k : FieldDifference p q b) :
    FieldDifference (f+p) (g+q) (2*a+2*b) := by
  have eqn : f+p-(g+q) = (f-g)+(p-q) := by abel
  constructor
  · rw [eqn]
    exact qb_memL2_add h.mem k.mem
  · rw [eqn]
    linarith [paper_aux_normL2Sq_add_le h.mem k.mem, h.bound, k.bound]

private theorem FieldDifference.sub {f g p q : Fn 1} {a b : ℝ}
    (h : FieldDifference f g a) (k : FieldDifference p q b) :
    FieldDifference (f-p) (g-q) (2*a+2*b) := by
  have eqn : f-p-(g-q) = (f-g)-(p-q) := by abel
  constructor
  · rw [eqn]
    exact qb_memL2_sub h.mem k.mem
  · rw [eqn]
    linarith [nx_normL2Sq_sub_le2 h.mem k.mem, h.bound, k.bound]

private theorem l2_scale (a : ℝ) {f : Fn 1} (h : MemL2 f) :
    MemL2 (a • f) ∧ normL2Sq (a • f) = a^2 * normL2Sq f := by
  have eqn k : ‖(a • f) k‖^2 = a^2 * ‖f k‖^2 := by simp [mul_pow, sq_abs]
  exact ⟨(h.mul_left (a^2)).congr (fun k => (eqn k).symm),
    (tsum_congr eqn).trans (tsum_mul_left ..)⟩

private theorem FieldDifference.scale {f g : Fn 1} {e : ℝ} (h : FieldDifference f g e) (a : ℝ) :
    FieldDifference (a • f) (a • g) (a^2 * e) := by
  obtain ⟨m, n⟩ := l2_scale a h.mem
  constructor
  · simpa only [smul_sub] using m
  · rw [← smul_sub, n]
    exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

private theorem FieldDifference.scale_pair {f g : Fn 1} {a b A G k e : ℝ}
    (h : FieldDifference f g e) (hg : MemL2 g) (hG : normL2Sq g ≤ G)
    (ha : a ^ 2 ≤ A) (hab : (a - b) ^ 2 ≤ k) (he : 0 ≤ e) :
    FieldDifference (a • f) (b • g) (2*A*e + 2*k*G) := by
  have eqn : a • f - b • g = a • (f-g) + (a-b) • g := by
    rw [smul_sub, sub_smul]
    abel
  obtain ⟨hm, hn⟩ := l2_scale a h.mem
  obtain ⟨km, kn⟩ := l2_scale (a-b) hg
  constructor
  · rw [eqn]
    exact qb_memL2_add hm km
  · rw [eqn]
    have z := paper_aux_normL2Sq_add_le hm km
    rw [hn, kn] at z
    linarith [mul_le_mul_of_nonneg_left h.bound (sq_nonneg a),
      mul_le_mul_of_nonneg_right ha he, mul_le_mul_of_nonneg_left hG (sq_nonneg (a-b)),
      mul_le_mul_of_nonneg_right hab ((nx_normL2Sq_nonneg g).trans hG)]

variable {N : ℕ} [NeZero N]

/-- A single bound works for varying the current data, circulation and trial state
on any set with bounded mixed norm and bounded squared circulation. -/
theorem numerator_difference {w : Fn 1} (hw : VeeAssumption w) {B M : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {u v : Inputs} {c e : ℝ}, u.Regular c B → v.Regular c B →
      u.Difference v e → 0 ≤ e → ∀ {a b : ℝ}, a^2 ≤ M → b^2 ≤ M → (a-b)^2 ≤ e →
      ∀ {ψ φ : Wf N 1}, MemH12 ψ → MemH12 φ → normH12Sq ψ ≤ M → normH12Sq φ ≤ M →
      normH12Sq (ψ-φ) ≤ e →
      normL2Sq (numerator u.n u.J u.Jt w a ψ - numerator v.n v.J v.Jt w b φ) ≤ C*e := by
  obtain ⟨Q, hQ, stress⟩ := internalForce_lipschitz (N := N) hw
  let D := 2*M + 8*B
  let H := 2*M^2 + 32*M*B
  refine ⟨(1/2:ℝ)^2 * (2*(2*(2*(2+2)+2*(Q*(2*M))) + 2*16*D) + 2*16*H),
    by dsimp [D,H]; positivity, ?_⟩
  intro u v c e hu hv huv he a b ha hb hab ψ φ hψ hφ eψ eφ ed
  obtain ⟨u3, uj, un⟩ := hu.gradients
  obtain ⟨v3, vj, vn⟩ := hv.gradients
  have l3 : FieldDifference (dx (dx (dx u.n))) (dx (dx (dx v.n))) e :=
    ⟨qb_memL2_sub u3.1.memL2 v3.1.memL2, huv.third⟩
  have lt : FieldDifference u.Jt v.Jt e :=
    ⟨qb_memL2_sub hu.jt_hs.memL2 hv.jt_hs.memL2, huv.acceleration⟩
  have lj : FieldDifference (dx u.J) (dx v.J) e :=
    ⟨qb_memL2_sub uj.1.memL2 vj.1.memL2, huv.currentGrad⟩
  have ln : FieldDifference (dx u.n) (dx v.n) e :=
    ⟨qb_memL2_sub un.1.memL2 vn.1.memL2, huv.densityGrad⟩
  obtain ⟨qm, qe⟩ := stress ψ φ hψ hφ
  have lq : FieldDifference (internalForce w ψ) (internalForce w φ) (Q*(2*M)*e) := by
    refine ⟨qm.memL2, (nx_normL2Sq_le_H1 qm).trans (qe.trans ?_)⟩
    calc Q * normH12Sq (ψ-φ) * (normH12Sq ψ + normH12Sq φ) ≤ Q*e*(2*M) := by
           exact mul_le_mul (mul_le_mul_of_nonneg_left ed hQ) (by linarith)
             (add_nonneg (normH12Sq_nonneg' hψ) (normH12Sq_nonneg' hφ)) (mul_nonneg hQ he)
         _ = _ := by ring
  have hsum : (a+b)^2 ≤ 4*M := by nlinarith [sq_nonneg (a-b)]
  have hsquare : (a^2-b^2)^2 ≤ (4*M)*e := by
    calc (a^2-b^2)^2 = (a-b)^2*(a+b)^2 := by ring
         _ ≤ e*(4*M) := mul_le_mul hab hsum (sq_nonneg _) he
         _ = _ := mul_comm ..
  have j := lj.scale_pair vj.1.memL2 ((nx_normL2Sq_le_H1 vj.1).trans vj.2) ha hab he
  have n := ln.scale_pair vn.1.memL2 ((nx_normL2Sq_le_H1 vn.1).trans vn.2)
    (pow_le_pow_left₀ (sq_nonneg _) ha 2) hsquare he
  have h := ((((l3.sub lt).sub lq).add (j.scale 4)).add (n.scale 4)).scale (1/2)
  have z := h.bound
  simp only [smul_smul] at z
  apply z.trans_eq
  dsimp [D,H]
  ring

/-- Both outputs of the feedback, including the current-divergence penalty in the scalar
multiplier, obey the finite-dimensional difference estimate. -/
theorem scalar_rate_difference {w : Fn 1} (hw : VeeAssumption w) {c B M : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {u v : Inputs} {e : ℝ}, u.Regular c B → v.Regular c B →
      u.Difference v e → 0 ≤ e → ∀ {a b : ℝ}, a^2 ≤ M → b^2 ≤ M → (a-b)^2 ≤ e →
      ∀ {ψ φ : Wf N 1}, MemH12 ψ → MemH12 φ → MemHsN 2 ψ → MemHsN 2 φ →
      normH12Sq ψ ≤ M → normH12Sq φ ≤ M → normH12Sq (ψ-φ) ≤ e →
      (u.rate w a ψ - v.rate w b φ)^2 + normL2Sq (u.scalar w a ψ - v.scalar w b φ) ≤ C*e := by
  obtain ⟨K, hK, cmp⟩ := numerator_difference (N := N) hw hB hM
  obtain ⟨Q, hQ, bound⟩ := numerator_bound (N := N) hw hB
  obtain ⟨D, hD, dj⟩ := nx_dj_lip (N := N) (D := 1) (by decide)
  let H := c⁻¹^2 * (Q*(1+2*M)^2)
  let G := 2*c⁻¹^2 * (K+H)
  let P := 2*M+8*B
  let L := 8*D*M
  refine ⟨G + (2*(2*(2*G) + 2*(2+2*4*P)) + 2*L), by dsimp [G,H,P,L]; positivity, ?_⟩
  intro u v e hu hv uv he a b ha hb hab ψ φ hψ hφ h2ψ h2φ eψ eφ ed
  let f := numerator u.n u.J u.Jt w a ψ
  let h := numerator v.n v.J v.Jt w b φ
  let g := divideForce u.n f
  let k := divideForce v.n h
  obtain ⟨fm, _⟩ := bound _ _ _ hu.n_hs hu.n_bound hu.j_hs hu.j_bound hu.jt_hs hu.jt_bound a ψ hψ
  obtain ⟨hm, hq⟩ := bound _ _ _ hv.n_hs hv.n_bound hv.j_hs hv.j_bound hv.jt_hs hv.jt_bound b φ hφ
  have fq := divideForce_spec (summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hu.n_hs))
    fm hc hu.floor
  have hspec := divideForce_spec
    (summable_of_memHs_two (by decide) (memHs_two_of_memHs_four hv.n_hs))
    hm hc hv.floor
  have kh : normL2Sq k ≤ H := by
    apply hspec.2.2.1.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (nx_normL2Sq_le_H1 hm).trans (hq.trans _)
    apply mul_le_mul_of_nonneg_left _ hQ
    exact pow_le_pow_left₀ (by linarith [normH12Sq_nonneg' hφ, sq_nonneg b])
      (by linarith : 1 + normH12Sq φ + b^2 ≤ 1+2*M) _
  have gh : FieldDifference g k (G*e) := by
    refine ⟨qb_memL2_sub fq.1 hspec.1, (divideForce_L2_difference hc hu.n_hs hv.n_hs
      hu.floor hv.floor fm hm).trans ?_⟩
    calc 2*c⁻¹^2 * _ ≤ 2*c⁻¹^2 * (K*e + e*H) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           exact add_le_add (cmp hu hv uv he ha hb hab hψ hφ eψ eφ ed)
             (mul_le_mul uv.density kh (nx_normL2Sq_nonneg _) he)
         _ = _ := by dsimp [G]; ring
  have rate : (u.rate w a ψ - v.rate w b φ)^2 ≤ G*e := by
    have r := pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm (g 0 - k 0)) 2
    rw [sq_abs, Complex.sub_re] at r
    exact r.trans ((gh.mem.le_tsum 0 (fun _ _ => sq_nonneg _)).trans gh.bound)
  have hp := primitive_bound (qb_memHs_zero gh.mem).1
  rw [(qb_memHs_zero gh.mem).2, primitive_sub] at hp
  have dp : FieldDifference (primitive g) (primitive k) (2*(G*e)) :=
    ⟨hp.1.memL2, (nx_normL2Sq_le_H1 hp.1).trans
      (hp.2.trans (mul_le_mul_of_nonneg_left gh.bound zero_le_two))⟩
  obtain ⟨_, uj, un⟩ := hu.gradients
  obtain ⟨_, vj, vn⟩ := hv.gradients
  have jj : FieldDifference (dx u.J) (dx v.J) e :=
    ⟨qb_memL2_sub uj.1.memL2 vj.1.memL2, uv.currentGrad⟩
  have nn : FieldDifference (dx u.n) (dx v.n) e :=
    ⟨qb_memL2_sub un.1.memL2 vn.1.memL2, uv.densityGrad⟩
  have nr := nn.scale_pair vn.1.memL2 ((nx_normL2Sq_le_H1 vn.1).trans vn.2) ha hab he
  have jψ := nx_H11_le_H12 hψ
  have jφ := nx_H11_le_H12 hφ
  obtain ⟨djmem, djle⟩ := dj ψ φ h2ψ h2φ jψ.1 jφ.1
  have jd : FieldDifference (divCurrent ψ) (divCurrent φ) (L*e) := by
    refine ⟨djmem, djle.trans ?_⟩
    have hh : normH11Sq (ψ-φ) ≤ 2*e := by linarith [(nx_H11_le_H12 (hψ.sub hφ)).2]
    have ss : normH11Sq ψ + normH11Sq φ ≤ 4*M := by linarith [jψ.2, jφ.2]
    calc D*normH11Sq (ψ-φ)*(normH11Sq ψ + normH11Sq φ) ≤ D*(2*e)*(4*M) := by
           exact mul_le_mul (mul_le_mul_of_nonneg_left hh hD) ss
             (add_nonneg (normH11Sq_nonneg' ψ) (normH11Sq_nonneg' φ)) (by positivity)
         _ = _ := by dsimp [L]; ring
  have z := ((dp.add (jj.add (nr.scale 2))).sub jd).bound
  simp only [smul_smul] at z
  exact (add_le_add rate z).trans_eq (by dsimp [P]; ring)

end DFT.Continuum.Torus.TimeDependent.Current.Ring
