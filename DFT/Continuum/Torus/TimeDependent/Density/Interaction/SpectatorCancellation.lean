/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.InteractionStress
import DFT.Continuum.Torus.TimeDependent.Density.Interaction.Stress

/-! # Cancellation of spectator pairs in the full interaction stress (TeX 721–726) -/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus
open Complex
open scoped ComplexConjugate
variable {D N : ℕ} [NeZero N]

private noncomputable def component (m : Mom D) (a b A B : Wf N D) : ℂ :=
  (kSq m : ℂ) * rhoBil a B m + rhoBil (qbDm m a) B m - rhoBil A (qbDm m b) m

private theorem directional_mem (m : Mom D) {a : Wf N D} (ha : MemHsN 1 a) :
    MemL2N (qbDm m a) := by
  apply qb_memL2N_qbDm
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (bracket_pos _).le (sq_nonneg _))
    (fun r => ?_) ha
  simpa only [pow_one] using mul_le_mul_of_nonneg_right
    (add_le_add_right (kSq_le_kSqN r 0) 1) (sq_nonneg ‖a r‖)

private theorem marginal_sum {ι : Type*} [Fintype ι] {x : Wf N D} (hx : MemL2N x)
    (y : ι → Wf N D) (hy : ∀ i, MemL2N (y i)) (m : Mom D) :
    rhoBil x (∑ i, y i) m = ∑ i, rhoBil x (y i) m ∧
    rhoBil (∑ i, y i) x m = ∑ i, rhoBil (y i) x m := by
  have hs {f g : Wf N D} (hf : MemL2N f) (hg : MemL2N g) :
      Summable fun r => conj (f r) * g (Function.update r 0 (r 0 + m)) := by
    simpa only [update_zero_add] using summable_pairS hf hg (Pi.single 0 m)
  constructor
  · simp only [rhoBil, Finset.sum_apply, Finset.mul_sum, Summable.tsum_finsetSum fun i _ => hs hx (hy i)]
  · simp only [rhoBil, Finset.sum_apply, map_sum, Finset.sum_mul,
      Summable.tsum_finsetSum fun i _ => hs (hy i) hx, Finset.mul_sum]

-- Reindexing particle pairs expands the finite sums and Fourier pairings in this identity.
set_option maxHeartbeats 2000000 in
private theorem spectator {V : Fn D} (hV : VeeAssumption V) {a b : Wf N D}
    (ha : MemHsN 1 a) (hb : MemHsN 1 b) {j k : Fin N} (hjk : j < k) (hj : j ≠ 0)
    (m : Mom D) : component m a b (nePair j k V a) (nePair j k V b) = 0 := by
  obtain ⟨C,hC,hform⟩ := hV.voFormBound
  have hk : k ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.pos_iff_ne_zero.mpr hj).trans hjk)
  let S := shiftFirst (N := N) m
  have hs : MemL2N (fun r => qbDm m b (S r)) :=
    (S.summable_iff (f := fun r => ‖qbDm m b r‖^2)).2 (directional_mem m hb)
  have sym := ne_pair_sym hV.real hV.even hV.summable_sq hC hform hjk ha hs
  have hpair := (ne_pair_bound hV.real hV.even hV.summable_sq hC hform hjk hb).1
  have hsA {f : Wf N D} (hf : MemL2N f) :
      Summable fun r => conj (f r) * nePair j k V b (S r) := by
    simpa only [S,shiftFirst,Equiv.coe_fn_mk,update_zero_add] using
      summable_pairS hf hpair (Pi.single 0 m)
  have commute (r : Fin N → Mom D) :
      nePair j k V (fun z => qbDm m b (S z)) r =
        (kDot m (r 0 + m) : ℂ) * nePair j k V b (S r) := by
    simp only [nePair, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    let v := Function.update (Function.update r j (r j-q)) k (r k+q)
    have hv0 : v 0 = r 0 := by simp [v,hk.symm,hj.symm]
    have he : S v = Function.update (Function.update (S r) j (S r j-q)) k (S r k+q) := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp [S,shiftFirst,hk.symm,hj.symm,hv0]
      · by_cases hi' : i = k
        · subst i
          simp [S,shiftFirst,v,hk]
        · by_cases hi'' : i = j
          · subst i
            simp [S,shiftFirst,v,hj,ne_of_lt hjk]
          · simp [S,shiftFirst,v,hi,hi',hi'']
    change V q * ((kDot m (S v 0) : ℂ) * b (S v)) = _
    have hz : S v 0 = r 0 + m := by simp [S,shiftFirst,hv0]
    rw [hz,he]
    ring
  have val (r : Fin N → Mom D) :
      conj (a r) * nePair j k V (fun z => qbDm m b (S z)) r =
      (kSq m : ℂ) * (conj (a r) * nePair j k V b (S r)) +
        conj (qbDm m a r) * nePair j k V b (S r) := by
    rw [commute,fb_kDot_add_self]
    simp only [qbDm,map_mul,conj_ofReal,ofReal_add]
    ring
  have id := sym.2.2
  change (∑' r, conj (a r) * nePair j k V (fun z => qbDm m b (S z)) r) =
    ∑' r, conj (nePair j k V a r) * qbDm m b (S r) at id
  rw [tsum_congr val, ((hsA (memL2N_of_memHsN ha)).mul_left _).tsum_add (hsA (directional_mem m ha)),
    tsum_mul_left] at id
  unfold component rhoBil
  change _ + _ - (N : ℂ) * (∑' r, conj (nePair j k V a r) * qbDm m b (S r)) = 0
  rw [← id]
  dsimp only [S,shiftFirst,Equiv.coe_fn_mk]
  ring

private theorem perm_density (π : Equiv.Perm (Fin N)) (hπ : π 0 = 0) (f g : Wf N D) (m : Mom D) :
    rhoBil (permWf π f) (permWf π g) m = rhoBil f g m := by
  unfold rhoBil
  congr 1
  rw [← (fbPermEquiv (D := D) π).tsum_eq (fun r =>
    conj (f r) * g (Function.update r 0 (r 0+m)))]
  refine tsum_congr fun r => ?_
  have hi : π.symm 0 = 0 := (Equiv.symm_apply_eq _).2 hπ.symm
  simp [permWf,ne_fbPermEquiv_apply,Function.update_comp_equiv,hi,hπ]

private theorem active {V : Fn D} (hV : VeeAssumption V) {a b : Wf N D}
    (ha : MemHsN 1 a) (hb : MemHsN 1 b) {stat : Bool} (hsa : IsSymm stat a) (hsb : IsSymm stat b)
    {k : Fin N} (hk : 0 < k) (m : Mom D) :
    component m a b (nePair 0 k V a) (nePair 0 k V b) = (N : ℂ) * qVee V a b m := by
  have h01 := ne_one_ne_zero_of_lt hk
  obtain ⟨π,h0,h1⟩ := ne_exists_perm (ne_of_lt hk) h01
  let ε : ℂ := if stat then ((Equiv.Perm.sign π : ℤ) : ℂ) else 1
  have hε : conj ε * ε = 1 := by
    dsimp [ε]
    split_ifs
    · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    · simp
  have perm (f : Wf N D) (h : IsSymm stat f) : permWf π f = ε • f := funext (h π)
  have permD (f : Wf N D) (h : IsSymm stat f) : permWf π (qbDm m f) = ε • qbDm m f := by
    funext p
    simp only [permWf,qbDm,Function.comp_apply,h0,h π,Pi.smul_apply,smul_eq_mul]
    change _ * (ε * f p) = ε * (_ * f p)
    ring
  have permV (f : Wf N D) (h : IsSymm stat f) : permWf π (nePair 0 k V f) = ε • vonOp V f := by
    rw [← ne_vonOp_perm V f h0 h1,perm f h]
    funext p
    simp only [vonOp,Pi.smul_apply,smul_eq_mul,← tsum_mul_left]
    exact tsum_congr fun q => by ring
  have cancel (f g : Wf N D) : rhoBil (ε • f) (ε • g) m = rhoBil f g m := by
    unfold rhoBil
    congr 1
    refine tsum_congr fun r => ?_
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    linear_combination (conj (f r) * g (Function.update r 0 (r 0 + m))) * hε
  have rep (f g u v : Wf N D) (hf : permWf π f = ε • u) (hg : permWf π g = ε • v) :
      rhoBil f g m = rhoBil u v m := by rw [← perm_density π h0 f g m, hf, hg, cancel]
  unfold component
  rw [rep a _ _ _ (perm a hsa) (permV b hsb), rep _ _ _ _ (permD a hsa) (permV b hsb),
    rep _ _ _ _ (permV a hsa) (permD b hsb)]
  exact (interaction_commutator h01 hV ha hb m).symm

-- Reindexing particle pairs expands the finite sums and Fourier pairings in this identity.
set_option maxHeartbeats 1200000 in
/-- The paper's full-interaction stress agrees with the single-pair expression, for two
H¹ states in the same exchange sector and every Fourier mode. -/
theorem qFullInteraction_eq_qVee {V : Fn D} (hV : VeeAssumption V)
    {a b : Wf N D} (ha : MemHsN 1 a) (hb : MemHsN 1 b) {fermionic : Bool}
    (hsa : IsSymm fermionic a) (hsb : IsSymm fermionic b) :
    qFullInteraction V a b = fun m => -2 * (N : ℂ) * ((N : ℂ) - 1) * qVee V a b m := by
  classical
  funext m
  obtain ⟨C,hC,hform⟩ := hV.voFormBound
  let P (jk : Fin N × Fin N) (f : Wf N D) : Wf N D := if jk.1 < jk.2 then nePair jk.1 jk.2 V f else 0
  have sumP (f : Wf N D) : veeAct V f = ∑ jk, P jk f := by
    funext r
    rw [ne_veeAct_eq_sum, Finset.sum_apply,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      by_cases h : j < k <;> simp [P,h]
  have hp (jk) (f : Wf N D) (hf : MemHsN 1 f) : MemL2N (P jk f) := by
    dsimp only [P]
    split_ifs with h
    · exact (ne_pair_bound hV.real hV.even hV.summable_sq hC hform h hf).1
    · simp [MemL2N]
  have hpair (j k : Fin N) : component m a b (P (j,k) a) (P (j,k) b) =
      if j = 0 then (if 0 < k then (N : ℂ) * qVee V a b m else 0) else 0 := by
    by_cases hjk : j < k
    · by_cases hj : j = 0
      · subst j
        simpa [P,hjk] using active hV ha hb hsa hsb hjk m
      · simpa [P,hjk,hj] using spectator hV ha hb hjk hj m
    · by_cases hj : j = 0
      · subst j
        simp [P,hjk,component,rhoBil]
      · simp [P,hjk,hj,component,rhoBil]
  have component_sum : component m a b (veeAct V a) (veeAct V b) =
      ∑ jk : Fin N × Fin N, component m a b (P jk a) (P jk b) := by
    simp only [component,sumP,(marginal_sum (memL2N_of_memHsN ha) _ (fun jk => hp jk b hb) m).1,
      (marginal_sum (directional_mem m ha) _ (fun jk => hp jk b hb) m).1,
      (marginal_sum (directional_mem m hb) _ (fun jk => hp jk a ha) m).2,
      Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type] at component_sum
  simp only [hpair, Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,fb_sum_pos_const] at component_sum
  have hd := directional_pair ha hb (memL2N_veeAct hV ha) (memL2N_veeAct hV hb) m
  unfold component at component_sum
  unfold qFullInteraction
  linear_combination -2 * component_sum + 2 * hd

end DFT.Continuum.Torus.TimeDependent.Density
