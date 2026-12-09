/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseHubbardLabels
import QM.ManyBody.Lattice.FluxPhaseSquareTorus

/-!
# Interacting flux on a periodic lattice

Both polar trials of a global minimizer attain the same minimum. Keeping a
prescribed half therefore permits successive folds of a cylinder or torus.

## Main results

* `squareTorus_hubbard_flux_minimum` realizes every canonical plaquette and
  winding product in one minimizer of the half-filled physical Hubbard model.
-/

namespace QM.ManyBody

open Matrix Complex Finset
variable {V q : Type*} [Fintype V] [DecidableEq V] [Fintype q] [DecidableEq q] {M N : ℕ}

private abbrev Mat (V : Type*) := Matrix V V ℂ

/-- A physical state at half filling realizes the least energy over all hopping
phases of the specified magnitudes and all normalized half-filled states. -/
def IsHubbardFluxMinimum (f : Bool × V ≃ Fin (M + M)) (U : V → ℝ) (T H : Mat V) : Prop :=
  H ∈ hoppingModuli T ∧ ∃ Ψ, HalfFilledTrial Ψ ∧
    ∀ B ∈ hoppingModuli T, ∀ Φ, HalfFilledTrial Φ →
      labelledHubbardEnergy f H U Ψ ≤ labelledHubbardEnergy f B U Φ

private lemma min_exists (f : Bool × V ≃ Fin (M + M)) (U : V → ℝ) (T : Mat V) (ht : T.IsHermitian) :
    ∃ H, IsHubbardFluxMinimum f U T H := by
  have hh : Continuous fun p : Mat V × Fock (M + M) => labelledHubbardEnergy f p.1 U p.2 := by
    unfold labelledHubbardEnergy
    apply Complex.continuous_re.comp
    apply continuous_snd.inner
    have hc : Continuous fun T : Mat V => labelledHubbard f T U := by
      unfold labelledHubbard
      apply Continuous.add _ continuous_const
      apply continuous_finsetSum
      intro σ _
      apply continuous_finsetSum
      intro x _
      apply continuous_finsetSum
      intro y _
      exact (continuous_apply_apply x y).smul continuous_const
    have lin : Continuous (toFockCLM (M := M + M)) :=
      (toFockCLM (M := M + M)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact (lin.comp (hc.comp continuous_fst)).clm_apply continuous_snd
  obtain ⟨X, hX⟩ := halfFilledTrial_exists M
  have hn : (hoppingModuli T ×ˢ {Φ : Fock (M + M) | HalfFilledTrial Φ}).Nonempty :=
    ⟨(T, X),⟨ht, fun _ _ => rfl⟩, hX⟩
  obtain ⟨⟨D, Ψ⟩,⟨hD, hΨ⟩, hm⟩ :=
    ((isCompact_hoppingModuli T).prod (halfFilledTrial_compact M)).exists_isMinOn hn hh.continuousOn
  exact ⟨D, hD, Ψ, hΨ, fun B hB Φ hΦ => hm (a := (B, Φ)) ⟨hB, hΦ⟩⟩

private lemma fold_fin (e : Fin N ⊕ Fin N ≃ V) (f : Bool × V ≃ Fin ((N + N) + (N + N)))
    (U : ℝ) {T H : Mat V} (hm : IsHubbardFluxMinimum f (fun _ => U) T H)
    (hc : MirrorBonds (T.submatrix e e)) :
    IsHubbardFluxMinimum f (fun _ => U) T (foldAlong e H) := by
  let B := H.submatrix e e
  let A := B.toBlocks₁₁
  let C := B.toBlocks₂₂
  let r := fun i => B (.inl i) (.inr i)
  let b := fun i => (‖r i‖ : ℂ)
  let g := cutOrbitalEquiv e
  let u := fun _ : V => U
  let Y := foldAlong e H
  let Z := (reflectedHop (-C) r).submatrix e.symm e.symm
  have hB : B.IsHermitian := hm.1.1.submatrix e
  have hmB : MirrorBonds B := hc.of_moduli ⟨hB, fun i j => hm.1.2 (e i) (e j)⟩
  have hA0 (i) : A i i = 0 := hmB.1 (.inl i)
  have hC0 (i) : C i i = 0 := hmB.1 (.inr i)
  have hchart : B = mirrorHop A C r := (mirrorHop_reconstruct hB hmB).symm
  have hy : Y.submatrix e e = mirrorHop A (-A) b := foldAlong_chart e H
  have hz : Z.submatrix e e = mirrorHop (-C) C b := by
    ext i j
    simp [Z, Matrix.submatrix_apply, reflectedHop, b, neg_neg]
  have lift (D : Mat (Fin N ⊕ Fin N)) (hd : D ∈ hoppingModuli B) :
      D.submatrix e.symm e.symm ∈ hoppingModuli T := by
    refine ⟨hd.1.submatrix e.symm, fun i j => ?_⟩
    simpa [B] using (hd.2 (e.symm i) (e.symm j)).trans (hm.1.2 _ _)
  have hyM : Y ∈ hoppingModuli T := lift _ (foldLeft_mem hB hmB)
  have hd : -C ∈ hoppingModuli A :=
    ⟨(hB.submatrix Sum.inr).neg, fun i j => by
      change ‖-B (.inr i) (.inr j)‖ = ‖B (.inl i) (.inl j)‖
      rw [norm_neg, hmB.2.1]⟩
  have hzM : Z ∈ hoppingModuli T := lift _ (reflected_mem hB hmB hd)
  obtain ⟨Ψ, hΨ, hmin⟩ := hm.2
  obtain ⟨Φ, hΦ, he⟩ := exists_relabelled_hubbard_trial f g H u hΨ
  have eh := hubbardEnergy_in_chart e A C r H u (fun _ => U) hchart (fun _ => rfl) (fun _ => rfl) Φ
  obtain ⟨L, R, hL, hR, hr⟩ := hubbard_spatial_reflection A C hA0 hC0 r (fun _ => U) Φ hΦ
  have el := hubbardEnergy_in_chart e A (-A) b Y u (fun _ => U) hy (fun _ => rfl) (fun _ => rfl) L
  have er := hubbardEnergy_in_chart e (-C) C b Z u (fun _ => U) hz (fun _ => rfl) (fun _ => rfl) R
  change spatialHubbardEnergy A (-A) b _ L + spatialHubbardEnergy (-C) C b _ R ≤ _ at hr
  rw [← el, ← er, ← eh] at hr
  obtain ⟨L', hL', el'⟩ := exists_relabelled_hubbard_trial g f Y u hL
  obtain ⟨R', hR', er'⟩ := exists_relabelled_hubbard_trial g f Z u hR
  change labelledHubbardEnergy g Y u L + labelledHubbardEnergy g Z u R ≤
    2 * labelledHubbardEnergy g H u Φ at hr
  rw [he, ← el', ← er'] at hr
  have lower : labelledHubbardEnergy f H u Ψ ≤ labelledHubbardEnergy f Z u R' := hmin _ hzM _ hR'
  have upper : labelledHubbardEnergy f Y u L' ≤ labelledHubbardEnergy f H u Ψ := by linarith
  exact ⟨hyM, L', hL', fun D hD Χ hΧ => upper.trans (hmin D hD Χ hΧ)⟩

private lemma fold_equiv (e : q ⊕ q ≃ V) (f : Bool × V ≃ Fin (M + M))
    (U : ℝ) {T H : Mat V} (hm : IsHubbardFluxMinimum f (fun _ => U) T H)
    (hc : MirrorBonds (T.submatrix e e)) :
    IsHubbardFluxMinimum f (fun _ => U) T (foldAlong e H) := by
  let a := (Fintype.equivFin q).symm
  let g := (a.sumCongr a).trans e
  have hcV := Fintype.card_congr e
  have hcM := Fintype.card_congr f
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_sum] at hcV hcM
  have he : M = Fintype.card q + Fintype.card q := by omega
  subst M
  have hg : MirrorBonds (T.submatrix g g) := by
    refine ⟨fun i => hc.1 ((a.sumCongr a) i), fun i j => hc.2.1 (a i) (a j),
      fun i j hn => hc.2.2 (a i) (a j) (a.injective.ne hn)⟩
  have h := fold_fin g f U hm hg
  have eqf : foldAlong g H = foldAlong e H := by
    ext x y
    obtain ⟨i | i, rfl⟩ := g.surjective x <;> obtain ⟨j | j, rfl⟩ := g.surjective y <;>
      simp [foldAlong, foldLeft, reflectedHop, mirrorHop, g, Matrix.submatrix_apply,
        Matrix.toBlocks₁₁, diagonal_apply]
  rwa [eqf] at h

/-- The interacting even cylinder realizes all square products and its periodic winding. -/
theorem squareCylinder_hubbard_flux_minimum {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : Bool × (FluxAxis n × Y) ≃ Fin (M + M)) (U : ℝ)
    (T : Mat (FluxAxis n × Y)) (ht : T.IsHermitian)
    (hs : ∀ k, MirrorBonds (T.submatrix (fluxAxisChart Y k) (fluxAxisChart Y k))) :
    ∃ H, IsHubbardFluxMinimum f (fun _ => U) T H ∧
      (∀ y : Y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      ∀ x, ∀ y z : Y, CanonicalProduct 1 (plaquetteProduct H x (x + 1) y z) := by
  obtain ⟨X, hX⟩ := min_exists f (fun _ => U) T ht
  exact squareCylinder_of_folds hX (fun _ h => h.1.1) (fun _ h k => fold_equiv _ f U h (hs k))

/-- A single half-filled Hubbard minimizer on the even square torus realizes both
winding phases and all plaquette phases. The uniform interaction is any real number. -/
theorem squareTorus_hubbard_flux_minimum {n m : ℕ}
    (f : Bool × (FluxAxis n × FluxAxis m) ≃ Fin (M + M)) (U : ℝ)
    (T : Mat (FluxAxis n × FluxAxis m)) (ht : T.IsHermitian)
    (hx : ∀ k, MirrorBonds (T.submatrix (fluxAxisChart _ k) (fluxAxisChart _ k)))
    (hy : ∀ k, MirrorBonds (T.submatrix (fluxSecondChart k) (fluxSecondChart k))) :
    ∃ H, IsHubbardFluxMinimum f (fun _ => U) T H ∧
      (∀ y, CanonicalProduct n (windingProduct (fluxRow H y))) ∧
      (∀ x, CanonicalProduct m (windingProduct (fluxColumn H x))) ∧
      ∀ x y, CanonicalProduct 1 (plaquetteProduct H x (x + 1) y (y + 1)) := by
  obtain ⟨X, hX⟩ := min_exists f (fun _ => U) T ht
  exact squareTorus_of_folds hX (fun _ h => h.1.1) (fun _ h k => fold_equiv _ f U h (hx k))
    (fun _ h => fold_equiv _ f U h (hy _))

end QM.ManyBody
