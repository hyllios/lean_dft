/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Main
import QM.ManyBody.Torus.Position.Solution
import QM.ManyBody.Torus.Position.Current
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12

/-!
# Theorem 2.6 in position space

`inverse_problem_position` states Theorem 2.6 of arXiv:2611.22942 with the wave functions, the
interaction, the potentials and the densities as functions on `Λ = (ℝ/ℤ)^D` and `Λ^N`. It is
derived from the momentum-space `inverse_problem` through the bridges of
`QM/ManyBody/Torus/Real*.lean` (`posData_densityData`, `posInverseProblem_of_inverseProblem`).

**What is position space and what goes through Fourier coefficients.**
* Position space: the interaction `V_ee = v` (`PosVee`: real, even a.e., `V_ee² ≤ C(1 - Δ)` on
  trigonometric polynomials); `Ψ₀ ∈ L²(Λ^N)` with exchange symmetry a.e. and `‖Ψ₀‖₂ = 1`;
  `Ψ₀ ∈ H² = W^{2,2}` and `Ψ₀ ∈ H¹₂` (`MemH12Pos`: `Ψ₀, |𝒫|²Ψ₀ ∈ W^{1,2}`; by
  `memH12Pos_iff_paper` this is the paper's boxed `D(H₀^{1/2}(1 + |𝒫|)²)` and its energy form);
  `ρ(t), ∂ₜρ(t), ∂ₜ²ρ(t), V(t)` as `L²` functions on `Λ`;
  normalization `∫_Λ ρ(t) = N`; `ρ(0) = ρ_{Ψ₀}` with the marginal `densityFn`; `∂ₜρ(0) = -∇·j_{Ψ₀}`
  in the sense of distributions with the current `currentFn`; `ρ(t) ≥ c` a.e.; `V(t)` real a.e. with
  `∫_Λ V(t) = 0`; the Schrödinger equation with `-Δ` through weak derivatives and the potentials as
  multiplication operators (`IsPosSolution`), its `C¹([0,T]; L²)` part in the normed space `L²`;
  the reproduced density `ρ_{Ψ(t)} = ρ(t)` a.e.
* Fourier coefficients: the time regularity in `H^s` with `s > 0`, i.e. `ρ ∈ 𝒟`
  (`C⁰H⁴ ∩ C¹H² ∩ C²L²`), `V ∈ C⁰([0,T']; H²)` and the `C⁰([0,T]; H²)` part of the solution class.
  The paper defines the `H^s` norms by Fourier coefficients (Notation 2.2), so this is its
  definition; `memHsN_iff_memWs` and `normHsSqN_equiv` identify these norms with Sobolev norms of
  weak derivatives.

"The solution reproduces `ρ`" is read as "some solution in the class of Remark 2.4 has density
`ρ`", as in `InverseProblem`; for an admissible `V` the solution is unique
(`IsPosSolution.unique`), so this is the paper's definite description "the solution".

All definitions and statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib Set
open scoped ComplexOrder

variable {D : ℕ}

/-- **The hypotheses of Theorem 2.6 in position space.** `ψ₀ ∈ L²(Λ^N)`; `ρ, ρ', ρ''` are the
density and its first two time derivatives as curves of `L²` functions on `Λ`.
* `symm`: `Ψ₀(x_{σ(1)}, …, x_{σ(N)}) = ε(σ) Ψ₀(x₁, …, x_N)` a.e. (`ε = sgn` for fermions);
* `mem_H2`, `mem_H12`: `Ψ₀ ∈ H² ∩ H¹₂`; `normalized`: `‖Ψ₀‖₂ = 1`;
* `mem_D`: `ρ ∈ 𝒟` with `∂ₜρ = ρ'`, `∂ₜ²ρ = ρ''` (Fourier-defined `H^s` norms, Notation 2.2);
* `normalization`: `∫_Λ ρ(t, x) dx = N` on `[0,T]`;
* `init_density`: `ρ(0) = ρ_{Ψ₀}` a.e., `ρ_{Ψ₀}(x) = N ∫ |Ψ₀(x, x₂, …)|²`;
* `init_current`: `∂ₜρ(0) = -∇·j_{Ψ₀}` in the sense of distributions, `∫_Λ ∂ₜρ(0) φ = ∫_Λ j·∇φ`,
  `j_{Ψ₀} = 2N Im ∫ conj Ψ₀ ∇_x Ψ₀` with `g a = ∂_{(0,a)} Ψ₀` the weak derivatives;
* `positivity`: `ρ(t) ≥ c > 0` a.e. on `Λ` (with `ComplexOrder`, this includes `ρ(t)` real).

`ρ'` and `ρ''` are side data: `mem_D` forces them to be `∂ₜρ` and `∂ₜ²ρ` on `[0,T]`, and the
conclusion of Theorem 2.6 does not mention them, so assuming `PosData` for some `ρ', ρ''` is the
paper's hypothesis `ρ ∈ 𝒟`. -/
structure PosData (N : ℕ) [NeZero N] (fermionic : Bool) (ψ₀ : TorusL2 (Fin N × Fin D))
    (ρ ρ' ρ'' : ℝ → TorusL2 (Fin D)) (T c : ℝ) : Prop where
  T_pos : 0 < T
  symm : ∀ σ : Equiv.Perm (Fin N),
    Lp.compMeasurePreserving (fun y : UnitAddTorus (Fin N × Fin D) => y ∘ particlePerm σ)
        (measurePreserving_comp_equiv (particlePerm σ)) ψ₀ =
      (if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) • ψ₀
  mem_H2 : MemWs 2 ψ₀
  mem_H12 : MemH12Pos ψ₀
  normalized : ‖ψ₀‖ = 1
  mem_D : InD (fun t => mFourierCoeff (ρ t)) (fun t => mFourierCoeff (ρ' t))
    (fun t => mFourierCoeff (ρ'' t)) T
  normalization : ∀ t ∈ Icc 0 T, ∫ x, ρ t x ∂torusMeasure (Fin D) = N
  init_density : ∀ᵐ x ∂torusMeasure (Fin D), ρ 0 x = (densityFn ψ₀ x : ℂ)
  init_current : ∃ g : Fin D → TorusL2 (Fin N × Fin D),
    (∀ a, HasWeakDerivMulti (Pi.single (0, a) 1) ψ₀ (g a)) ∧
    ∀ φ : (Fin D → ℝ) → ℂ, IsTorusTest φ →
      ∫ x in torusBox (Fin D), ρ' 0 (torusProj x) * φ x =
        ∑ a, ∫ x in torusBox (Fin D), (currentFn ψ₀ (fun b => g b) a (torusProj x) : ℂ) *
          pderiv a φ x
  c_pos : 0 < c
  positivity : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂torusMeasure (Fin D), ((c : ℝ) : ℂ) ≤ ρ t x

/-- Admissible potentials in position space: `V ∈ C⁰([0,T]; H²)` (Fourier-defined norm), `V(t)`
real-valued a.e. and `∫_Λ V(t, x) dx = 0`. -/
def PosAdmissible (V : ℝ → TorusL2 (Fin D)) (T : ℝ) : Prop :=
  ContHs 2 (fun t => mFourierCoeff (V t)) T ∧ ∀ t ∈ Icc 0 T,
    (∀ᵐ x ∂torusMeasure (Fin D), (V t x).im = 0) ∧ ∫ x, V t x ∂torusMeasure (Fin D) = 0

variable {N : ℕ} [NeZero N]

/-- `V` reproduces `ρ` on `[0,T]` from `ψ₀`: the solution `Ψ` of `i∂ₜΨ = H_{V(t)}Ψ`, `Ψ(0) = ψ₀`
(position space, `IsPosSolution`) has density `ρ_{Ψ(t)} = ρ(t)` a.e., for all `t ∈ [0,T]`. -/
def PosReproduces (v : UnitAddTorus (Fin D) → ℂ) (V : ℝ → TorusL2 (Fin D))
    (ψ₀ : TorusL2 (Fin N × Fin D)) (ρ : ℝ → TorusL2 (Fin D)) (T : ℝ) : Prop :=
  ∃ Ψ : ℝ → TorusL2 (Fin N × Fin D), IsPosSolution v V ψ₀ T Ψ ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂torusMeasure (Fin D), (densityFn (Ψ t) x : ℂ) = ρ t x

/-- **The conclusion of Theorem 2.6 in position space**: there are `0 < T' ≤ T` and a unique
admissible `V` on `[0,T']` whose Schrödinger evolution from `ψ₀` reproduces `ρ`. -/
def PosInverseProblem (v : UnitAddTorus (Fin D) → ℂ) (ψ₀ : TorusL2 (Fin N × Fin D))
    (ρ : ℝ → TorusL2 (Fin D)) (T : ℝ) : Prop :=
  ∃ T' ∈ Ioc 0 T, ∃ V : ℝ → TorusL2 (Fin D), PosAdmissible V T' ∧ PosReproduces v V ψ₀ ρ T' ∧
    ∀ V' : ℝ → TorusL2 (Fin D), PosAdmissible V' T' → PosReproduces v V' ψ₀ ρ T' →
      ∀ t ∈ Icc 0 T', V' t = V t

omit [NeZero N] in
/-- `wfToL2 (toWf ψ) = ψ`, for any proof of `MemL2N (toWf ψ)`. -/
theorem wfToL2_toWf' (ψ : TorusL2 (Fin N × Fin D)) (h : MemL2N (toWf ψ)) : wfToL2 (toWf ψ) h = ψ :=
  wfToL2_toWf ψ

/-- `fnToL2 (mFourierCoeff f) = f`, for any proof of square summability. -/
theorem fnToL2_mFourierCoeff (f : TorusL2 (Fin D)) (h : MemL2 (mFourierCoeff f)) :
    fnToL2 (mFourierCoeff f) h = f :=
  ofCoeff_mFourierCoeff f

/-- **`H¹₂` in position space against the paper's definitions** (Definition 2.5, without
`H₀ ≥ 1`): there is `K₀ ≥ 0` such that for `K ≥ K₀` and every `ψ ∈ L²(Λ^N)`, `MemH12Pos ψ`
(`ψ, |𝒫|²ψ ∈ W^{1,2}`) holds iff `ψ ∈ D(H₀^{1/2}(1 + |𝒫|)²)` (the boxed form, primary match:
`(1 + |𝒫|)²ψ ∈ H¹`, the form domain of `H₀ + K`), iff `E_{2,K}(ψ) < ∞` (`sup_M E_{2,K}(Π_M ψ)`
finite, see `memH12_iff_paper`). -/
theorem memH12Pos_iff_paper {Vee : Fn D} (hVee : VeeAssumption Vee) :
    ∃ K₀ ≥ (0 : ℝ), ∀ K ≥ K₀, ∀ ψ : TorusL2 (Fin N × Fin D),
      (MemH12Pos ψ ↔ MemHsN 1 (rgMul (fun P => (1 + √(kSq P)) ^ 2) (toWf ψ))) ∧
      (MemH12Pos ψ ↔
        BddAbove (Set.range fun M : ℕ => energyTwo Vee K (truncN M (toWf ψ)))) := by
  obtain ⟨K₀, hK₀, hp⟩ := memH12_iff_paper (N := N) hVee
  refine ⟨K₀, hK₀, fun K hK ψ => ?_⟩
  have key : MemH12Pos ψ ↔ MemH12 (toWf ψ) := by
    have := memH12Pos_iff (toWf ψ) (memL2N_toWf ψ)
    rwa [wfToL2_toWf'] at this
  exact ⟨key.trans (memH12_iff_domain _), key.trans ((hp K hK).2.2.1 _ (memL2N_toWf ψ))⟩

/-- Bridge for the hypotheses: the position-space data give the momentum-space `DensityData` of
the coefficient functions. -/
theorem posData_densityData (hD : D ≤ 3) {fermionic : Bool} {ψ₀ : TorusL2 (Fin N × Fin D)}
    {ρ ρ' ρ'' : ℝ → TorusL2 (Fin D)} {T c : ℝ} (h : PosData N fermionic ψ₀ ρ ρ' ρ'' T c) :
    DensityData N fermionic (toWf ψ₀) (fun t => mFourierCoeff (ρ t))
      (fun t => mFourierCoeff (ρ' t)) (fun t => mFourierCoeff (ρ'' t)) T c := by
  have hψ2 := memL2N_toWf ψ₀
  have hH2 : MemHsN 2 (toWf ψ₀) :=
    (memHsN_iff_memWs 2 _ hψ2).2 (by rw [wfToL2_toWf']; exact h.mem_H2)
  have hL2 : ∀ t, MemL2 (mFourierCoeff (ρ t)) := fun t => summable_sq_mFourierCoeff (ρ t)
  refine ⟨h.T_pos, ?_, hH2, ?_, ?_, h.mem_D, fun t ht => ?_, fun t ht => ?_, ?_, ?_, h.c_pos,
    fun t ht => ?_⟩
  · exact (isSymm_iff fermionic (toWf ψ₀) hψ2).2 (by rw [wfToL2_toWf']; exact h.symm)
  · exact (memH12Pos_iff _ hψ2).1 (by rw [wfToL2_toWf']; exact h.mem_H12)
  · rw [normL2SqN_toWf, h.normalized, one_pow]
  · refine (isReal_iff_ae _ (hL2 t)).2 ?_
    rw [fnToL2_mFourierCoeff]
    filter_upwards [h.positivity t ht] with y hy
    exact ((Complex.le_def.1 hy).2).symm.trans (by simp)
  · rw [mFourierCoeff_zero_eq_integral]
    exact h.normalization t ht
  · refine ((density_eq_iff_ae (toWf ψ₀) hψ2 _ (hL2 0)).2 ?_).symm
    rw [wfToL2_toWf', fnToL2_mFourierCoeff]
    exact h.init_density.mono fun x hx => hx.symm
  · obtain ⟨g, hg, hw⟩ := h.init_current
    have hiff := neg_divCurrent_iff_weak hH2 g (by rw [wfToL2_toWf']; exact hg) (ρ' 0)
    rw [wfToL2_toWf'] at hiff
    funext m
    exact hiff.2 hw m
  · have h4 := h.mem_D.1.1 t ht
    have hs := summable_of_memHs_two hD (memHs_two_of_memHs_four h4)
    refine (forall_le_pointValue_iff_ae _ hs (hL2 t) c).2 ?_
    rw [fnToL2_mFourierCoeff]
    filter_upwards [h.positivity t ht] with y hy
    simpa using (Complex.le_def.1 hy).1

omit [NeZero N] in
/-- `ContHs` depends only on the values on `[0,T]`. -/
theorem _root_.ForMathlib.ContHs.congr_Icc {s : ℕ} {f g : ℝ → Fn D} {T : ℝ} (hf : ContHs s f T)
    (hfg : ∀ t ∈ Icc 0 T, g t = f t) : ContHs s g T := by
  refine ⟨fun t ht => by rw [hfg t ht]; exact hf.1 t ht, fun t ht => ?_⟩
  refine (hf.2 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [hfg u hu, hfg t ht]

omit [NeZero N] in
/-- `IsSolution` depends only on the values of the potential and the solution on `[0,T]`. -/
theorem _root_.QM.ManyBody.Torus.IsSolution.congr_Icc {Vee : Fn D} {W W' : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} (hT : 0 ≤ T)
    {Ψ Ψ' : ℝ → Wf N D} (h : IsSolution Vee W Ψ₀ T Ψ) (hW : ∀ t ∈ Icc 0 T, W' t = W t)
    (hΨ : ∀ t ∈ Icc 0 T, Ψ' t = Ψ t) : IsSolution Vee W' Ψ₀ T Ψ' := by
  obtain ⟨hC, h0, Ψd, hd, hc, heq⟩ := h
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨hC.congr_Icc hΨ, by rw [hΨ 0 h0T, h0], Ψd, ⟨hd.1, fun t ht => ?_⟩, hc,
    fun t ht => by rw [hW t ht, hΨ t ht]; exact heq t ht⟩
  refine (hd.2 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [hΨ u hu.1, hΨ t ht]

/-- Bridge for the conclusion: the momentum-space conclusion for the coefficient functions gives
the position-space one. No hypothesis on the data (`PosData`) is needed for this direction. -/
theorem posInverseProblem_of_inverseProblem (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ}
    (hv : PosVee v) {ψ₀ : TorusL2 (Fin N × Fin D)} {ρ : ℝ → TorusL2 (Fin D)} {T : ℝ}
    (hinv : InverseProblem (mFourierCoeff v) (toWf ψ₀) (fun t => mFourierCoeff (ρ t)) T) :
    PosInverseProblem v ψ₀ ρ T := by
  classical
  obtain ⟨T', hT', V, ⟨hVc, hVr⟩, ⟨Ψc, hsol, hdens⟩, hU⟩ := hinv
  have hT'0 : 0 ≤ T' := hT'.1.le
  have hL2ρ : ∀ t, MemL2 (mFourierCoeff (ρ t)) := fun t => summable_sq_mFourierCoeff (ρ t)
  -- the potential as functions
  set Vp : ℝ → TorusL2 (Fin D) := fun t =>
    if hV : MemL2 (V t) then fnToL2 (V t) hV else 0 with hVpdef
  have hVp : ∀ t ∈ Icc 0 T', mFourierCoeff (Vp t) = V t := fun t ht => by
    funext m
    simp only [hVpdef, (hVc.1 t ht).memL2, ↓reduceDIte, mFourierCoeff_fnToL2]
  have hVpH2 : ∀ t ∈ Icc 0 T', MemHs 2 (mFourierCoeff (Vp t)) := fun t ht => by
    rw [hVp t ht]; exact hVc.1 t ht
  have hadm : PosAdmissible Vp T' := by
    refine ⟨hVc.congr_Icc hVp, fun t ht => ⟨?_, ?_⟩⟩
    · have := (isReal_iff_ae _ (hVpH2 t ht).memL2).1 (by rw [hVp t ht]; exact (hVr t ht).1)
      rwa [fnToL2_mFourierCoeff] at this
    · rw [← mFourierCoeff_zero_eq_integral, hVp t ht]
      exact (hVr t ht).2
  -- the solution as functions
  set Ψp : ℝ → TorusL2 (Fin N × Fin D) := fun t =>
    if hΨ : MemL2N (Ψc t) then wfToL2 (Ψc t) hΨ else 0 with hΨpdef
  have hΨp : ∀ t ∈ Icc 0 T', toWf (Ψp t) = Ψc t := fun t ht => by
    simp only [hΨpdef, (hsol.1.1 t ht).memL2N, ↓reduceDIte, toWf_wfToL2]
  have hpos : IsPosSolution v Vp ψ₀ T' Ψp :=
    (isPosSolution_iff hD hv hVpH2 ψ₀ Ψp).2 (hsol.congr_Icc hT'0 hVp hΨp)
  have hrep : PosReproduces v Vp ψ₀ ρ T' := by
    refine ⟨Ψp, hpos, fun t ht => ?_⟩
    have hL := (hsol.1.1 t ht).memL2N
    have hd := (density_eq_iff_ae (Ψc t) hL _ (hL2ρ t)).1 (hdens t ht)
    rw [fnToL2_mFourierCoeff] at hd
    have hΨt : Ψp t = wfToL2 (Ψc t) hL := by simp only [hΨpdef, hL, ↓reduceDIte]
    rw [hΨt]
    exact hd
  refine ⟨T', hT', Vp, hadm, hrep, fun V' hV' hrep' t ht => ?_⟩
  -- uniqueness, through the coefficients
  obtain ⟨Ψ', hpos', hdens'⟩ := hrep'
  have hV'2 : ∀ t ∈ Icc 0 T', MemHs 2 (mFourierCoeff (V' t)) := hV'.1.1
  have hadmc : AdmissiblePot (fun t => mFourierCoeff (V' t)) T' := by
    refine ⟨hV'.1, fun t ht => ⟨(isReal_iff_ae _ (hV'2 t ht).memL2).2 ?_, ?_⟩⟩
    · rw [fnToL2_mFourierCoeff]; exact (hV'.2 t ht).1
    · show mFourierCoeff (V' t) 0 = 0
      rw [mFourierCoeff_zero_eq_integral]; exact (hV'.2 t ht).2
  have hrepc : Reproduces (mFourierCoeff v) (fun t => mFourierCoeff (V' t)) (toWf ψ₀)
      (fun t => mFourierCoeff (ρ t)) T' := by
    refine ⟨fun t => toWf (Ψ' t), (isPosSolution_iff hD hv hV'2 ψ₀ Ψ').1 hpos', fun t ht => ?_⟩
    refine (density_eq_iff_ae (toWf (Ψ' t)) (memL2N_toWf _) _ (hL2ρ t)).2 ?_
    rw [wfToL2_toWf', fnToL2_mFourierCoeff]
    exact hdens' t ht
  have hc := hU _ hadmc hrepc t ht
  refine eq_of_mFourierCoeff_eq fun m => ?_
  have := congrFun hc m
  rw [hVp t ht]
  exact this

/-- **Theorem 2.6 (the inverse problem), position-space form.** Let `D ≤ 3`, let `V_ee = v` satisfy
Assumption 2.1 (as a function on `Λ`, without `H₀ ≥ 1`), let `T > 0` and let
`Ψ₀ ∈ H² ∩ H¹₂` be an (anti-)symmetric wave function on `Λ^N` with `‖Ψ₀‖₂ = 1`. Let `ρ ∈ 𝒟` with
`∫_Λ ρ(t) = N`, `ρ(0) = ρ_{Ψ₀}`, `∂ₜρ(0) = -∇·j_{Ψ₀}` and `ρ(t) ≥ c > 0` (`PosData`). Then there
are `0 < T' ≤ T` and a unique real-valued `V ∈ C⁰([0,T']; H²)` with `∫_Λ V(t) = 0` such that the
solution `Ψ` of `i∂ₜΨ = H_{V(t)} Ψ`, `Ψ(0) = Ψ₀`, has density `ρ_{Ψ(t)} = ρ(t)` for all
`0 ≤ t ≤ T'`. -/
theorem inverse_problem_position (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ} (hv : PosVee v)
    {fermionic : Bool} {ψ₀ : TorusL2 (Fin N × Fin D)} {ρ ρ' ρ'' : ℝ → TorusL2 (Fin D)} {T c : ℝ}
    (h : PosData N fermionic ψ₀ ρ ρ' ρ'' T c) : PosInverseProblem v ψ₀ ρ T :=
  posInverseProblem_of_inverseProblem hD hv
    (inverse_problem hD (posVee_veeAssumption hv) (posData_densityData hD h))

private theorem restrict_representation {v : UnitAddTorus (Fin D) → ℂ}
    {ψ₀ : TorusL2 (Fin N × Fin D)} {V ρ : ℝ → TorusL2 (Fin D)} {S T : ℝ}
    (hST : S ≤ T) (hV : PosAdmissible V T) (hρ : PosReproduces v V ψ₀ ρ T) :
    PosAdmissible V S ∧ PosReproduces v V ψ₀ ρ S := by
  have sub : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  obtain ⟨⟨hmem, hcont⟩, hgauge⟩ := hV
  obtain ⟨Ψ, ⟨⟨hψmem, hψcont⟩, hinit, dΨ, hder, hdcont, heq⟩, hdensity⟩ := hρ
  exact ⟨⟨⟨fun t ht => hmem t (sub ht), fun t ht =>
    (hcont t (sub ht)).mono_left (nhdsWithin_mono t sub)⟩, fun t ht => hgauge t (sub ht)⟩,
    Ψ, ⟨⟨fun t ht => hψmem t (sub ht), fun t ht =>
      (hψcont t (sub ht)).mono_left (nhdsWithin_mono t sub)⟩, hinit, dΨ,
      fun t ht => (hder t (sub ht)).mono sub, hdcont.mono sub, fun t ht => heq t (sub ht)⟩,
    fun t ht => hdensity t (sub ht)⟩

/-- An interacting fermionic system and a noninteracting reference reproduce the prescribed
density on a common positive interval. A compatible Slater determinant can serve as `φ₀`. -/
theorem local_kohn_sham_position (hD : D ≤ 3) {v : UnitAddTorus (Fin D) → ℂ} (hv : PosVee v)
    {ψ₀ φ₀ : TorusL2 (Fin N × Fin D)} {ρ ρ' ρ'' : ℝ → TorusL2 (Fin D)} {T c : ℝ}
    (hψ : PosData N true ψ₀ ρ ρ' ρ'' T c) (hφ : PosData N true φ₀ ρ ρ' ρ'' T c) :
    ∃ S ∈ Ioc 0 T, ∃ V Vₛ : ℝ → TorusL2 (Fin D),
      (PosAdmissible V S ∧ PosReproduces v V ψ₀ ρ S) ∧
      (PosAdmissible Vₛ S ∧ PosReproduces 0 Vₛ φ₀ ρ S) := by
  have hzero : PosVee (0 : UnitAddTorus (Fin D) → ℂ) := by
    refine ⟨by simp, by simp, 0, ?_⟩
    intro f hf
    simp
  obtain ⟨T₁, ht₁, V, hV, hρ, _⟩ := inverse_problem_position hD hv hψ
  obtain ⟨T₂, ht₂, Vₛ, hVs, hρs, _⟩ := inverse_problem_position hD hzero hφ
  exact ⟨min T₁ T₂, ⟨lt_min ht₁.1 ht₂.1, (min_le_left _ _).trans ht₁.2⟩, V, Vₛ,
    restrict_representation (min_le_left _ _) hV hρ,
    restrict_representation (min_le_right _ _) hVs hρs⟩

end DFT.Continuum.Torus.TimeDependent.Density
