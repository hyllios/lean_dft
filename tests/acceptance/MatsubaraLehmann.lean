import QM.Finite.Matsubara

/-!
# Acceptance (lean_dft#1, C4): Lehmann representation and high-frequency tail

Specification: `SPEC.md` §4. With `K φ_k = E_k φ_k` (orthonormal), `p_k = e^{-βE_k} / Σ_m e^{-βE_m}`
and `e^{iωβ} = ζ`, `ω ≠ 0`:

  `G(iω) = Σ_{k,l} (p_k - ζ p_l) ⟨φ_k|A|φ_l⟩ ⟨φ_l|B|φ_k⟩ / (iω - (E_l - E_k))`,

and `iω G(iω) → ⟨A B⟩ - ζ ⟨B A⟩` as `|ω| → ∞` along frequencies with `e^{iωβ} = ζ`.
-/

open QM.Finite

open QM QM.Finite Matrix Complex Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Lehmann representation at Matsubara frequencies** (M4), in any orthonormal eigenbasis and for
any statistics factor `ζ` with `e^{iωβ} = ζ`. -/
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
    (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))
    {β : ℝ} (hβ : 0 < β) {ζ : ℂ} {ω : ℝ} (hω : Complex.exp (I * ω * β) = ζ) (hω0 : ω ≠ 0)
    (A B : Matrix d d ℂ) :
    matsubaraTransform K β ζ A B ω =
      ∑ k, ∑ l, (((Real.exp (-β * E k) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ) -
          ζ * ((Real.exp (-β * E l) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ)) *
        ((star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))) *
          (star (WithLp.ofLp (b l)) ⬝ᵥ (B *ᵥ WithLp.ofLp (b k)))) /
        (I * ω - ((E l : ℂ) - E k)) :=
  matsubaraTransform_eq_sum hK b hb hβ hω hω0 A B

/-- **High-frequency tail** (M5): `iω G(iω) → ⟨A B⟩ - ζ ⟨B A⟩` along any sequence of Matsubara
frequencies of statistics `ζ` with `|ω_n| → ∞`. -/
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    {ω : ℕ → ℝ} (hω : ∀ n, Complex.exp (I * ω n * β) = ζ) (hω0 : ∀ n, ω n ≠ 0)
    (hωt : Tendsto (fun n => |ω n|) atTop atTop) (A B : Matrix d d ℂ) :
    Tendsto (fun n => I * ω n * matsubaraTransform K β ζ A B (ω n)) atTop
      (𝓝 (trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A)))) :=
  tendsto_mul_matsubaraTransform hK hβ hω hω0 hωt A B
