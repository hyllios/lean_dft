# memory: ForMathlib/Analysis/SpecialFunctions/LogOneAddSqDivSq.lean

## Purpose
- `Real.integral_log_one_add_sq_div_sq`: `∫ s in Ioi 0, log (1 + a²/s²) = π |a|`.
- `Real.integrableOn_log_one_add_sq_div_sq`: the integrand is integrable on `(0, ∞)`.

These turn determinant inequalities into trace-norm inequalities, via `Tr |H| = (1/π) ∫ log det (1 + H²/s²) ds`.

## Decisions & Reasons
- The private antiderivative is `s log(s²+a²) − 2 s log s + 2|a| arctan(s/|a|)`. It is continuous on all of ℝ: `continuous_mul_log` handles the `s log s` term at 0.
- It is evaluated with `integral_Ioi_of_hasDerivAt_of_nonneg`. The limit at ∞ uses the squeeze `0 ≤ s log(1 + a²/s²) ≤ a²/s`.
