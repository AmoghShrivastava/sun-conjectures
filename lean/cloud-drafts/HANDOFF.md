# Handoff notes from the earlier (cloud) Lean session

These are the latest files from a session that had no prebuilt Mathlib. Treat them as drafts.

## Compiled there with no `sorry` (individually, via `lake env lean`; `#print axioms` not run)
- `Defs.lean`: `sunTerm`, `b`, `h`, `R1`, `R0`, `alpha`, `beta`, `tail`, `red`.
- `Finite.lean`: `gosper_certificate`, `b_succ`, `h_succ`, `b_eq`, `sunTerm_succ` (needed by the short proof),
  `sunTerm_eq_red_sub`, `tail_zero`, `sum_sunTerm`, `sum_sunTerm_Icc`.
- `Certificates.lean`: Hermite-reduction identities for the older, longer route (not needed for the short proof).

## Never compiled (imports were not built) - expect a debugging pass
- `Integrals.lean`: Beta integral, `integral_pow_mul_log`, the log-Beta formula
  `integral_pow_mul_one_sub_pow_mul_log`, an interchange lemma.
- `Zeta.lean`: alternating sum of 1/(n+1)^2 from `hasSum_zeta_two`; `integral_log_div_one_add`.
- `Main.lean`: `sun_conjecture_4_23 : HasSum (fun n => sunTerm (n+1)) (-(π^2)/4)` (short proof, T = -1).
- The top-level `Sun423.lean` in the earlier snapshot contained only `import Mathlib`; replace it with imports of the modules.

## Plan used in Main.lean (rational identities checked with sympy)
With k = n+1, x = -1/8, a(t) = 12 + 6(1-t) + 3(1-t)^2 + 3(1-t)^3,
F_n(t) = x^(n+1) * a(t) * t^n * (1-t)^(3n) * log t.
1. Termwise: integral_0^1 F_n = -sunTerm(n+1), from the log-Beta formula at (m, n) = (n, 3n+j), j = 0..3,
   coefficients 12, 6, 3, 3, then `sunTerm_succ`; finish with `field_simp; ring`.
2. Pointwise: for t in (0,1], sum_n F_n(t) = -3 log t/(1+t)  (geometric series, ratio -t(1-t)^3/8,
   using a(t)(1+t) = 3(8 + t(1-t)^3)).
3. Interchange: `intervalIntegral.hasSum_integral_of_dominated_convergence`, bound (1/8)^(n+1) * 24 * |log t|.
4. integral_0^1 log t/(1+t) = -pi^2/12 by termwise integration and `hasSum_zeta_two` (even/odd split).
5. Conclude: sum sunTerm(n+1) = -pi^2/4.

## Mathlib v4.36.0 findings
- `Mathlib.Data.Real.Basic` is deprecated; use `Mathlib.Basic.Real.Basic`.
- `field_simp` may rewrite `3*k-1` as `k*3-1` and then miss a hypothesis `3*k-1 ≠ 0`; supply both forms.
- Bare `rw [harmonic_succ]` / `rw [Nat.factorial_succ]` can hit the wrong instance; pass the argument explicitly,
  or finish with `push_cast [Nat.factorial_succ]; ring`.
- `(harmonic (4*k) : ℝ)` inside an untyped `fun k =>` elaborates k as ℝ; write `fun k : ℕ =>`.
- Worked: `Nat.cast_choose ℝ h` (needs `Mathlib.Data.Nat.Choose.Cast`), `Finset.sum_Ico_add'`, `Finset.range_eq_Ico`.
- Exist in source, not exercised: `intervalIntegral.hasSum_integral_of_dominated_convergence`,
  `MeasureTheory.hasSum_integral_of_summable_integral_norm`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`,
  `intervalIntegral.intervalIntegrable_log'`, `hasSum_geometric_of_abs_lt_one`, `hasSum_zeta_two`,
  `HasSum.even_add_odd`, `Real.hasDerivAt_mul_log`, `integral_Ioc_eq_integral_Ioo`.
- Real-valued polynomial defs need `noncomputable def`.
