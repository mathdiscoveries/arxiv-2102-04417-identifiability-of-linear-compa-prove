# Formalization Barriers and Scope Boundaries (`DividingEdgeCounterexample`)

## Outside-Lean Barriers: 0

All **5/5** compared statements (`C1`–`C5` in `Challenge.lean`) are
proved unconditionally in pure-kernel Lean 4 (`DividingEdgeCounterexample` / `Solution.lean`)
with `0 sorry`, `0 native_decide`, `0` external hypotheses, and Lean's three standard axioms
`{propext, Quot.sound, Classical.choice}` only:

- `C1` (`DividingEdgeCounterexample.strong_connectivity_and_polynomial_degrees`)
- `C2` (`DividingEdgeCounterexample.t_divides_parent_jacobian_det`)
- `C3` (`DividingEdgeCounterexample.base_n6_exact_certificates`)
- `C4` (`DividingEdgeCounterexample.counterexample_family_all_n_ge_6`)
- `C5` (`DividingEdgeCounterexample.dividing_edge_field_degree_bound`)

## Scope Boundaries Recorded

1. **Two-input counterexamples vs. single-input restriction:** The exhibited family refutes
   the unrestricted statement of Conjecture 2.20 of Chan, Johnston, Shiu, Sobieska, and Spinner
   (`arXiv:2102.04417v2`, p. 8) using two inputs `{U, V}`, one output `{O}`, and one leak `{T}`
   for every size `n = 6 + k ≥ 6`. The single-input restriction (`|In| = 1`) of Conjecture 2.20
   is not addressed by these counterexamples and remains separate.
2. **Valid attachment pairs:** Each additional vertex `w` (`n = 6 + k`) attaches via two distinct
   base vertices `{src1, src2} ⊆ {U, B, O, S, V, T}` other than `{B, O}` and `{S, T}` (13 valid
   unordered pairs) and returns to `U` or `V` (26 attachment choices per step).
3. **Coefficient-map identifiability:** Following Chan et al. (`arXiv:2102.04417v2`) and Gross,
   Meshkat, and Shiu (`arXiv:1709.10013`), generic local identifiability is formalized via
   full generic rank of the input-output coefficient map Jacobian over `ℚ(rates)` together with
   explicit real local injectivity on open dense full-measure subsets of both rate space `ℝ^m`
   and the strictly positive orthant `ℝ_{>0}^m`.

4. **Question 3.4 of Gross, Meshkat and Shiu** (arXiv:1709.10013v3, Section 3)
   retains the single collocated input and output of their Theorem 3.1.
   The family here addresses the broader conjecture of Chan and coauthors.
5. **Degree and fibers.** In the C5 comment, p means q + 1, so the formal
   conclusion is rank J_G < q. The degree argument uses classical ramification
   theory ([Stacks Project](https://stacks.math.columbia.edu/tag/0EXQ)).
   The family specialization over the complex numbers and the generic finite
   fiber explanation are written deductions, outside the five compared statements.
