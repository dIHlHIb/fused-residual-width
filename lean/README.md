# Integer residual widths and fair rounding

By dIHlHIb. AI-generated work with no human or journal review.

Run `sh check-lean.sh` from the package root with Lean 4.19.0. The script builds Residual.lean and Budgets.lean from fresh copies in that order, one process at a time. Both use only the bundled library.

1. In Residual.lean, `Input` is a magnitude in the finer lattice, with normalized significands of widths a,b,c and offsets d,e, one of them zero. `Both` tests the two possible residuals. `Budget` tests whether the upward probability has denominator dividing 2^r.
2. In Budgets.lean, a rule takes x and an unsigned outcome index. The 2^r indices have equal weight. `draw` returns the lower grid point or one step above it. `Unbiased` requires exact inputs to stay exact and the sum of the outputs to equal x·2^r. In `sample_iff`, counting upward outcomes shows necessity. Sending the first m indices upward proves sufficiency. The rule outside the sampled range is irrelevant.
3. `mixed_minimum` characterizes every r for both tasks by the same least width. `positive_sharp` uses one same-sign input defeating all smaller budgets. `equal_budgets` and `faithful_windows` include p=2. `format_table` treats all integer shifts for the five 24-bit rows in the paper.

The integer formalization assumes equiprobable outcomes. It does not verify a random-bit source, floating-point hardware, the signed dyadic reduction or a recovery implementation. See [STATUS.md](../STATUS.md) for the full scope.
