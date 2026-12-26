# Verification status

Independent AI reviews re-derived the mathematics, compared the theorem statements with the paper and tested the counts using separately written programs. One of them compiled the Lean file from a clean copy and read the axiom reports. No human expert or journal has reviewed this work.

## Lean 4.19.0

Residual.lean imports Std. The definitions use natural numbers on the common integer lattice. Zero has width zero. The mixed and equal-width statements allow arbitrary d,e with at least one zero, covering both directions and equality. The two subtraction cases use addition equations to avoid truncated differences.

| Statement | Scope |
|---|---|
| both_iff, budget_iff | For each integer magnitude, both faithful errors fit r bits iff the magnitude fits p+r bits. The same condition characterizes the grid of upward probabilities for the magnitude. |
| faithful, stochastic | Uniform sharp threshold on M. Arbitrary normalized widths a,b,c ≥ 2, p ≥ 1 and r ≥ 0. |
| odd_exact, nearest_exact | Equal widths p ≥ 3, all aligned shifts. Each gives a necessary and sufficient width bound for every residual under the specified mode. |
| faithful_equal, stochastic_equal | At p ≥ 3 the round-to-odd width formula also gives the uniform faithful width and the number of bits in the event-count test. |
| windows | One-word corollaries for round-to-odd and nearest, p ≥ 3. |
| twoBit | Round-to-odd and nearest with p = 2 at every shift, including the two exceptions. |

The stochastic predicate requires an integer from zero to 2^r giving the right probability by cross multiplication. The paper interprets the count as a sampling rule on uniform strings. Sign, binary rescaling, correspondence with adjacent floats, normalized parity and tie rules, the leading-exponent conversion, the least mixed budget as a bit length, the faithful and random-bit windows, the p = 2 specialization of their column, sharpness on positive inputs alone and the numerical format table are paper deductions. The source includes examples at the lower binary16/binary32 boundary and a specific p = 3 input. Neither theorems nor tests address hardware range, a procedure for recovery or priority.

The file asks Lean to print axioms for the ten statements above. The clean build reported only propext, Classical.choice and Quot.sound for each of them. The file contains no sorry, no native_decide and no axiom of its own.

Four deliberately wrong versions of the file were each rejected by Lean. They used a mixed bound of 2^(p+r) + 1, a nearest width of 2p − 1 for k > 2p, a nearest window reaching k = p + 1, and the opposite parity rule for round-to-odd.

## Executable checks

Run `python3 check.py` and compare with [expected.txt](expected.txt). The small-format oracle generates representable integers by doubling a scale, locates neighbors by binary search, counts residual widths after removing trailing zeros, and reduces the stochastic probability by a greatest common divisor. It covers both relative signs, a,b,c from 2 through 4, head p from 1 through 6 and k from −5 through 11, plus equal width 5 from −5 through 12. Global sign is redundant. The individual-mode formulas are checked on the 69 equal-width grids with p ≥ 2. A second check uses positive witnesses at p = 3 through 32, 53, 64 and 113.

The PDF was compiled from paper.tex with pdfLaTeX.
