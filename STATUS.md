# Verification status

Independent AI reviews of the original work re-derived the mathematics, compared the theorem statements with the paper and tested the counts using separately written programs. One of them compiled the Lean file from a clean copy and read the axiom reports. The Budgets.lean extension by dIHlHIb was written with AI assistance. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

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

[Budgets.lean](Budgets.lean) imports Residual.lean. Its additional results are as follows.

| Statement | Scope |
|---|---|
| `sample_iff`, `sampler_iff` | Equivalence of integer event counts to an exact conditional mean over 2^r equally likely outcomes, pointwise and for one input-dependent rule. Exact grid points stay fixed. |
| `mixed_minimum` | Both residuals fit uniformly iff r ≥ bit_length(M−1) minus p, truncated at zero. Exactly the same budgets admit a sampler. |
| `positive_sharp` | One sum of positive terms defeats both tasks for every smaller r. |
| `equal_budgets`, `faithful_windows` | Equal-width faithful and sampling column for every p ≥ 2 and one-word interval 0 ≤ k ≤ 1. |
| `leading_shift`, `format_table` | Shift conversion and all five 24-bit rows for arbitrary integer exponents, including necessity outside the endpoints. |

The paper supplies the signed dyadic interpretation, the neighbor and parity interpretation including ties, and the identification of independent fair-bit strings with equiprobable indices. The nearest-rounding application of the ordinary addition theorem is outside these interval proofs. Neither theorems nor tests address hardware range, a recovery implementation or priority. The paper's abstract and verification section describe Residual.lean alone. Budgets.lean now also proves the bit-length formula, the faithful and sampling windows, the two-bit case of their column, sharpness for positive inputs, the exponent conversion and the format intervals.

Run `sh check-lean.sh` at the package root with Lean 4.19.0. The ten original and eight new dependency reports use only propext, Classical.choice and Quot.sound.

Four deliberately wrong versions of Residual.lean were each rejected by Lean. They used a mixed bound of 2^(p+r) + 1, a nearest width of 2p − 1 for k > 2p, a nearest window reaching k = p + 1, and the opposite parity rule for round-to-odd.

## Executable checks

Run `python3 check.py` and compare with [expected.txt](expected.txt). The small-format oracle generates representable integers by doubling a scale, locates neighbors by binary search, counts residual widths after removing trailing zeros, and reduces the stochastic probability by a greatest common divisor. It covers both relative signs, a,b,c from 2 through 4, head p from 1 through 6 and k from −5 through 11, plus equal width 5 from −5 through 12. Global sign is redundant. The individual-mode formulas are checked on the 69 equal-width grids with p ≥ 2. A second check uses positive witnesses at p = 3 through 32, 53, 64 and 113.

The PDF was compiled from paper.tex with pdfLaTeX.
