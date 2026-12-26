# Exact residual widths for binary fused multiply-add

**dIHlHIb** · [Research note](paper.pdf) · [LaTeX](paper.tex) · [Proof](Residual.lean) · [Verification status](STATUS.md)

[Boldo and Muller](https://doi.org/10.1109/TC.2010.139) recover a nearest-rounded FMA error in two terms. [Boldo, Daumas and Li, Theorem 6](https://arxiv.org/pdf/0708.3722#page=6) give a one-word correction for a particular argument reduction. [Hubrecht, Jeannerod and Muller, Theorem 1](https://www.ac.uma.es/arith2024/papers/Useful%20Applications%20of%20Correctly-Rounded%20Operators%20of%20the%20Form%20ab%20%2B%20cd%20%2B%20e.pdf#page=3) cover nearby products of opposite signs under nearest rounding. [OddDot, Lemma 8](https://arxiv.org/pdf/2612.14038#page=17) recovers a product error with a dependent addend.

Here the addend varies independently. We count the significant bits needed in **one word** to store the exact error of a prescribed rounded head. [Park, Lim and Nagarakatte, §7](https://arxiv.org/pdf/2601.17198#page=8) name the extension of their observations on addition errors to FMA as a potential future direction. They state no specific open problem, and this note does not claim to settle one. It treats only representability of the error. For p ≥ 2 and a p-bit tail the faithful upper bound already follows from their Theorem 1 by splitting a 2p-bit integer into two p-bit blocks. The counting is routine. What this note adds is the complete table of sharp worst cases at each alignment, including separate witnesses for nearest and round-to-odd at equal precision. A literature search found no source that states these optima per shift. Such a search cannot establish priority.

## Exact counts

Write the input magnitudes as A·2ⁱ, B·2ʲ and C·2ˡ with normalized unsigned integer significands of widths a,b,c ≥ 2. The head precision is p ≥ 1. The exact sum is rounded once. Faithful rounding preserves exact values and otherwise chooses either adjacent head. Exponents are unbounded. Put k = l − i − j, d = max(0,−k), e = max(0,k). Up to sign and scale the exact magnitude is |AB·2ᵈ ± C·2ᵉ|. At fixed widths and exponents allow all significands and both signs.

**Mixed precision.** Count significant bits from the first through the last nonzero bit, with zero requiring none. Exclude sign and exponent. At fixed widths and shift, the worst faithful residual over all inputs fits r ≥ 0 bits if and only if

    M = (2^a − 1)(2^b − 1)·2^d + (2^c − 1)·2^e ≤ 2^(p+r).

The least r is max(0, bit_length(M − 1) − p). It is also the minimum fixed budget of fresh independent fair bits for selecting a neighbor with exact conditional mean at each input. [El Arar et al., Remark 3 and §3](https://arxiv.org/pdf/2408.03069#page=6) already relate stochastic rounding to precision p+r. We apply that idea to a single FMA. The [survey’s question about the needs of applications](https://arxiv.org/pdf/2603.06060#page=11) is broader.

Pointwise, both residuals fit r bits exactly when the exact value fits p+r bits. An odd attainable value within one lattice unit of M makes the uniform bound sharp.

**Equal precision.** If a = b = c = p ≥ 3, the least widths are as follows. Round-to-odd preserves exact results and otherwise returns the neighbor with odd normalized significand. Any nearest tie rule gives the same count.

| Shift k | All faithful choices, round-to-odd, or fixed fair bits | Nearest |
|---|---:|---:|
| k < 0 | p − k | p − k − 1 |
| 0 ≤ k ≤ 1 | p | p − 1 |
| 2 ≤ k ≤ p | p + 1 | p |
| p < k < 2p | k + 1 | k |
| k = 2p | 2p | 2p − 1 |
| k > 2p | k | 2p |

One p-bit residual always suffices exactly for **0 ≤ k ≤ 1** under all faithful choices or round-to-odd, and **−1 ≤ k ≤ p** under nearest. At p = 3 and k = 2, the exact 7·7 + 4·4 = 65 rounds to 80 under round-to-odd. Its error 15 requires four bits.

**Two-bit significands.** For a = b = c = p = 2 the faithful and random column still applies. Two individual-mode entries change. Round-to-odd takes two bits at k = −1 and nearest takes one bit at k = 3. The paper and Lean source cover these cases separately.

## Using the test

For leading exponents α = i + a − 1, β = j + b − 1, γ = l + c − 1, use k = γ − α − β + a + b − c − 1. With binary16 significands and a binary32 addend and head, the faithful 24-bit tail interval is −26 ≤ k ≤ 24, equivalently −23 ≤ γ − α − β ≤ 27.

For that binary16 example, the product fits exactly in the head precision. Under **nearest** rounding the [ordinary addition theorem, Property 2.11](https://guillaume.melquiond.fr/doc/23-actanum.pdf#page=21) therefore guarantees a 24-bit tail at **every** shift in this model. The finite interval above is for a guarantee covering both neighbors. A shift outside such an interval means some inputs fail. An individual input can still fit.

Use the counts to size storage for an exact correction once the head is fixed. They count significant bits only. Even when the error fits, computing it exactly can require additional work. For example, in three-bit nearest arithmetic, 7·7 + 4 rounds to 56 with error −3, but 56 − 4 = 52 requires four significant bits.

One use of the equal-precision nearest window is in [ErrFma, Algorithm 4 and the discussion on the next page](https://guillaume.melquiond.fr/doc/23-actanum.pdf#page=43). If the alignment is known to be in that window and the algorithm’s hypotheses hold, including no underflow or overflow, its final Fast2Sum can be replaced by a single addition. The cost of establishing the alignment matters in practice.

## What the Lean source covers

The proofs use integer magnitudes on the common lattice. [Residual.lean](Residual.lean) proves the neighbor-distance and event-count criteria, the sharp mixed threshold, the equal-width individual-mode counts including the two-bit exceptions, and the round-to-odd and nearest windows for p ≥ 3.

[Budgets.lean](Budgets.lean) proves the least mixed bit-length formula. It constructs an unbiased neighbor choice on equiprobable indices 0 through 2^r−1 and proves necessity for every such rule. A single positive addition witnesses all smaller budgets at each alignment. The faithful and sampling counts and one-word windows include p = 2. All five mixed-format rows in the paper are proved for both shift and leading-exponent intervals. See the [Lean guide](lean/README.md) and [statement list](STATUS.md).

The signed dyadic reduction, interpretation of neighboring floats, parity and ties at binade boundaries, and the physical interpretation of independent fair bits remain on paper. The ErrFma application uses a published algorithm and its hypotheses. No implementation or hardware range is verified.

## Reproduce

Run the following in this directory with Python 3.9 or newer. The standard library suffices.

    python3 check.py

The program checks 707,232 signed cases by explicitly constructing adjacent floats on small grids. It separately checks 7,880 instances of the witnesses, prints the counts for p = 24 and computes the mixed intervals in the paper. See [expected output](expected.txt). To check the general proofs with Lean 4.19.0 and Std run the following.

    sh check-lean.sh

## Limits and review

This gives storage and fixed random-bit bounds. It does not give a fast error-recovery algorithm or optimize variable-length sampling. It assumes one exact product-plus-add followed by one rounding. Check range and available significands separately before applying the result to finite hardware formats. Mixed-width optimality for each individual rounding mode is outside the result.

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews covered the original proofs, programs and Residual.lean. The extension by dIHlHIb also used AI assistance. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed this work.

Code is under MIT and text and data under CC BY 4.0. See [LICENSE](LICENSE).
