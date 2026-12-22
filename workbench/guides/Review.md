# Two indexing checks · 两处读数复核

These are supplements, not claims to be the first to prove either corrected formula. All times and digit lengths below are integers. The two Lean files are self-contained **separately**, in the environment in the [README](../README.md).

## A126726: when is the unshifted formula accidentally true?

Write A(n) for the number of squares with n binary digits (0 has one digit), and B(n) for the integer square root of 2^(n+1) minus that of 2^n. The definitions are those of [A126726](https://oeis.org/A126726) and [A190568](https://oeis.org/A190568). See [chalu72's proof of the shifted formula](https://github.com/lefttosolve2/open-math-agents/issues/148335#issuecomment-7275132472).

For n ≥ 1:

- A(n) = B(n−1) − (−1)^n + [n = 1].
- A(n) = B(n) − (−1)^n **if and only if n is 1 or 6**.

In particular, the [reported check over 2 to 17](https://github.com/lefttosolve2/open-math-agents/issues/148335#issuecomment-7286566028) has one exception. The six-digit squares are 36 and 49; B(6) = 11 − 8 = 3. No value is missing from the list of roots.

For a short way to see why the list ends, put F(n) = floor(2^(n/2)). For n ≥ 2 the difference between the two right-hand sides is F(n+1) − 2F(n) + F(n−1). It is strictly greater than (√2−1)²·2^((n−1)/2) − 2, which is positive for n ≥ 9. For n = 2 through 8 the differences are −1, 2, −1, 2, 0, 2, 1. At n = 1 both 0 and 1 count.

[SquareDigits.lean](../proofs/SquareDigits.lean) takes a different integer-only route. `SquareDigits.verified` classifies the equal consecutive gaps in **every base** b ≥ 2: only (b,n) = (2,6), (3,2). `BinaryCorrection.classification` connects the finite root list using log2 to that square-value model and proves both formulas above. [Signatures and axioms](../evidence/SquareDigits.log).

**中文。** 不是把原式简单判错，而是找全它恰好成立的位置。第 6 位正是容易漏掉的一项；这里也验证了按根计数与按平方值计数等价。

## A290191: two directions on the same frame

See [A290191](https://oeis.org/A290191), the [statement notes](https://github.com/lefttosolve2/open-math-agents/blob/61454c95846dc399b688487629bef2fad823eb49/statements/oeis-a290191.lean), and [chalu72's corrected proof](https://github.com/lefttosolve2/open-math-agents/issues/163096). Fix the orbit on the infinite square lattice from a single live cell. Regard each word as decimal digits. In the central (2n+1)-square at time n, let D read the north-west corner to the centre and let R read the centre to the right.

| n | D | R (including leading zeros) | D − R |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 1 | 10 | 00 | 10 |
| 2 | 111 | 101 | 10 |
| 3 | 1110 | 0011 | 1099 |

From time one onward the four nearest axial neighbours stay dark, the centre alternates, and all other cells stay lit. The row therefore starts with the centre bit, then 0, then n−1 ones. The diagonal starts with n ones followed by the centre bit. Thus for every n ≥ 1,

**D(n) − R(n) = 10^(n−1) + (n mod 2)·(10^n − 1) > 0.**

A replacement for the extraction expression on a square frame of side 2i−1 is `FromDigits[Take[Diagonal[frame], i], 10]` with i = n+1. This is an indexing suggestion, not a test of a Wolfram runtime, its boundary conditions, or the preceding frame generation.

[A290191.lean](../proofs/A290191.lean): `Public673.checked` gives the corrected exponent, and `Public673.discrepancy` proves the difference above. [Signatures and axioms](../evidence/A290191.log). For the separate inverse problem, see [Five probes](../papers/FiveProbes.pdf).

**中文。** 公式下标和程序取格方向是两件事。即使指数改对，取中间行仍会在每一代正时间出错。这里只比较同一个无限格模型上的两条读线。
