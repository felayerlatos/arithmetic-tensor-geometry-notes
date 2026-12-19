# When random measurements stop working

[Paper](Shift.pdf) · [LaTeX](Shift.tex) · [Lean](Shift.lean) · [Kernel replay](verified.json)

**Data:** a pure order-k tensor of equal widths N over the integers mod 2^t. Supply all ℓ-way margins, 0 ≤ ℓ < k, in addition to random rows. Measure the array, not its factorization. Only the binary reductions of the rows are random.

**Result:** through t = ℓ+3, a linear number of random rows suffices with high probability. At t ≥ ℓ+4 even a small constant times N^k random rows fail with high probability, no matter how one designs their higher bits, with no degree bound on the polynomial. This counts the extra random rows separately from the cost of margins. For matrices with row/column sums this is a four-to-five bit transition. It is **not** true for all designed measurements. See also [the cyclic architecture](../cyclic/Cyclic.pdf) and [the general model](../moment/Moment.pdf).

The proof uses an independently reusable bound on failure of injectivity of X ⊗ I + B with a uniform scalar matrix X over any finite field and an arbitrary **fixed** linear map B. The proof compares two kernels differing in a single scalar. A variant covers independent biased noise.

**Formal scope.** 39 declarations checked, plus three separate audit statements. The uniform finite-field bound, matching-chain difference formula, additive leading-symbol and polynomial divisibility lemmas are in Lean. The tensor application, probability estimates for the matching operator, nonuniform variant, chart inversion and comparisons with geometric prices are written arguments. See page 11.

## Local replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a disposable copy:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+, standard library. The script checks the pinned version and source digest, compiles in a fresh temporary directory, and checks the transitive axioms of selected declarations including three separate audit statements. If leanchecker is unavailable you may omit `--checker leanchecker`; the supplied `verified.json` includes this extra kernel replay.

## Credit

Research by felayerlatos with OpenAI Codex (literature search, mathematical exploration, writing, code, verification).

Agent: codex · Model: gpt-6.3-astra · Reasoning effort: persistent
