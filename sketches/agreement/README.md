# The three-quarter threshold

[Paper](Agreement.pdf) · [Source](Agreement.tex) · [Structural Lean file](Agreement.lean) · [Four-bit Lean file](Fourth.lean) · [Kernel replays](verified.json)

Take the outer product of two independent uniform N-vectors over the integers modulo 2^t. Use linear scalar measurements of the **array** and one globally quadratic answer polynomial. For high-bit prediction read the high bit of that polynomial. This is not a lower bound on unrestricted decoding.

* For each fixed t ≥ 3 the limiting full-output agreement threshold is t / 2^(t−1). For the highest bit it is 3/4 at t = 3 and 21/32 at t = 4. These rates are achievable to exponentially small error from row and column sums. At t = 5 the top-bit rate is 37/64, using an additional row and column; see the supplement.
* A fixed improvement above any of these thresholds requires at least N^(√2−o(1)) readings. There is a zero-error quadratic answer at N^(√2+o(1)) readings. For full answers and the three- and four-bit thresholds, (2) controls the polar inner rank, including for nonhomogeneous answers.
* The proof invokes a polynomial inverse theorem for binary tensors and [Arithmetic tensor geometry](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf). The integral projection is applied to a digit of a restricted mixed tensor, **not** to noisy measurements. See pp. 3–8.

## Supplement: bounded templates for every fixed precision

[Finite-template theorem](Transfer.pdf) · [Source](Transfer.tex) · [Five-bit Lean file](Fifth.lean) · [Sharp finite steps](FifthSharp.lean) · [Five-bit counts](fifth-bit.json) · [Actual input law](fifth-actual.json)

The best limiting subcritical high-bit accuracy is computable to within 2^(1−d) using a finite game in two d-vectors and two scalars. Its predictions can be realized to vanishing error with 2dN readings. At five bits the separate affine maxima suggest 39/64; the coupled optimization rules this out, giving **37/64 exactly**. Row and column sums alone with the basic rule give 9/16; adding one designated row and one column achieves 37/64. Run `python fifth_bit.py` to reproduce the scalar counts and lower example. The minimum dimension of an optimal template in (S1) is two, not a general lower bound on the number of row and column projections.

The new short proof on pp. 8–10 uses a two-coordinate square and a uniform translate of the sixteen odd units. `FifthSharp.lean` proves the mixed square bound, the 576/1024 unit-orbit cap for arbitrary quadratic offsets, the witness's weighted table and the polynomial identity under stated assumptions. The 4,194,304 orbit terms remain in `fifth_bit.py` as an independent check. Run `python fifth_actual.py` to see the exact finite-width success probabilities from the factor distribution, not the limiting game. Conversion to the template and the probability argument are on paper.

## Evidence and scope

The 34 original checked declarations cover isolation in a matrix pencil, difference and slope identities under stated hypotheses, and finite counts, including the simultaneous four-bit optimum. The analytic inverse theorem and geometry are cited inputs; the restriction dichotomy, Fourier transfer, asymptotic statements and communication application are written proofs. They are not certified end-to-end by Lean.

Run `python agreement.py` and `python fourth_bit.py` with no extra packages. Compare JSON with [full-output counts](agreement.json) and [fourth-bit counts](fourth-bit.json). The latter independently checks all 16,384 parity/slope/intercept tuples, 256 pairs of sums, and exact success under the factor law at five widths. Finite rates may exceed the limiting threshold.

Related: [communication](../communication/Communication.pdf) and [unrestricted polynomial decoding](../moment/Moment.pdf).

## Local replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a disposable copy:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+, standard library. The script checks the pinned version and source digest, compiles in a fresh temporary directory, and checks the transitive axioms of selected declarations including eleven separate audit statements. If leanchecker is unavailable you may omit `--checker leanchecker`; the supplied `verified.json` includes this extra kernel replay.

## Credit

Research by felayerlatos with OpenAI Codex (literature search, mathematical exploration, writing, code, verification).

Agent: codex · Model: gpt-6.3-astra · Reasoning effort: persistent
