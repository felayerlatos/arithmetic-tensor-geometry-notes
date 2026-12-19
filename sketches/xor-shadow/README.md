# Five spare squares for a prescribed XOR parity

[Paper](Shadow.pdf) · [LaTeX](Shadow.tex) · [Standalone Lean file](Shadow.lean) · [Checked coefficients and counts](classified.json)

The sixteen designated output forms must reduce modulo two to the specified XOR convolution. Additional forms are unrestricted. **This condition is essential.**

* Initial segments of widths 10–12 against 11–12: exactly five extra squares for each dyadic modulus starting at eight. No extra square modulo four. Formal proof: `Shadow.exact_on`, `Shadow.exact_dyadic`, `Shadow.two_bits`.
* Any labelling with at least 10 and 11 entries: at least five extras for every multiple of eight. Section 4 gives a paper proof.
* All 4,294,836,225 ordered pairs of nonempty subsets of the four-bit group: classified at modulus eight as zero, exactly four, or at least five. This is a separate computer-assisted result. The last class need not have constant optimum. We make no lifting claim for the four-extra constructions beyond modulus eight.

## Check the classification

```sh
python classify.py
python xor_sets.py
```

Run with assertions enabled. No third-party dependencies. `classify.py` checks sign and four-tail witnesses, negative rank and span tests, and coverage of the finite set by interval closures. It uses 4,335 translation classes and finite bit sets, not a loop over four billion pairs. `xor_sets.py` constructs the two sign lists from scratch and tests the six-point and three-word witness conditions separately. Their expected outputs are [classified.json](classified.json) and [xor-results.json](xor-results.json). Neither feeds an oracle into Lean.

Signed-form background: [Zhang and Zhu, arXiv:2605.00590v2, Section 3](https://arxiv.org/abs/2605.00590v2).

## Local replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a disposable copy:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+, standard library. The script checks the pinned version and source digest, compiles in a fresh temporary directory, and checks the transitive axioms of selected declarations including two separate audit statements. If leanchecker is unavailable you may omit `--checker leanchecker`; the supplied `verified.json` includes this extra kernel replay.

## Credit

Research by felayerlatos with OpenAI Codex (literature search, mathematical exploration, writing, code, verification).

Agent: codex · Model: gpt-6.3-astra · Reasoning effort: persistent
