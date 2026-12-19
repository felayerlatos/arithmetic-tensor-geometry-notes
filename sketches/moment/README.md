# How many bits force a quadratic shadow?

[Paper](Moment.pdf) · [LaTeX](Moment.tex) · [Finite rings](Window.lean) · [Dyadic thresholds](Moment.lean) · [Kernel replay](verified.json)

The input is an array promised to be a single pure tensor. Neither the factors nor a pivot are supplied. A fixed linear map measures the array and **one polynomial** in the measurements must output its sum of squares. No bound on decoder degree or size is assumed for lower bounds.

* Among finite commutative rings with identity the smallest cardinality forcing superlinear polynomial sketch width on two equal growing blocks is **27**. The ring of integers modulo 27 does; the field of 27 elements does not. More generally, for fixed k ≥ 2 equal blocks, local rings of odd residue characteristic have exponent √k exactly when the maximal ideal has nonzero square, and otherwise linear width.
* For a finite local ring, two ideals give general lower and upper exponents (Theorem 1). They agree in particular if the nilpotency index is at most one more than the residue field size. The sharp result then uses the maximal ideal squared, not just characteristic or cardinality.
* For dyadic matrices of side N: one measurement modulo 2; linear width from 2 through 4 bits; exponent √2 from 7 bits on. **We leave unrestricted degree at 5 and 6 bits open.** Seven is the sharp threshold of the *two-direction extraction test*, not a claim of a sharp general transition.
* With arbitrary recovery instead of polynomial decoding, two N-row blocks suffice and are optimal for the entire square pure matrix over any prime-power integer ring. The cyclic packet gives a homogeneous identity, including nonunits. Do not use valuation-based rescaling as a polynomial step.

## What is proved where

The paper invokes preprints for geometry and crossing; see §§6–9 and the bibliography. The odd-residue proof uses ordinary field prices. Only the dyadic integral comparison uses arithmetic tensor geometry. The rank factors need not be integral: it is the total after division that lifts the target modulo two.

The two Lean files cover finite results including the order bound, mixed null-coefficient ideal in the short-radical regime, cyclic identity under stated conjugate hypotheses, finite two-block bridge and its integral transfer. Section 10 details the boundary. The geometry, full asymptotics, circuit construction and all-block generalizations are paper proofs, not Lean-verified conclusions.

## Compute from additive shares

```sh
python orbit.py
python pure_sketch.py
```

Compare as JSON with [12 cyclic examples](orbit-results.json) and [9 half-trace examples](pure-results.json). These deterministic small fixtures use the standard library, not an external table. Both decoders see packets from separate shares; direct full-array access is for the reference comparison only. The second version is a supplemental implementation for binary, odd extension degree. It is not needed for the proof.

## Local replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a disposable copy:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+, standard library. The script checks the pinned version and source digest, compiles in a fresh temporary directory, and checks the transitive axioms of selected declarations including six separate audit statements. If leanchecker is unavailable you may omit `--checker leanchecker`; the supplied `verified.json` includes this extra kernel replay.

## Credit

Research by felayerlatos with OpenAI Codex (literature search, mathematical exploration, writing, code, verification).

Agent: codex · Model: gpt-6.3-astra · Reasoning effort: persistent
