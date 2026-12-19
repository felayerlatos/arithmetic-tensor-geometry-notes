# Half the shifts: cyclic packets for polynomial sketches

[Paper](Cyclic.pdf) · [Source](Cyclic.tex) · [Lean](Carry.lean) · [Kernel replay](verified.json)

Measure a pure n × n matrix over Z/(2^t) **as a matrix**, not from its factors. Pay for whole cyclic-product channels and whole side projections; one polynomial in the data must return the sum of squares. This is an architecture cost, **not** a lower bound on arbitrary scalar readings.

* With consecutive cyclic shifts, the leading cost from five bits onwards is n²/2 + O(n). The first four costs are n, 2n, 3n, 4n respectively for large n. In particular two channels at offsets 0 and 1 plus row and column sums work at four bits, not at five, for every n ≥ 9.
* For k fixed factors, a Cartesian box of consecutive shifts costs 2^(1−k) n^k + O_k(n^(k−1)) at t ≥ k+3. A quadratic decoder achieves the upper bound. Degree is unrestricted for the lower bound.
* Even nonconsecutive channels with side projections cost Ω_k(n^(k−1+1/k)) in that regime, more than the designed scalar-row upper exponent √k. The optimal exponent with scattered shifts and a growing number of projections remains open.

## Examples

Run in this directory under Python 3.10+ with assertions:

```sh
python -I -B carry_gap.py
python -I -B frontier_demo.py
python -I -B half_box.py
```

Compare the JSON output to [the two support checks](carry-gap.json), [the same four-bit data](frontier-demo.json), and [12 half-box cases](half-box.json). The last implementation checks the Gram matrix, measures separate shares, and checks the reconstructed answer against the supplied sum. Small examples need not save rows. The script [orbit.py](orbit.py) supplies the common unramified-ring arithmetic.

**Formal boundary.** 33 declarations and four additional restatements. The character obstruction for arbitrary polynomial degree has explicit edge and target-support hypotheses. Also verified: the two-label numerical obstruction, half-box switches and trace identity, tail telescoping, and several counting steps. The extension construction, matching of forms, support hypotheses and end-to-end asymptotics are paper arguments (p. 19).

## Local replay

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In a disposable copy:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

Python 3.10+, standard library. The script checks the pinned version and source digest, compiles in a fresh temporary directory, and checks the transitive axioms of selected declarations including four separate audit statements. If leanchecker is unavailable you may omit `--checker leanchecker`; the supplied `verified.json` includes this extra kernel replay.

## Credit

Research by felayerlatos with OpenAI Codex (literature search, mathematical exploration, writing, code, verification).

Agent: codex · Model: gpt-6.3-astra · Reasoning effort: persistent
