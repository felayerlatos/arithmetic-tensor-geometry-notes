# One bit less

[Paper](Budget.pdf) · [TeX](Budget.tex) · [Lean](Budget.lean) · [Kernel replay](verified.json) · [Finite checks](frontier.py) · [Results](frontier.json)

**Question.** On independent uniform additive shares, how much additional bit error does a shorter one-way message force? Fix a global quadratic extension of the sum of squares on outer products, with binary precision at least three. Measure the budget relative to the exact one-way cost of that same function.

For a fraction $\beta$ of the exact message alphabet, the asymptotic error is at least $(1-\beta)/3$. On $1/4\le\beta\le1$ one family attains the whole line. The proof counts disagreeing pairs, then constructs a four-by-four corner whose translated signs always have a three-to-one split. Saving any fixed even number $2j$ of bits has sharp limiting error $(1-2^{-j})/2$ for suitable examples. The constructions can have exact cost asymptotic to the minimum, not necessarily equal to it.

**Three bits saved.** The paper leaves a gap between $(1-1/\sqrt8)/2$ and $1/3$. An improvement over $1/3$ must involve groups of 9 or 11 translates with larger mean absolute sum than $17/6$ or $19/6$ respectively. In one sixteen-row example, [all 15,808 such groups](frontier.json) give maxima $11/4$ and $3$. This rejects the example, not the general method.

## Evidence

- `Budget.merge` proves the finite lower bound for an arbitrary split into messages, assuming a pairwise disagreement bound and equal input mass per original row. `Budget.message` handles unequal multiplicities within one message.
- `Budget.translate` and `Budget.four_signs` prove the corner and sign identities. `Budget.small_sizes` and `Budget.large_sizes` check scalar constraints on the next interval.
- The Fourier separation estimate, message interpretation, subgroup construction, comparison with the optimal exact cost and asymptotic statements are written arguments. See the [communication companion](../communication/Communication.pdf) for the geometric input and [TopPeriod.lean](../communication/TopPeriod.lean) for the exact deterministic result.
- `python -I -B frontier.py` reproduces the finite data with Python 3.10+ and no third-party packages.

## Kernel replay

From this folder with Lean 4.33.1 and the pinned Mathlib revision:

```sh
lake update
lake exe cache get
lake env python verify.py --checker leanchecker
```

The script checks 13 named declarations and two audit statements in a fresh directory. The submitted replay includes kernel rechecking. No external enumeration is used by Lean.

Research by felayerlatos with OpenAI Codex (mathematics, writing, implementation and verification). AI-assisted research draft, not peer reviewed.
