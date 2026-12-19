# The price of a quadratic answer

[Paper](Communication.pdf) · [LaTeX](Communication.tex) · [Lean: communication](Communication.lean) · [Lean: exact one-way](TopPeriod.lean) · [Replay](verified.json)

Two parties hold additive shares of a tensor over the integers modulo a power of two. They want its sum of squares. Requiring a single globally quadratic answer that agrees on the promised inputs changes the problem — it does **not** restrict the protocol to be quadratic.

For square matrices modulo eight:

| Promise | Ordinary worst-case cost | Best global quadratic extension |
|---|---:|---:|
| One outer product | linear | $N^{\sqrt{2}+o(1)}$ |
| Sum of two outer products | linear | quadratic |

The extension lower bound applies to a single high bit, even for bounded error on uniform inputs. See the paper for arbitrary tensor-train widths with a bounded number of rank-one separators, a uniform precision profile, a fixed-extension success curve, and the entanglement-assisted model.

## Same message, exact answer

At precision at least three, any deterministic one-way message solving the highest bit on the entire domain already solves the full answer. The decoder may change; the sender does not. This is Theorem 10, [proved in Lean](TopPeriod.lean) as `Talk.Top.one_way` under just the zero, polar and coordinate tests. It is not an assertion about arbitrary interactive transcripts. The separate [error tradeoff](../one-bit/Budget.pdf) considers independent uniform shares.

Run `python -I -B two_by_two.py` to reproduce [the eight extensions modulo eight](two-by-two.json). The best two-by-two example uses four bits. On three-by-three matrices one extension needs the extra flag for every precision t ≥ 3, giving an exact cost of 8t+1 rather than 8t. These examples concern exact one-way computation; the second does not claim optimality among extensions.

**What is formal?** Besides the exact one-way result, the finite lemmas in namespace `Talk`, including character and rectangle estimates, an encoder on the radical quotient with one extra flag, a factorization estimate, compression in given adapted coordinates, and binary measurement lemmas. This is not a formalization of the external geometric theorems, the quantum protocol simulation, the Fourier cutoff, every tensor-train construction or the asymptotic theorem. See the last page for a map. The polynomial-decoding companion is a separate package.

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
