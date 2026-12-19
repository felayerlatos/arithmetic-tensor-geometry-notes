# Quadratic answers at finite precision

[中文导读](README.zh-CN.md) · [Reader: 114 pages, with navigation](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/download/sketches-v1.0/Quadratic-Answers-v1.0.pdf) · [Source and evidence ZIP](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/download/sketches-v1.0/Quadratic-Answers-v1.0.zip) · [Release](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/tag/sketches-v1.0)

**felayerlatos · 19 December 2026 · v1.0 · AI-assisted working papers, not peer reviewed**

How often can a short list of linear measurements predict a sum of squares? And if a sender has to save one bit, how often must the receiver be wrong? The answers below use different input laws. The distinction matters as much as the bounds.

## Start with one fewer bit

[One bit less](one-bit/Budget.pdf) · [TeX](one-bit/Budget.tex) · [Lean inequalities](one-bit/Budget.lean) · [Reproduction](one-bit/README.md)

Fix a quadratic function $q$ on $N\times N$ matrices over $\mathbb Z/2^t\mathbb Z$, $t\ge3$, agreeing with the sum of squares on every outer product. Alice and Bob have **independent uniform additive shares**. Bob wants just the top bit of $q$ on the sum. Let $B$ be the exact one-way cost of this particular function. A message that determines the bit on every input already determines the full value ([Theorem 10](communication/Communication.pdf), [Lean](communication/TopPeriod.lean)).

| Classical bits saved from $B$ | Asymptotic lower bound on average bit error | Attained by a family? |
|---:|---:|:---:|
| 1 | $1/6$ | Yes |
| 2 | $1/4$ | Yes |
| 3 | $(1-1/\sqrt{8})/2$ | Open here; upper bound $1/3$ |
| $2j$, fixed $j\ge1$ | $(1-2^{-j})/2$ | Yes |

The first saving uses **quartets rather than pairs**. Four translated rows can have exactly one dissenter at every column. Compress a fraction of the quartets and send the other rows individually. The matching lower bound counts disagreeing pairs and allows a row to be split over different messages. The examples have asymptotically optimal exact cost in relative terms. This does **not** say the same tradeoff holds one bit below the absolute minimum over all extensions.

## Two research directions

### 1. Approximation from a quadratic sketch

Draw $x,y$ independently and uniformly over the same ring. Measure $xy^{\mathsf T}$ **as a matrix**; the factors are not supplied. Compute one degree-at-most-two polynomial of the scalar linear readings, then take its top bit. For widths bounded by $N^{\sqrt{2}-\epsilon}$ with fixed $0<\epsilon<\sqrt{2}-1$, the optimal limiting probabilities are:

| Precision | Full answer | Top bit | Readings sufficient to attain the limiting rate |
|---|---:|---:|---:|
| 3 bits | $3/4$ | $3/4$ | $2N$ |
| 4 bits | $1/2$ | $21/32$ | $2N$ |
| 5 bits | $5/16$ | $37/64$ | $4N$ |

[The three-quarter threshold](agreement/Agreement.pdf) gives the full-answer threshold $t/2^{t-1}$ for fixed $t\ge3$ and the first two bit thresholds. [A finite template for cheap predictions](agreement/Transfer.pdf) gives the five-bit result: fitting parity cases separately suggests $39/64$, but their offsets have to come from **one** quadratic rule. See the [short orbit bound](agreement/FifthSharp.lean), [independent counts](agreement/fifth-bit.json) and [exact finite-width rates](agreement/fifth-actual.json). These are limiting agreements, not upper bounds at every finite width.

### 2. Communication under a promise or on the whole domain

[The price of a quadratic answer](communication/Communication.pdf) compares the cost of answering only on a promise with the cost of **any fixed quadratic extension** computed on the entire domain. For matrices modulo eight:

| Promise on the sum | Promise only | Best global quadratic extension |
|---|---:|---:|
| One outer product | $\Theta(N)$ | $N^{\sqrt{2}+o(1)}$ |
| Sum of two outer products | $\Theta(N)$ | $\Theta(N^2)$ |

Here bounded-error protocols can interact. The constraint is on the answer, not on the protocol. The exact same-message theorem and [One bit less](one-bit/Budget.pdf) use **one-way** messages instead. See [all eight two-by-two extensions](communication/two-by-two.json).

## Four companion papers

| Paper and reproducibility | What changes |
|---|---|
| [How many bits force a quadratic shadow?](moment/Moment.pdf) · [Files](moment/README.md) | Allow arbitrary polynomial degree. The smallest ring size forcing superlinear width in the square model is 27; integers mod 27 and the field with 27 elements differ. The general dyadic cases at five and six bits remain open here. |
| [When random measurements stop working](shift/Shift.pdf) · [Files](shift/README.md) | With row and column sums, random binary measurement rows go from linear sufficiency to quadratic necessity between four and five bits. Not a bound on designed rows. |
| [Half the shifts](cyclic/Cyclic.pdf) · [Files](cyclic/README.md) | Whole consecutive cyclic channels cost $n^2/2+O(n)$ from five bits on. This is an architecture restriction. |
| [Five spare squares for a prescribed XOR parity](xor-shadow/Shadow.pdf) · [Files](xor-shadow/README.md) | A separate finite result for specified initial segments of labels. The XOR parity prescription is essential. |

## What has been checked?

The eight written papers contain arguments and cited inputs. In particular the asymptotic geometry is **not** formalized here. The [arithmetic preprint](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), the [integral crossing construction](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L14-L40), [Janzer's inverse theorem](https://arxiv.org/abs/1902.11207) and the [earlier dyadic note](https://github.com/felayerlatos/open-math-agents/blob/c35b764019819d9e90a01add770783aa28dcf2ec/Dyadic.pdf) are used where indicated in the papers. The one-bit tradeoff uses the geometric comparison only to compare the examples' exact cost with the optimum.

The release records **12 Lean modules**, **267 selected declarations plus 31 audit statements**, and **13 independent script outputs**. These are not counts of independent theorems. Each package has a proof-scope statement and a `verified.json` containing source hashes, compile results, transitive axioms and kernel replays. Finite experiments are not fed to Lean as oracles.

### Reproduce

Run from this directory in a fresh copy. The first command needs only Python 3.10+ and checks [file hashes](SHA256SUMS), recorded evidence and freshly recomputed JSON. It does **not** rerun Lean.

```sh
python -I -B check.py
```

For a fresh Lean replay, install Lean 4.33.1 via elan and use the shared [pinned Mathlib environment](lakefile.toml). The setup commands fetch dependencies. The Python checker itself does not fetch anything.

```sh
lake update
lake exe cache get
lake env python check.py --lean
```

Use `--only one-bit` or another directory name for one package. Individual packages also have their own Lake setup. All TeX sources are included. For the optional single-volume reader, run `python build_reader.py Reader.pdf` with pypdf and reportlab in a separate environment. It checks the merged article page streams and links.

**Credit.** Research and release by felayerlatos with OpenAI Codex (mathematical exploration, writing, programming and verification). Formal and computational claims are limited to the specific files and checks listed. For citation, use the article title, felayerlatos, this [versioned release](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/tag/sketches-v1.0) and its date.
