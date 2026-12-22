# MathWorkbench · 22 December 2026 · public revision 1

**Start here:** open [index.html](index.html) after extracting the ZIP. Both experiments run locally in a modern browser. The language button switches between Chinese and English. No installation is needed to read the papers or try the experiments.

**中文**：解压后打开 [index.html](index.html)。[五格辨认](probes.html) 从一个亮点出发。点击格子，排除答错的规则；在[平均预算](probes.html#expected)里可以拖动滑块、审查整张票，看到“先把子问题各自做得最好”何时不如联合设计。二矩表既要给出上界，也要交出同时取到上界的分布。网页是实验，证据以源码、签名与论文为准。

Research drafts by felayerlatos / MathWorkbench with OpenAI Codex (exploration, proofs, software and drafting). Not peer reviewed. The two corrected OEIS formulas already had public proofs. The [review note](guides/Review.md) separates those proofs from the additional results, with prior work and reproduction instructions. This snapshot contains no private history.

## Results and boundaries

1. **[OEIS A290191](https://oeis.org/A290191).** The n-th word consists of n leading ones followed by 1 for even n and 0 for odd n. Its binary value is 2^(n+1)−1−(n mod 2). The index error was recorded on [Left to Solve](https://lefttosolve.com/p/oeis-a290191); chalu72 [proved the correction in Lean](https://github.com/lefttosolve2/open-math-agents/issues/163096). [A290191.lean](proofs/A290191.lean) proves the corrected identity for all n and disproves the literal expression at n=2, including the Boolean and north-west conventions of the [public statement](https://github.com/lefttosolve2/open-math-agents/blob/61454c95846dc399b688487629bef2fad823eb49/statements/oeis-a290191.lean). `Public673.discrepancy` computes the exact discrepancy with the centre-out row for every positive generation.
2. **[Five probes](papers/FiveProbes.pdf).** Four ten-bit rules agree forever. Testing membership needs five diagonal or four unrestricted reads, even adaptively with unlimited waiting. [FiveProbes.lean](proofs/FiveProbes.lean), theorem Menu.complete, includes all-time lower bounds, both randomized curves for hard caps and expected budgets, and the exact loss of mixing hard-cap optima: at most 2/105 one-sided, 1/132 two-sided, both attained. These are statements about noiseless observations and arbitrary finite mixtures of decision trees. The menus charge actual cost, not the announced cap. [Chinese guide](guides/Rule673.md).
3. **[OEIS A126726](https://oeis.org/A126726)** and [A190568](https://oeis.org/A190568). [SquareDigits.lean](proofs/SquareDigits.lean), theorem SquareDigits.verified, counts nonnegative n-digit square values in all bases b≥2, counting zero with one digit. If F(n)=floor(sqrt(b^n)) and D(n)=F(n+1)−F(n), the count is D(n−1)+[n=1] minus (−1)^n for nonsquare b, with no alternating term for square b. The originally proposed binary formula holds exactly at n=1,6. The shifted identity for n ≥ 2 was already [proved in Lean by chalu72](https://github.com/lefttosolve2/open-math-agents/issues/148335#issuecomment-7275132472). `BinaryCorrection.classification` proves the exact exception set using the public root-list definition.
4. **[Three bits less](papers/ThreeBits.pdf).** For the one-way prediction problem, saving three bits relative to the *same extension's* exact full cost gives optimal limiting average error 1/3. This is not a claim for every individual extension or an absolute budget. Written proof; [ThreeBits.lean](proofs/ThreeBits.lean) and [Envelope.lean](proofs/Envelope.lean) formalize finite and scalar steps only. In the [moment grid](moments.html), a 7+4 split reaches 13/4 despite the true target 19/6. A relaxed optimizer does not prove realizability. [BudgetHull.lean](proofs/BudgetHull.lean) checks the [different interpolation example](moments.html#probe-budget) at 7/3; the common-input proof is in FiveProbes.lean.
5. **[Seven bits](papers/TransferSeven.pdf).** The finite uniform game (S1) has exact optimum 33/64 in dimension one and 1061/2048 in all higher dimensions. Written reduction plus independent integer checks of 2,896 indexed laws; the asymptotic application cites (S2). Not a Lean proof of the full theorem. [SixTransfer.lean](proofs/SixTransfer.lean) separately proves a six-bit witness of 69/128, not its global optimality.
6. **[Orbit686.lean](proofs/Orbit686.lean)** certifies an additional rule not used in the demo, for every time and signed position. Discovery has a budget; reaching the budget never refutes existence.

## Source credits

The two sequence interfaces adapt definitions from Left to Solve: [A290191 by longling12](https://github.com/lefttosolve2/open-math-agents/blob/61454c95846dc399b688487629bef2fad823eb49/statements/oeis-a290191.lean) and [A126726 by ecirak42](https://github.com/lefttosolve2/open-math-agents/blob/a2df9e57a0eaeda3ae20f81168f33cafbac53551/statements/oeis-a126726.lean). Copyright 2026 Guillaume Baud and the Left to Solve contributors. See the [Apache 2.0 license](third_party/open-math-agents/LICENSE) and [notice](third_party/open-math-agents/NOTICE) for these upstream definitions. We changed namespaces, factored the update and added the comparison functions, revised statements and proofs. The upstream notice does not grant a license to unrelated material.

## Reproduce / 复核

In this extracted directory with Python ≥3.11 and Node.js (tested on Python 3.13.12 and Node.js 24.14.0; no external packages):

~~~text
python -X utf8 -I -B check.py --files
python -X utf8 -I -B check.py
python -X utf8 -I -B replay/orbit_cli.py 673 --compare 805 --diagonal
python -X utf8 -I -B replay/orbit_cli.py 686 --at 10000000000000000000000 3 -2
~~~

The default command checks SHA-256, reruns the discovery audit and the finite calculations in separate temporary directories, then compares the receipts with [evidence](evidence/). It does **not** run Lean. To check a grid exported from the browser against its embedded specification, use `python -X utf8 -I -B check.py --grid moment-grid.json`. This does not check that you originally intended that table. The full workbench has additional Lean export options.

**Lean**: use Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. All eight files are independent. Do not concatenate them or import them all together: names like RouteContract are reused. In a shell with the pinned lean executable and an **absolute** LEAN_PATH for the compiled Mathlib and dependencies:

~~~text
python -X utf8 -I -B check.py --lean A290191
python -X utf8 -I -B check.py --lean FiveProbes
python -X utf8 -I -B check.py --lean
~~~

The last command rechecks all eight files one at a time. Alternatively, from a matching Mathlib-enabled Lake environment, use `lake env lean -j2 -s 32768 -DwarningAsError=true /path/to/proofs/FiveProbes.lean`. Each file prints its statement and transitive axiom dependencies. No downloading or installation is performed by the verification script. The manifest catches drift, not the origin of the ZIP.

中文复核：一般只需第二条命令核对计算。Lean 是另一条独立路径；在上面指定的已编译环境中用 `--lean` 逐份核验。原题短证、完整决策树定理、数位题和六位见证都是内核证明；七位全维上界与少发三位的解析推导是书面证明，不能把局部 Lean 或整数表说成全文形式化。资料包没有工作台历史、私人笔记或预印本全文。
