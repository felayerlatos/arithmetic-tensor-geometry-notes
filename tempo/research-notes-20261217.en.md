# King and Queen Endgames × Arithmetic Tensor Geometry: Full Research Notes

2026-12-17 (AWST) · [Chinese original](完整研究笔记-20261217.md) · [One-page handoff](今晚接棒-20261217.md) · [Index and Lean entry points](README.md) · [Limits of the restricted method](OVERLAP.md) · [Light/heavy partition](SHELLS.md)

**Start here.** A single minimax round, in which White chooses one move and Black chooses the toughest legal reply, turns a cheap lower-bound table into a more expensive table of exact mate lengths. Does that extra cost come only from two crossing equality tests, or must a decomposition also pay for knowing *where* overlaps occur? Arithmetic tensor geometry gives a lower bound for the first part; the current lower bound does not capture the second. There is no need to recompute whole boards. The parity approach has not settled the problem.

## 0. Where things stand

| Object | Result | Evidence |
|---|---|---|
| Real chess positions | Exact mate lengths and all optimal first moves for 16 starts in a specified region | Lean theorems indexed in [BRIM](BRIM.md) |
| Before and after the update | The old table takes exactly $2^k$ terms. The new one takes strictly more for every $k\ge1$, and goes from 2 to 3 on a single board | [LatchPrice](LatchPrice.lean), [Hinge](HingeModel.lean) |
| New lower bound | The limit inferior of the base-2 logarithmic term count per board is at least $\sqrt2=1.41421\ldots$ | [SAIL](SAIL.md) invokes two preprints; Lean checks the local change of basis and conditional cost estimates |
| Earlier upper bounds | $2\to1.86097\to1.82524\to1.81128$ | Per-board balancing, transfer from the three-cell table, and [parity cancellation](PHASE.md). The last step is a handwritten argument with small-scale checks |
| Update A | Weights depending only on the common label and overlap count cannot beat $1.81128\ldots$ on the first slice. Different weights in the two groups cut the explicit term budget for 128 boards by about 33.82% | [Derivation](OVERLAP.md), restricted model, not formalized |
| Update B | Handling dense, disjoint pairs separately with the shifted-crossing construction gives a proposed limsup bound of about **1.80522** | [Light/heavy derivation](SHELLS.md), not formalized; [small checks](_build/shell-checks-20261217.log) verify finite identities only |

**Next:** Audit [SHELLS §§3–4](SHELLS.md), then isolate sign separation and unique assignment of the heavy cases as finite lemmas. If the argument survives, look for terms that can be shared across different sets of missing positions. A second route is a small search for the matrix objective in [OVERLAP §1](OVERLAP.md), which does not depend on board size. Improving the geometric lower bound comes third. The optimal exponent is unknown, and the liminf and limsup have not been shown to coincide.

## 1. How a chess position led to this problem

### 1.1 Mate length and information cost

- [R5](R5.md): the kings' Chebyshev distance plus twice Black's king's distance from the nearest edge, minus 5, is a lower bound on the number of White moves to mate. The constant cannot be improved to 4. This potential bounds **actual moves**.
- [Five branches](FIVE.md): can a list of four predictions for the rook mate length suffice when the queen mate length is known? An earlier [adjacent-column approach](../HANDOFF.md) ran into real jumps. A later construction gives a positive-density region where all five branches share the same exact queen mate length. With the stated tolerance, five predictions suffice and four do not. The older handoff records a previous open state.
- Both problems turn on what **one queen destination** can do against several Black replies. A move that seals the west and a different move that seals the north cannot be combined into a single move. The joint table preserves this common choice.
- The convex hull's half-perimeter prices a shared label in a specified network. It does not measure how far a chess piece travels. [WHEEL](WHEEL.md) and [POOL](POOL.md) even give reversed orderings: the more expensive sharing task can fit on a smaller board. Deriving an extra move of delay would require a stepwise inequality for legal White moves and Black's worst replies. The present spectral price does not supply it.

### 1.2 A position you can explain over a board

On a $49\times49$ board, put Black's king on e23, White's king on f25, and White's queen on m24. White to move mates in 10. Both Qf24 and Qf17 are optimal. Qf24 closes d22 and d24; Qf17 leaves both squares available. Thus, **some** optimal move closing both squares is different from **every** optimal move doing so.

Let $B=(x_0,y)$ be Black's king, with $x_0\ge4$, $y\ge2x_0+14$, and $n\ge2y+5$. Place White's king and queen at
$$
W=B+(-1+2i,-2+4j),\qquad Q=B+(2+6a,4-3c),
\qquad i,j,a,c\in\{0,1\}.
$$
[BrimExact](BrimExact.lean) gives the exact one-round update, and [BrimPlay](BrimPlay.lean) narrows 31 initial candidates across the 16 positions to 25 genuinely optimal first moves. There are three distinct outputs:

1. [Some optimal move seals both squares](BrimClamp.lean): $C=[i=c][j=a]$. The [three-cell readout](BrimReadout.lean) recovers $C$ even from an arbitrarily chosen optimal move, with no tie-breaking rule.
2. [Every optimal move seals both](BrimClamp.lean): $D_1=C[ij=0]$. Requiring this on all boards gives $D_k=[i=c][j=a][i\mathbin{\&}j=0]$, the **three-cell table**.
3. [Exact mate length](BRIM.md): subtract the same integer $h_0\le1$ on each board. With $r=2x_0+1-h_0$, the result is
$$
M(i,j,a,c)=r+[j=a]\,(i-1+(2j-1)c).
$$
Normally $h_0=0$; use 1 to discount the current White move. The main problem below concerns $M$, not merely $C$ or $D_1$.

### 1.3 What is being minimized?

On $k$ boards, each of $i,j,a,c$ is a string. The target multiplies the $k$ single-board values. Over a field of characteristic zero, we want an exact representation using two allowed whole-string groupings:
$$
M^{\otimes k}=\sum_{\ell=1}^{m_+}L_\ell(i,j)R_\ell(a,c)
+\sum_{\ell=1}^{m_-}P_\ell(i,a)Q_\ell(j,c).
$$
Write $m_k$ for the minimum of $m_++m_-$. Terms may cancel, but a single term may not switch groupings from coordinate to coordinate. Multiplying small constructions can generate terms that group by king versus queen on some coordinates and by horizontal versus vertical on others. Those terms are illegal. In particular, three terms on one board do not yield a $3^k$ construction by multiplication alone. Nor can one take the logarithm of a small example and divide by its board count to get an asymptotic upper bound. Summing values instead of multiplying, allowing arbitrary algorithms, or measuring GPU time would define other problems.

## 2. Where arithmetic tensor geometry enters

**Lower bound: keep the target integral.** Apply the following two matrices on the $i$ and $c$ legs, respectively:
$$
\begin{pmatrix}1&1\\0&2\end{pmatrix},\qquad
\begin{pmatrix}1&0\\1/2&1/2\end{pmatrix}.
$$
[BrimLens](BrimLens.lean) shows that the target remains integral, with $r$ replaced by $2r$, and its parity is exactly $C$. Reduction modulo two applies to the **transformed target**, not to unknown rational factors.

Place $i,c$ and $j,a$ at the endpoints of perpendicular diameters of the unit circle. Each diameter has length 2 and carries $k$ bits. The [per-copy corollary in Arithmetic Tensor Geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L279-L301) prices the integral table via its mod-two target, giving $4k$. A star through the center attains that price. Inverting the [two-relay estimate in Euclidean Tensor Geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L145-L185) yields
$$
m_k\ge 2^{\sqrt2 k-\sqrt{2\sqrt2 k-1}}.
$$
See [SailFloor](SailFloor.lean) for the conditional optimization and [SAIL](SAIL.md) for the field, endpoints and constants. At 128 boards the lower bound exceeds $2^{162}$; the old table takes exactly $2^{128}$. The old table also has a spectral price upper bound below $4k$ under the same placement; see [BRIM §4](BRIM.md).

**Upper bound: use the construction from the preprint.** The [shifted-crossing identity](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L21-L38) represents two equality tests as a sum in the two permitted groupings. When the alphabet log-widths are $A,B$, the balanced cost rate is controlled by $\sqrt{A^2+B^2}$. Each block must really reduce to two copy constraints, with signs factored into the individual endpoints. The assembled construction makes only one crossing per leaf. The exponent comes from the construction, not a fit to sample data.

The preprints supply the pricing inequality for the lower bound and an explicit construction for the upper bound. The new question is which structures from legal chess positions can be fed into them.

## 3. How the upper bound came down

1. **Balance board by board.** [DriftForms](DriftForms.lean) and [DriftTree](DriftTree.lean) choose which side gains width at each step, then cross full blocks, giving a rate around 1.86097. The next improvement came from asking whether terms could share factors.
2. **Work backward from cheap constructions.** [GPU search](sail-results.json): 26,127,360 restricted two-board candidates, 4,752 after multiplicity and degree filters, 4,288 distinct tables, 1,088 invertible, and 192 whose tilted score beat per-board balancing. The comparison 13.10478 versus 13.19525 is a screening score, not a minimum term count. The outputs were a [local transformation from the three-cell table plus one term](SailBridge.lean) and the [transfer inequality](SailStack.lean) $m_k\le\sum_{u=0}^k\binom ku r_u$, where $r_u$ is the cost of the three-cell table.
3. **Price the three-cell table.** [RAIN](RAIN.md) adapts the one-sided cover in [Ye, §7](https://arxiv.org/pdf/2612.05835#page=35) and reprices it by geometric width. Unique assignment of each row and adaptive choice of direction give a three-cell rate at most about 1.34690321, and hence an upper bound of about 1.82523830 on the exponent for the number of decomposition terms. The cost is added separately for each choice of boards carrying the extra term.
4. **Make the two errors cancel.** [PHASE](PHASE.md) flips $a$ to $b$ and introduces auxiliary strings $x,z$. Local invertible transformations yield
$$
G_k=[x\cap z=\varnothing]\,[x\oplus j=b\oplus z]\,(-1)^{j\cdot z}.
$$
The row vectors on the two transformed legs are $(r,r+i-1)$ and $(1,-c/r)$, with determinants $r,-1/r$. Thus $G_k$ preserves the two grouping budgets for every $k$. The two sign rules differ by $(-1)^w$, where $w=|x\cap z|$. Odd overlaps cancel automatically; only positive even overlaps need polynomial roots. This gives $1+H_2(1/4)\approx1.81127812$. The [existing checks](_build/phase-check.log) cover 80 rational local transformations and all transformed inputs on one through five boards.
5. **Two new steps.** [OVERLAP](OVERLAP.md) shows why merely adding the common label is insufficient and gives the optimal first-slice costs for two different polynomials. [SHELLS](SHELLS.md) shrinks the first slice and treats the discarded shell separately. Two dense disjoint strings almost cover the full set of positions. Recording the few gaps determines where they are complementary. After fixing selected bits, the remaining signs factor into individual legs and the crossing theorem applies. At gap fraction $\delta=0.015149$, the light and heavy estimates are about 1.80522011 and 1.80521694.

There are three distinct uses of parity: reduction of an integer target mod two for the lower bound, cancellation of signed terms in characteristic zero (using $1/2$) for the upper bound, and the classification of parity tables realizable by chess positions in §6.

## 4. Open work, in priority order

### A. Share work across different sets of gaps

**Audit [SHELLS](SHELLS.md) first:** the pairing of $\{x,z\}$ with $\{j,b\}$, the gaps, unique assignment, and the signs on both sides. The current heavy-region budget is
$$
C_k\sum_{l=0}^{k-2m-2}\binom kl2^{k-l},\qquad
m=\lfloor(1-\delta)k/2\rfloor,
$$
where $C_k$ is the cost of the balanced copy rectangle. The factor $2^{k-l}$ pays for removing signs that cross the two copy constraints; $\binom kl$ enumerates the gaps.

- Try a single construction for a family of gaps. Which gaps only relabel the endpoints, and which change the constraint? Calling the same construction and then adding the costs separately saves nothing.
- For fixed gaps, split the free strings by weight. Middle layers may save nothing; compare any rank drop near the edges with the costs of the layers and branches. Compare the resulting exponents, not their last decimal places.
- Try leaving some signs inside the crossing. The same extension must remain legal for both groupings. Agreement on true entries is not enough; the errors on false entries must cancel.
- Formalize the finite copying and signed partition first, taking the rectangle cost as a parameter. Invoke the asymptotic theorem separately. If a claim fails, return the smallest four-string witness rather than increasing the board count.

### B. Search backward: let one family determine the other

See [OVERLAP](OVERLAP.md). First impose that each split is zero outside XOR conservation. Let $t=x\oplus j=b\oplus z$, $u=x\oplus b=j\oplus z$, $H=(-1)^{|x\cap z|}$, and $D(x,z)=[x\cap z=\varnothing]$. Choose a matrix family $A$ and set
$$
(\tau A)_t(x,z)=H(x,z)A_{t\oplus x\oplus z}(x,z),\qquad
B=D-\tau A,\qquad
\mathrm{cost}=\sum_u\operatorname{rank}A_u+\sum_t\operatorname{rank}B_t.
$$
Here $D$ is a two-leg matrix. Since $\tau^2=I$, the two families can be exchanged. This is a search interface for the restricted model, not an equivalent lower-bound problem for the unrestricted model.

For one board, with rows and columns ordered by $x,z=0,1$, use
$$
A_0=\begin{pmatrix}0&1\\0&1\end{pmatrix},\quad A_1=0,\qquad
B_0=\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
B_1=\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
The cost is $1+0+1+1=3$, and all 16 inputs were checked. Here $A_0$ reads $z$, not just $w$. If a searcher cannot recover this example, check the labels and signs before using the GPU.

**Experiments.** Start with $k=2,3$ and a few low-rank outer products, sparse rows and columns, coordinate blocks, or Walsh characters for $A$. Generate $B$ from the formula. Elimination modulo odd primes can reject an integer candidate whose rank is already too high; low modular rank does not establish low rational rank. If a denominator is not invertible, switch primes. Return the factors, block ranks, and failed rows. Check all $x,z,t$ by exact rational elimination and verify that both groups are zero off the conservation law. In the unrestricted model, check all four strings. Compare against known finite budgets at the same $k$, not their asymptotic rates.

**Stop condition.** Look for a reusable identity, an improvement over a finite budget, or an exclusion with explicit model restrictions. Switch structure if none materializes. Do not rescan the already excluded class that weights by the label and $w$ alone.

### C. Low-cost variants to try

- **Frequency space:** nonzero label frequencies must be paired across $A,B$ ([OVERLAP §5](OVERLAP.md)). Try a few interacting frequencies; averaging away the label does not prove optimality. At fixed endpoint weights and overlap $w$, only a parity bit of the label is available away from XOR distances 0 and $k$.
- **Transfer frequencies:** for fixed $z$, $D(x,z)=2^{-|z|}\sum_{S\subseteq z}(-1)^{S\cdot x}$. Multiplication by $H$ exchanges $S$ with $z\setminus S$. Choosing the smaller side in each pair recovers the half-degree cutoff. To improve it, find linear combinations shared across different $z$.
- **Complex phases:** $(-1)^{x\cdot z}=\mathrm i^{|x|+|z|-|x\oplus z|}$. The first two factors move to the endpoints; the last depends only on XOR distance. Try a convolution or weight transform, accounting for descent to the original field if it lacks $\mathrm i$.
- **Off-support cancellation:** allow the two groups to generate values off the conservation law, provided they cancel. The smallest useful test is a same-size construction with lower combined rank that vanishes on every false row. Do not assume projection onto the legal rows is rank-nonincreasing.
- **Reuse the three-cell transfer:** if $r_u$ improves or the locations of the extra term can be shared, compare $\log_2(1+2^\gamma)$ with the newest bound, not just 1.82524. Revisit common factors outside two-board product bases, rank-one directions in symmetric second-order matrices, and nonproduct nodes.

### D. Why is there still a gap after reaching the full geometric price?

The four endpoints on perpendicular diameters already attain the central star upper bound $4k$. Reapplying the same scalar estimate in that placement does not yield a higher price for the original table. Four possibilities remain open:

1. Read several different hard targets via local transformations and prove that their simultaneous realization requires an extra cost. Taking the maximum of separate bounds or adding them without justification is insufficient.
2. Exploit imbalance between the two grouping budgets. The mate-length problem gives the necessary condition $u^2+v^2\ge4$. The sufficiency result in [ARC](ARC.md) applies to the crossing readout, not automatically to mate lengths. Rule out part of the arc or construct a factorization close to it.
3. Before trying odd primes, several moduli, or height information, specify what each reads from the same integer target and why the constraints cannot share a single cost. Integer coordinates and parity signs do not by themselves provide an extra arithmetic lower bound.
4. The optimal rate may still be $\sqrt2$: the gap might reflect a missing construction. This would need a legal upper bound of $2^{(\sqrt2+o(1))k}$. Current evidence does not distinguish inherent extra cost from inefficient constructions.

## 5. A narrow question: can the three-cell table go from 15 terms to 14?

[Three constructions](../square/TILES.md) use 15 terms. Over the binary field, 14 is impossible if one uses only compatible full rectangles and pays separately per block. That restriction does not cover arbitrary mixed cuts. The [blockwise lower bound near 1.325026](../square/RECEIPTS.md) is not a general lower bound. The [general binary-field lower bound](../square/TRIDENT.md) is about 1.141479; see [RAIN](RAIN.md) for the later upper bound.

**Unresolved search route.** [_paint.py](_paint.py) encodes a restricted two-color equivalence scheme. One can constrain each cell $(x,y)$ to color $x\oplus y$ and use Boolean masks $f_x(y),g_x(y)$ in the two groups, with $g_x(y)=f_x(y)\oplus[x\mathbin{\&}y=0]$. At two crossed corners put $d=x\oplus v\ne0$ and require
$$
f_x(y)f_v(y\oplus d)=g_x(y\oplus d)g_v(y).
$$
Then off-diagonal terms cancel in pairs and the diagonal retains the target. Each row has 256 possible 8-bit masks. Compute pairwise compatibility first, then try to free at least two of the 16 color slots across the groups. A success must export and verify 14 actual factors; a failure excludes only this coloring scheme. Even a successful binary-field construction does not directly give a characteristic-zero algorithm for the mate-length table.

## 6. Side results worth keeping separate

- **Recovering boards from tables.** [Compass](COMPASS.md) fixes $W=B+(2,0)$. With $H=A_a-X_i-1$ and $V=C_c-Y_j$, odd mate length is equivalent to $H=0$ or $|H|=|V|$. The [initial GPU search](INVERSE.md) narrowed the candidates; [Kite](KITE.md) gives a complete classification in this model: 3,465 of 65,536 four-switch tables, with a uniform minimum side length of 89, or 105 if at least two rows of separation are required. This is not a classification of arbitrary endgames and does not require a new multibillion-candidate search.
- **Boolean tests across boards.** [GUARDS](GUARDS.md) takes the AND of the per-board answers and minimizes the number of boards, not terms. $\lfloor k/3\rfloor+1\le m(k)\le\lceil k/3\rceil+1$, with equality for multiples of three. The next cases are four and five bits. Forbidding vertical wildcards gives exactly $\lfloor k/2\rfloor$.
- **Approximation.** [LIFT](LIFT.md) prices the integer table and uses parity to score hits, yielding $t^2\le NbP(Z)$. [ARC](ARC.md) distinguishes precision from recall. Average entrywise accuracy would reward predicting zeros everywhere.
- **Back to chess.** The transferable methods are to fix one move and test every legal reply, work backward from a target pattern to genuine positions, and prove a readout before pricing it. The number 1.80522 is not a mating-time constant for the queen, rook, or any other piece.

## 7. Verification and references

| What to check | Entry point |
|---|---|
| Chess rules, exact mate lengths, optimal moves, and conditional lemmas | [TempoAudit](TempoAudit.lean) and [project index](README.md). Lean was not rebuilt when the latest note was written |
| Preprint for the arithmetic lower bound | OpenAI, [*Arithmetic tensor geometry*, per-copy corollary](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L301) |
| Preprint for the geometric lower bound and upper-bound construction | OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*: [two-relay estimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L145-L185), [shifted crossing](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L21-L38). Both OpenAI preprints are linked at the same pinned repository revision |
| Inspiration for the one-sided cover | [Lixi Ye, *New Perspectives on Depth-2 Linear Circuits*, §7](https://arxiv.org/pdf/2612.05835#page=35), adapted in [RAIN](RAIN.md) |
| Existing GPU and rational checks | [INVERSE](INVERSE.md), [sail.py](sail.py), [cancellation script](crossphase.py) |
| New light/heavy checks | [shell_checks.py](shell_checks.py) and [output](_build/shell-checks-20261217.log). Run from this directory with `py -3.13 -I -B shell_checks.py`; no GPU or chess library is needed |

The checks cover 15 exact finite-difference and weighted-count cases, 200,976 inputs across six small threshold settings on one through four boards, and three heavy-support checks at $k=5,6,7$. The thresholds in the small checks are deliberately lower so that they cover multiple gaps. They do not exhaust all decompositions, certify optimality for arbitrary $k$, or formalize the preprints in Lean. A useful handoff should record the model, input, formula or factors, scope of verification, any counterexample, and which next step the result changes.
