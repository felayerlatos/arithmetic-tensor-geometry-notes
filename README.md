# Arithmetic Tensor Geometry Notes

## MathWorkbench · 22 December 2026

[Source, evidence and replay](workbench/README.md) · [Download the offline kit](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/tag/workbench-20261222) · [两处数列复核 / Indexing checks](workbench/guides/Review.md)

- [Three bits less](workbench/papers/ThreeBits.pdf): saving three bits against the same quadratic extension gives sharp limiting average error 1/3 in the one-way model. Written proof, selected Lean lemmas.
- [Seven bits: two coordinates suffice](workbench/papers/TransferSeven.pdf): the finite game (S1) reaches 1061/2048 in every dimension from two onward. Written reduction and two finite checks.
- [Five diagonal probes, four unrestricted](workbench/papers/FiveProbes.pdf): exact query budgets for recognizing a cellular automaton orbit, even with unbounded waiting. [Lean proof](workbench/proofs/FiveProbes.lean) · [中文导读](workbench/guides/Rule673.md).

这一批补上前一版的少发三位和七位有限博弈两个问题，另收录元胞自动机的最少观测问题。AI-assisted drafts; not peer reviewed. The earlier release below is unchanged.

## Quadratic answers at finite precision · 19 December 2026

[English guide](sketches/README.md) · [中文导读](sketches/README.zh-CN.md) · [114-page PDF](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/download/sketches-v1.0/Quadratic-Answers-v1.0.pdf) · [Source & verification ZIP](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/download/sketches-v1.0/Quadratic-Answers-v1.0.zip) · [Release v1.0](https://github.com/felayerlatos/arithmetic-tensor-geometry-notes/releases/tag/sketches-v1.0)

- **Approximation.** [The three-quarter threshold](sketches/agreement/Agreement.pdf) and [its finite-template supplement](sketches/agreement/Transfer.pdf) give the limiting top-bit agreements 3/4, 21/32 and 37/64 for small quadratic sketches at three, four and five bits.
- **Communication.** [The price of a quadratic answer](sketches/communication/Communication.pdf) separates the promise-only problem from computing a global quadratic extension.
- **Where they meet.** [One bit less](sketches/one-bit/Budget.pdf): sending one less bit than a fixed extension's exact one-way cost forces average top-bit error at least 1/6 asymptotically on uniform shares. A family attains it.

**近似计算与通信复杂度**是这组工作稿的两条主线。建议先读[《少发一位》](sketches/one-bit/Budget.pdf)和[中文说明](sketches/README.zh-CN.md)。AI-assisted working papers; the Lean checks cover specified results, not all written proofs.

## Endgame notes · 17 December 2026

**王后残局 × 算术张量几何｜独立研究笔记** · Research snapshot, 2026-12-17

[English: full research notes](tempo/research-notes-20261217.en.md) · [中文：完整研究笔记](tempo/完整研究笔记-20261217.md) · [一页接棒](tempo/今晚接棒-20261217.md) · [轻重分区推导](tempo/SHELLS.md) · [相关 Lean 声明](tempo/TempoAudit.lean)

These notes trace how a real king-and-queen endgame, after a single round of minimax, leads to a tensor decomposition problem with two allowed groupings. The bounds concern the number of terms in that decomposition, **not** the number of chess moves.

- **Lean:** finite chess families and specified algebraic or conditional steps.
- **Preprint-based derivations:** geometric pricing and shifted-crossing constructions; the two OpenAI preprints are pinned to a commit; Ye’s preprint is cited separately.
- **Working results:** the roughly 1.80522 upper bound is a paper derivation; small examples were checked computationally. The optimal exponent is not known.

This is a browsable snapshot, not a standalone Lean build. Some verification commands require the existing chess projects and Lean 4.33.1. See the [full note](tempo/research-notes-20261217.en.md#7-verification-and-references) for the verification scope and the pinned sources.
