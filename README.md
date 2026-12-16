# Arithmetic Tensor Geometry Notes

**王后残局 × 算术张量几何｜独立研究笔记** · Research snapshot, 2026-12-17

[English: full research notes](tempo/research-notes-20261217.en.md) · [中文：完整研究笔记](tempo/完整研究笔记-20261217.md) · [一页接棒](tempo/今晚接棒-20261217.md) · [轻重分区推导](tempo/SHELLS.md) · [相关 Lean 声明](tempo/TempoAudit.lean)

These notes trace how a real king-and-queen endgame, after a single round of minimax, leads to a tensor decomposition problem with two allowed groupings. The bounds concern the number of terms in that decomposition, **not** the number of chess moves.

- **Lean:** finite chess families and specified algebraic or conditional steps.
- **Preprint-based derivations:** geometric pricing and shifted-crossing constructions; the two OpenAI preprints are pinned to a commit; Ye’s preprint is cited separately.
- **Working results:** the roughly 1.80522 upper bound is a paper derivation; small examples were checked computationally. The optimal exponent is not known.

This is a browsable snapshot, not a standalone Lean build. Some verification commands require the existing chess projects and Lean 4.33.1. See the [full note](tempo/research-notes-20261217.en.md#7-verification-and-references) for the verification scope and the pinned sources.
