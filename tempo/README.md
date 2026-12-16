# 从王后残局到算术张量几何

**继续研究：[一页接棒](今晚接棒-20261217.md) → [完整研究笔记](完整研究笔记-20261217.md) → [轻重分区](SHELLS.md)**。先复核重区的符号与缺口能否共享，不重跑棋盘。有限例子：`py -3.13 -I -B shell_checks.py`；[检查记录](_build/shell-checks-20261217.log)。[NEXT](NEXT.md) 保留为原计划。

- 棋规与算法：[五格下界](R5.md) · [投影](COVE.md) · [五支](FIVE.md) · [近边区](TIDE.md) · [双量词](BRIM.md) · [横移将军](GUST.md) · [任意后位](COMPASS.md)。
- 从答案逆推棋局：[GPU 实验](INVERSE.md) · [完整分类和最小边长](KITE.md) · [多盘联合检验](GUARDS.md) · [三方标签](WHEEL.md) · [同规模不同价格](POOL.md)。
- 几何与压缩：[模二相关界](LIFT.md) · [不等预算](ARC.md) · [三格算法](RAIN.md) · [整数手数的下界和迁移](SAIL.md) · [奇偶相消](PHASE.md) · [只依赖重叠次数的极限](OVERLAP.md) · [轻重分区的纸笔上界](SHELLS.md)。

**复核**：本目录 PowerShell 7，`./verify.ps1 -Stage Quick` 核对既有算例；`py -3.13 -I -B kite.py`、`py -3.13 -I -B panorama.py` 复查新目录。Lean 4.33.1 的 `./verify.ps1 -Stage Full -Jobs 3` 需要本机 KQK-A225551 的 formal 与 MathWorkbench 的 Orbit，默认位置见 [verify.ps1](verify.ps1)。只读 [TempoAudit](TempoAudit.lean) 可看主要定理和条件。先全量编译，再逐组增量验证；[最后一组日志](_build/final-kite.log)。纸笔推导不等同于 Lean 定理。
