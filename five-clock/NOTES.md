# 五岔口：同一真手数，不必同一几何刻度

2026-12-15 · 交叉阅读与可复算的研究札记，不替换正式发布包、任务回执或原定理。
原问题见 FIVE §7 (local material not included)。全文使用零基坐标，p 是车、q 是后，均按白方着数计。S 是相同位置上的车或后，B 是黑王，W 是唯一隐藏的白王。

**一句话。** 需要五个分支在同一 (B,S,q) 行有足够多的隐藏起局，不要求五支的几何时钟 Q 也相同。下一步优先证明一个方向的局部不等式：固定 B、S 和白王横截坐标，沿某支把两王距离加 1，真 q 至多增加 1。允许持平、回落，甚至允许少量大跳。真正缺的是棋规证明，下面只把这个充分条件的计数部分证明了。

## 1. 外部进展与能借的部分

- 本机工具库为 新版-2026-12-04 (local material not included)，目录名不是版本时间。HEAD 516fe3b（12 月 15 日 00:01 +08:00），417 个受版本管理的库内 Lean 文件。它不是在线证明仓库的完整副本。只查了源码、记录和上游状态，没重验外部项目的整条依赖。
- [研究路线](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/ROADMAP.md)与[实时父题](https://www.goldbach.tech/?lemma=L-goldbach-binary-pointwise-positivity)分开看。研究台的强哥德巴赫逐点正性当时仍是未证。项目已登记 [K=3 的条件变体](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/LinnikK3EhOnly.lean)：仍使用 Elliott–Halberstam，仍有额外的三个二幂，不能当作两素数结论。
- [B22 归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/Type2FixedTargetReciprocalError.lean)中 O(n^(125/128)) 是删项的界，不是整个余项的界。[过渡带父题](https://www.goldbach.tech/?lemma=L-goldbach-frontier-type2-b2-b2)所列的未证依赖是[分离短因子带符号余项](https://www.goldbach.tech/?lemma=L-goldbach-b22-separated-short-factor-residual)。固定同一个偶数时要保留两侧权和宽弧扣除。[次弧逐点下界](https://www.goldbach.tech/?lemma=L-goldbach-arc-minor-saving)本身当时也未证。
- 路线图不是实时裁决表。两项已登记反证：[冻结对数平方截断的完整奇异级数渐近](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Cuts/Refuteb8d13d7aa0b5c32fdcdce25a.lean)和[特定次弧负部平方和指数 18/7+ε](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Cuts/Refutee612a6c44181605546805d88.lean)。均不是强哥德巴赫反例，也没有否定较弱的主弧正下界。
- 筛法奇偶障碍关心按重数计的素因子数，不是整数 n 自身奇偶。研究台已收录[无素数权模型](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/WheelLocalParityCountermodel.lean)：在规定的误差内通过指定的整除、Möbius、Liouville 检验，却在每个素数上取零。这只限制这些观测的判别力，不等同于真实 N−p 的模型。[红队问题](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/research/checkpoint/红队任务拆解2.md)的思路可以照搬：先说清能观察什么，再找通过检验却没有目标重合的模型。

**在本题的反模型〔纸笔〕**：Z 取偶数个连续整数。两支取 e₁(Z)=Z mod 2，e₂(Z)=1−e₁(Z)，令 qᵢ=Z+eᵢ。两支的误差直方图完全一样，实际 q 却永远一偶一奇。故不能把五个方向的余数直方图相似当作重叠证据。这是人造序列，不是棋局。我们需要的是正比例的重合行，不是像哥德巴赫那样不留任何例外。

**本机实际用到的思路**：行重合与边际分离 (local material not included)（182、316 行）；支撑盈余 (local material not included)；窗口缺陷分组 (local material not included)。没有向 Orbit 导入 Lean 4.36 的库、筛法或 GRH 依赖。

## 2. 独立 Lean 引理：只向上跨过的整数计费

[Crossing.lean](Crossing.lean) 只 import Std，使用本机 Lean 4.33.1。令 Z 从 a 起取 L 个连续整数。每条整数序列 fᵢ(j) 是第 i 支在 Z=a+j 处的真钟。只用端点 fᵢ(0)≤a+33 与 fᵢ(L−1)≥a+L−1−15。定义

    J = Σᵢ Σ_{0≤j<L−1} max(0, fᵢ(j+1)−fᵢ(j)−1)。

- ClockCrossing.shared：所有支共同取到的不同整数至少 L−48−J 个。每支可以选不同的 j。
- ClockCrossing.noHoles：若每次 fᵢ(j+1)≤fᵢ(j)+1，则 [a+33,a+L−1−15] 里的每个整数都由每支取到。

证明：从左往右看某个目标整数 t，第一次到达或超过它时，没取到 t 就一定是某一个上跳跨过了它。从公共区间删除各步跨过的整数；重复删除只让估计保守。48 只在公共区间两端合计扣一次，不是每支扣一次。两个定理的 #print axioms 均为 [propext, Classical.choice, Quot.sound]。这里只验证有限序列定理，未把棋规或极限计数伪装成 Lean 结论。

## 3. 怎样接回正式结果〔纸笔的条件推论〕

取 n=54m+ρ，0≤ρ<54，H=⌊m/10⁶⌋。令 B=(x,y) 在 (9m,18m) 各 ±H 内，S=(u,v) 取 u≥v≥⌈2n/3⌉ 的远处三角区。取 |h|≤H，Z=24m±H 范围内逐整数变化，k=Z−2x。对应 FolioFork 的第二组 (local material not included)，五个 W 是

    (x−k,y+3m+h), (x+h,y+k), (x+k,y+h),
    (x−3m+h,y−k), (x+3m+h,y−k)。

固定 B、S、h 后每一支是一条线，五支几何 Q=2x+k=Z；各自沿 Z 移动，取真值 q。充分大 n 时都在原严格邻域，S 不与 B 同线（u−x > v−y > 0），不与白王重合，双王不接触。已有真钟误差 (local material not included)给出上述端点。各支在同一真 q 处所用的 Z 最多相差 48，不影响另一个钟 p 的线性分离。

**只需一个平均条件**：例如对固定正比例的 (B,S,h) 有 J≤(1−ε)L，ε>0 固定。每组三元参数就给出 Ω(n) 个共同 q，总计 Ω(n⁶) 个 (B,S,h,q)。同一支在确定 B、S、q 后，不同 h 对应不同白王，所以各行五支计数的最小值求和也是 Ω(n⁶)。每行分离的五簇至少漏一簇；把任意四答案表和原五答案表取并，用已证的固定长度上界及原五答案表在这些支上全命中，得到严格损失。若需按原文取 2x、2y 为 72 的倍数，也仅损失常数密度。

**没证的部分**：真实棋局在上述开区域内是否满足上跳预算。不要尝试全盘相邻 Lipschitz；下一步只攻远处三角区第三支（白王在黑王右边），沿远离黑王方向比较相邻两格。先试 q(k+1)≤q(k)+1；若不成立，检查异常是低维还是在长度 Θ(n) 的区间内反复发生，按 J 计费。即便强假设失败也不要丢掉弱版。

## 4. 哪些是实际计算

[复算程序](recount.py) 从原 Lean 源码提取两种几何价格，按 min(max(...)) 的严格活跃线性式匹配五支；不是把小盘硬说成已经进入渐近证书的极小邻域。只统计合法的原后局，换车后按同一坐标查 p。每个滑子位置至多计一次，只要存在同一 q 行即可。

- 36×36，B=(6,12)。五支全取 k=4，零个滑子位置能对上同一 q。预设 k=(4,5,3,4,4)，目标 q=16，1296 个候选滑子位置中 695 个有五支，684 个能选五个不同的 p，其中 9 个能两两至少差 3。
- 42×42，B=(7,14)。五支一律 k=4 或一律 k=5，两种都为零。各支可独立选 4、5 时为 583 个；仅给第三支再加 k=3 时为 1354 个，其中 1307 个能选五个不同的 p，26 个能两两至少差 3。固定使用与 36 盘一样的 (4,5,3,4,4)，则 q=18 时为 1045 个，其中 1020 个能选出五个不同的 p。
- 具体见证：42 盘 B=(7,14)，S=(36,13)，白王按支放 (3,17)、(5,19)、(10,13)、(4,9)、(10,9)，q 一律为 18，p 分别 47、43、38、57、51。这里最小间隔 4，因此该行容差 1 时四个答案不够；不是渐近证明。

**同一支的相邻步**：固定 B、S 和空闲坐标，只比较同一支两王切比雪夫距离 k→k+1。远区 u≥v≥⌈2n/3⌉ 且起点 k≥3，在 36、39、42、45 四组有限数据中，31,996 对里 28,514 对加 1，3,482 对不变。没有加 2 或更多。这没有用下述精确偏移的附加筛选。39 盘使用 B=(6,13)、(7,13)、(8,14)，各支 k=3…8 的严格区，23,023 对；这次只求后钟。45 盘测试五组 (B,k)，逐组取 120 个远区滑子。样本彼此相关，不是独立随机试验。

**两个真实的边界反例**：42 盘在远区外，B=(7,14)，S=(0,3)，W=(10,15)→(11,15)，q 从 17 跳到 19；这盘远区外的相邻样本有 1,098 次加 2、38 次加 3。45 盘 B=(9,17)，W=(11,17)→(12,17)，k=2→3，120 个远区滑子均从 20 跳到 22。因此不加位置或距离条件的强版都不应当作目标。

**较强但非必要的猜测**：按五支顺序 q−Q 可能局部等于 (0,−1,+1,−1,−1)。探索中在远区再要求 | |Wₓ−x|−|Wᵧ−y| |≥3，第二支避开 Wₓ=x+1，36,855 个位置满足。这里统计的是位置而非相邻对；筛选来自观察，不是独立定理。后验指定这五个常数比上跳预算更冒险，别把它当证明前提。

## 5. 复算

在本目录 PowerShell 7 运行：

~~~powershell
py -3.13 -X utf8 -I -B .\recount.py --orbit .\input
& '[local path omitted]
# 可选：已有本机求解器时，重求 42 盘。其余盘按需换 --n。
py -3.13 -X utf8 -I -B .\recount.py --orbit .\input --n 42 --engine '[local path omitted]
~~~

[probes.json](probes.json) 包含压缩过的手数、校验值与整盘计数。默认复算不启动引擎，重建取样顺序、检查源文件哈希、按记录重算行重叠与间隔。原取样用 Scale 的无限半径规则，mask=15（后）、3（车）。另从发布包 numeric/Scale.cpp 在独立目录用 MSVC 14.44.35207 重编，42 盘两种棋各 68,796 个查询与原记录逐项相同。这是同源码复现，不是第二套独立棋规实现。棋规没有交给本页 Lean 引理核验。

