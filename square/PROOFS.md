# 从一对后着到一条可检查的定理

[先看棋](README.md)　·　[离线演示](lab.html)　·　[一般几何证明](BOUNDARY.md)　·　[本机复核日志](verification.txt)

## 先读结论的量词

固定两个候选，白方只能二选一。只在回答会变的格子建立输出。每格的两种回答重新命名后，整个关系恰好是“所有输出都取同一位”。这里研究的是**精确生成这张联合表**，不要求比特在时间上从某一格发出。需要指定源格也读出该位时，把源格作为额外输出，价格可能随之改变。

一张图，平行边可以，任意域，边只载独立二元指标。每个顶点只能使用自己的输出和接到自己的边。对所有内部边值求和，对顶点系数求积，必须得到目标表的每一个系数。不要把这张图等同于真实机器上一组线程收发消息。

- **下界**：任意正整数 $k$，制备 $k$ 个相互独立的共享位，任何合规图的总长度都至少是 $kC$。允许任意多个（有限）中继、任意位置。
- **上界**：任给误差 $\varepsilon>0$，存在起始规模 $n$，**每个** $k\ge n$ 都有精确实现，长度至多 $k(C+\varepsilon)$。逼近的是价格，不是棋规或张量系数。
- 两段合在一起才称 $C$ 为最低渐近成本。四格的 3、6、8 是另外的**有限**最优值，有更严格的端点限制。

## 1　九宫格：不需要先信一般定理

沿着以下顺序读就够了。坐标从零起，例中黑王 b4 是 $(1,3)$。代码的格子顺序与网页的阅读顺序不同，比较时按坐标，不按位号。

1. [Crown.lean](Crown.lean)：`initial`、`legal` 对接 [OriginalSpec](input/src/OriginalSpec.lean) 的起局和着法；`center`、`neighbor` 分别证明中心与邻格的语义。`rim_menu`、`safe_menu`、`full_menu` 验出三个亮格集合。`decode` 证明每个亮格只看自己的答案就能读出同一个选择。没有暗中让各格选择不同白着。
2. [Wires.lean](Wires.lean) 的 `Paid.Makes` 是模型定义。[Picture.lean](Picture.lean) 先对任意输出张量给出每个割的分解。沿任意分开端点的割，把边值按跨割、左侧、右侧分组。若有 $a$ 条跨割边，展平矩阵至多是 $2^a$ 个秩一矩阵之和，目标里却有 $2^k$ 阶单位阵，所以 $a\ge k$。`Makes.cuts` 使用 [Peel.lean](Peel.lean) 的矩阵秩引理。
3. [Tents.lean](Tents.lean) 与 [Grid.lean](Grid.lean)：给每个亮格一个圆盘，使任意两半径之和不超过圆心距。每个半径从外向内切图，每层都至少切到 $k$ 条线；各圆盘内的开销不会重复。形式证明用有限高度分层，不需要积分。三个实例的半径之和恰为：

| 亮格 | 非零半径 | 每份下界 |
|---|---|---:|
| 第一组 | 四角各 1 | $4$ |
| 第二组 | 四角各 1，中心 $\sqrt 2-1$ | $3+\sqrt 2$ |
| 第三组 | 四角和中心各 $\sqrt 2/2$，四个边中点各 $1-\sqrt 2/2$ | $4+\sqrt 2/2$ |

4. [Cycle.lean](Cycle.lean) → [Polygon.lean](Polygon.lean) → [Every.lean](Every.lean) → [Rates.lean](Rates.lean)：用同一球面上的整数向量编码。`no_mixing` 排除不同标签拼接，`assemble` 把组合构造落到实际的局部系数，`fill` 和 `every` 处理任意精度和全部充分大的批量。沿一条环走一周，在大批量下只需付一半周长；非输出顶点可作中继。
5. [Extreme.lean](Extreme.lean)：`rim_exact`、`safe_exact`、`full_exact` 分别把上下界合拢。任意非空严格子集都能放进一条覆盖八格的环，最坏为六条单位边和两条对角边。[Pairs.lean](Pairs.lean) 的 `common` 保证只比较将军和可走性时至少有一格不变。如果两着都不让黑王立即吃后，加入吃后标记也不改变这点；故 `upper_safe` 适用。全九格的极值要保留“可走”与“可吃后”的区别。

**边界**：这里固定两种选择落子后的双王位置。空集不要求共享输出；一个亮点只需本地产生，二者价格都为零。Lean 证明的三个例子均非空。没有使用求解器的手数去证明任何几何下界。

## 2　一般定理：排序后给出可核验条件

[Exact.lean](Exact.lean) 的 `Paid.Circle.Exact` 明写上面的两个量词。`boundary` 要求边界顺序满足 `ordered`；`one_interior` 要求不同边界端点、[三个相交条件](Insertion.lean)、每条邻边绕路至少 $2t$，且最后一条邻边的绕路正好是 $2t$。任意伪度量空间、任意数量端点，只按这些条件使用。平面凸包导出条件和极限解释见[纸笔版 §3–5](BOUNDARY.md)。

- [Lift.lean](Lift.lean) → [Split.lean](Split.lean) → [Dual.lean](Dual.lean)：为保留每个端点割的下界，先把网络加倍，逐次消去非端点。三角不等式保证线长不增加。最后把割权换算为原网络价格。
- [Telescopes.lean](Telescopes.lean) → [Circular.lean](Circular.lean)：把环上距离表示成区间切割之和，相邻差分求和相消，回收半周长。
- [Clip.lean](Clip.lean) → [Insertion.lean](Insertion.lean)：先把内点周围的一小块压成零距离，逐边证明压缩后的长度与取出的深度差之和不超过原长度。前一项收回边界半周长，后一项收回内点加价。`Paid.Circle.one_interior` 的上界把内点插到绕路最短的空隙。
- [Inset.lean](Inset.lean) 是额外保留后起点的五个端点例子，单独核过相应割规划的代数下界。不要把一内点公式直接推广成多内点旅行商等式。

## 3　如果准许把多张图的输出相加

[详细论证与 100 份示例](SUMS.md)。不要把图内的边值求和误认为多张图。

- [Balance.lean](Balance.lean) 和 [Diagonal.lean](Diagonal.lean) 重证 Naslund 的对角表分割秩下界。每个乘积可用不同的分割。
- [Alternatives.lean](Alternatives.lean) 的 `Layout` 允许各图有自己的有限顶点集、边集和放置，`addsTo` 只要求最后的和准确。`budget`：图数乘 $2^r$ 仍小于 $2^k$ 时，必有某一整张图的所有端点割都至少有 $r+1$ 条线。没有把“每个割都有一张图”偷换成“同一张图支付所有割”。
- [Prefix.lean](Prefix.lean) 的 `achieve` 将图号作为共同前缀，精确给出上界。`pay` 和 `spend` 把割下界兑换成线长。
- [Tradeoff.lean](Tradeoff.lean) 的 `edge_price`、`safe_price`、`all_price` 接回三个真实菜单，`safe_count`、`all_count` 给出每张最多 400 单位线长、100 份时的 1,024 和 65,536 必要张数。`Circle.edge_trade` 与 `Circle.interior_trade` 不限端点数。[Exponent.lean](Exponent.lean) 证明临界指数的上下两侧。

## 4　有限四格：为什么第三份才省线

[Tactic.lean](Tactic.lean) 先证整族棋局，`Room` 给出可平移的边界条件，`four_squares` 把 e4 的答案反转后得到同一位。[Transfer.lean](Transfer.lean) 的 `table_iff` 把 $k$ 份真实选择变成四端对角表，`TacticalSquare.price` 把最优值送回该表。

这段不增加中继，只允许四格间六种连线（含对角、允许重边）。[Graph.lean](Graph.lean) 中每个端点度数至少 $k$。若某个端点正好等于 $k$，该处的展平矩阵必须可逆，可剥掉端点，剩余三点仍需制备同一标签。对三点再用一次这个观察，排除了 $k=2$ 时总共五条线的可能。若各点都不饱和，度数和至少 $4(k+1)$。得到前三个下界 3、6、8。

[Code.lean](Code.lean) 的 `tree` 给前两项。第三项将三个比特写成 $x\in\mathbb Z/4$ 和 $a\in\{0,1\}$。依环序发送 $x,x+a,x+2a,x+3a$，每条边两位。若四格认定的增量依次为 $a,b,c,d$，相邻颜色一致会推出 $a+b+c\equiv3d\bmod 4$。两边都在 0 到 3 内，只能四位相等，再推出四个 $x$ 相等。故八条单位线足够且最优。这里的模 4 只给标签编号，不要求底域特征。

## 5　解码接口：能压一轮，不能压整盘

[Ray.lean](Ray.lean) 处理白王挡线。[Stencil.lean](Stencil.lean) 的 `far_codes`、`all_codes`、`recover` 说明解码者知道盘长与双王时，17 种远后码或 45 种通用码足以恢复本轮将军、合法应手、吃后。远指切比雪夫距离至少 4。[Sharp.lean](Sharp.lean) 的 `sharp17` 和 `sharp45` 在 15×15 上给出不可进一步缩小的实例，解码者不能额外读取旧后位。17 种来自同一旧后位；45 种允许不同旧后位。

[Game.lean](Game.lean) 的 `encoder_exists` 证明存在正确编码器，`same_game` 对**任意正确编码器**与任意着数递归证明游戏等价：先固定同一白着，再检查所有黑应；递归仍传真实后位。[window.py](window.py) 是单独的可运行实现，不冒充 Lean 导出的程序。`Qg2+ / Qh2+` 的余钟反例和 456 项旧样本的复查均属计算。

## 6　十字四格：同一位置可以有两种张量

[棋盘](diamond.html) · [四着与单份筛选](DIAMOND.md)。白王 h3、白后 f7、黑王 d4。选择 Qa2、Qf1、Qb7、Qg6。字母表的每一位都是重新在同一起局选一次，**不是从上一份的后位继续走**。

1. [Diamond.lean](Diamond.lean) 用原棋规逐项证明局部信号。四着是 0000、0110、1001、1111。只取首尾两着得到四端共享一位；四着全取恰好是两对独立相等。令西、北、南、东的字串依序为 $x,y,u,v$，真实条件就是 $x=v,y=u$。
2. [Twin.lean](Twin.lean) 和 [TwinNetwork.lean](TwinNetwork.lean) 用两次分层割证明任意伪度量中两对独立线的网络最优成本。[DiamondCost.lean](DiamondCost.lean) 的 `four_lower`、`four_upper` 得到每个批量恰为 $4k$；两着菜单的 `shared` 给出极限 $2\sqrt2$。这是按线长收费，区别于下面的项数。
3. [Elbow.lean](Elbow.lean) 与 [Switch.lean](Switch.lean) 区分整批分组、逐位换分组、域上组合和无相消的逻辑并集。[DiamondRate.lean](DiamondRate.lean) 的 `same_problem` 双向转写并保留每一个候选系数表。逐位可换的精确带符号项数 $2^k$ 与逻辑并集的 $4^k$ 不依赖预印本；整批分组的共同指数 $\sqrt2$ 则引用外部交叉定理。
4. [FilterMenu.lean](FilterMenu.lean) 的 `common` 证明 e5 是四着共同的黑应，`actual`、`no_two`、`three` 处理**去掉 Qg6** 的单份关系。筛掉的理由是双求解器的余钟计算，不借此声称 Lean 已算出 9 着。

## 7　算术输入与本地推导的分界

[完整证明](ARITHMETIC.md) · [筛选表上下界](TRIDENT.md)。注意：没有新增公理，不等于没有使用外部数学定理。引用的理论写成定理前提或留在纸笔桥接中，不能只看 `#print axioms` 就声称整篇预印本通过了 Lean。

| 模块 | Lean 检查的事情 |
|---|---|
| [TwoBills](TwoBills.lean) | `Bill` 是一份归一化成本；`Barrier` 是明确的模 2 误差阻碍。假设该阻碍，`amplify` 与 `compare` 对每个展开项择低支付，给出平方根不等式。 |
| [Frobenius](Frobenius.lean) · [Parity](Parity.lean) | 将第二笔成本实现为范数；错行数等于误差能量。用零中心加价，推出净找回率平方至多为谱成本的 32 倍。 |
| [Hubs](Hubs.lean) · [ChessParity](ChessParity.lean) | 优化双中心参数。分组以后每一切法只需一个秩通道。`Market` 明列算术阻碍、中心上界、次可加及单切法价格条件；`strong_converse` 以它为前提，结论的分母从真实菜单证明是 $4^k$ 而非 $16^k$。 |
| [Checksum](Checksum.lean) · [HashCuts](HashCuts.lean) · [Logical](Logical.lean) | 两个切法共用一个加法校验和，精确计数碰撞；另有逻辑并集独立的真假命中界，后者不需要谱理论。 |
| [Trident](Trident.lean) · [Balanced](Balanced.lean) · [Assemble](Assemble.lean) | 每份去掉 Qg6 等价于不交条件。每对可接受字串恰落在一个块里，两个字母表大小至多相差一倍。给定完整交叉的配方，按块嵌入后求和，仍使用整批分组。 |
| [Boost](Boost.lean) · [Partial](Partial.lean) | 在有限群上异或平移表，真行覆盖不够四分之一时每步期望增加至少原支持的一半。不会产生假行，且对应同一分组的重新标号。`partial_lower` 对接条件式强反向界。 |
| [Layer](Layer.lean) · [Slices](Slices.lean) | 二元域配方升到整数，取任意标签子集并补零到 2 的幂。对重量层数出互不相交的有序对，得到 `Trident.bound`，输入是二项系数、份数与完整表的 `Market` 条件。 |
| [Smooth](Smooth.lean) · [PacketTree](PacketTree.lean) | 可变长分包对两侧的增宽不一定相等。平滑最大值，证明任意满足局部预算的树，在根节点的成本不超过 $3^{18}\lambda^k 2^{129\sqrt k}$。具体的局部预算用 [packets.py](packets.py) 独立算出，不是 Lean 的内置事实。 |
| [Buckets](Buckets.lean) · [FanCounts](FanCounts.lean) · [Merge](Merge.lean) · [FoldTable](FoldTable.lean) · [FoldRate](FoldRate.lean) | 同时压缩两端，数二阶矩、奇数桶和两类碰撞，重写两种切法，推出 [方形有限下界](FOLDING.md)。 |
| [Ceiling](Ceiling.lean) · [FoldCap](FoldCap.lean) | 非零对角数的平方至多是秩乘非零总数；由此限制单张方形的得分。 |
| [Masks](Masks.lean) · [MaskedMerge](MaskedMerge.lean) · [ThinSupport](ThinSupport.lean) · [Noisy](Noisy.lean) | 有错方形：掩码避免抵消，报告数不增长，稀疏命中也能迁移；仍以前述谱条件为输入。 |
| [RectHubs](RectHubs.lean) · [RectParity](RectParity.lean) · [RectHash](RectHash.lean) · [CleanRect](CleanRect.lean) | 两侧对数宽度不等时倾斜放置双中心，校验和、有限误差界与无错式。外部输入在完整长方形上。 |
| [BinaryColumns](BinaryColumns.lean) · [RectLift](RectLift.lean) · [Subcube](Subcube.lean) | 一张二元编码在至少四分之一的指定子立方体上是双射；由此精确抽出长方形。 |
| [Strip](Strip.lean) · [RectChess](RectChess.lean) | [三着表提取与反向限制](RECTANGLE.md)，包括二项系数、长宽比与项数界的接口。 |
| [OneSide](OneSide.lean) · [BilinearMask](BilinearMask.lean) · [FanMask](FanMask.lean) · [FanBound](FanBound.lean) | 保留一侧，只压另一侧；任意误报下仍可救出指定命中的八分之一，接到 [FANS 式 (D)](FANS.md)。 |
| [FanCap](FanCap.lean) · [TiltCap](TiltCap.lean) | 给定四个局部线性映射，分别按邻居数与目标短边给出秩分解，取较小者后求和；任意有限关系、批量和权重的上限式 (E)。 |
| [Holes](Holes.lean) · [Contrast](Contrast.lean) · [TwinsCost](TwinsCost.lean) | 缺格收缩、三角矛盾、[同度子表](HOLES.md)与真实四份记录的对应。A 恰需 3 项，B 至少 4 项。B 恰需 5 项的最后提升见纸笔证明。 |
| [Wedge](Wedge.lean) · [Tiles](Tiles.lean) · [SixTiles](SixTiles.lean) | 两份完整表与筛选表都有 7 项；三份筛选表有 15 项。这里只说构造，不说最优。 |
| [Octet](Octet.lean) | [完整表三份](TURN.md)：二次型生成颜色和符号，内核查 4096 格，并对接任意域上的 16 项。16 项下界直接用 [Green 定理 1(c)](https://doi.org/10.5281/zenodo.24524131)，另附[纸笔数点](FIFTEEN.md)，不算作 Lean。 |
| [Spokes](Spokes.lean) | [两份下界](TWO.md)中平衡拆分的两个线性代数步骤；其余论证与二元域的 2+4 有限排除另列。 |
| [Thin](Thin.lean) · [Corner](Corner.lean) | 长条形等价时两组各占一半，四格块与单点的奇偶计数障碍。如何用它们得到[三份受限最优](TILES.md)在纸笔版说明。 |
| [PathDegree](PathDegree.lean) · [PathCutoff](PathCutoff.lean) | [同度分离](SEPARATION.md)的整数权重、按边分配、任意份的度上限、有理斜率与百万份有限推论。后者显式要求桶的尺寸、命中、报告数条件及谱输入。 |

**纸笔部分**：为外部条件选取论文的复谱价格上确界，说明中心与双中心接线、引用两误差下界。完整长方形的渐近代价另引用欧氏交叉定理。阶乘估计、极限、概率分布优化、[独立拼块的代价](RECEIPTS.md)、[任意关系的门槛及其对偶](THRESHOLD.md)不是 Lean 定理。[arithmetic.py](arithmetic.py) 独立核对构造、若干有理区间与有限数字，[direct.py](direct.py) 核对两种归约指数和门槛，[分包上界](PACKETS.md)另有整数预算证书。

## 8　复现

解压后保持 `square/` 与 `bridge/`、`axis-scan.py`、`axis-scan.json` 的相对关系。进入 `square`。单看 [lab.html](lab.html) 或 [diamond.html](diamond.html) 不需要任何环境或网络。其余命令用 PowerShell 7，UTF-8。

~~~powershell
# 仅计算与交互逻辑，Python 3.13 标准库和 Node 24，无第三方依赖
pwsh -NoProfile -File ./verify.ps1 -Quick

# 取任意整数棋格；两种界不合时输出区间，不冒充精确解
py -3.13 -I -B -X utf8 ./site_cost.py --copies 100 a3 a5 b4 c3 c4 c5

# 打印三着表两份的七个乘积，复算固定重量层的有限下界
py -3.13 -I -B -X utf8 ./arithmetic.py --show-seven --layer 36000 11000
py -3.13 -I -B -X utf8 ./packets.py

# 任意 0/1 表：精确、容错两种归约指数与临界命中量
py -3.13 -I -B -X utf8 ./direct.py 110/110/001 --threshold
py -3.13 -I -B -X utf8 ./direct.py 110/011/100 --check --threshold

# 有限排除：只检验两份筛选表的 2+4 拆分
node ./two.cjs

# 可选：重跑四条斜线的候选构造，不计入常规验证
py -3.13 -I -B -X utf8 ./diamond.py --discover

# 已有本机 KQK 工具链时，全套复核（含两个独立求解器）
pwsh -NoProfile -File ./verify.ps1 -Engine '[local path omitted]

# 只重新编译 Lean；-Jobs 1 会改为串行
pwsh -NoProfile -File ./verify.ps1 -LeanOnly -Jobs 3
~~~

- 不指定 `-Engine` 仍会从头算出棋钟，只是不比对另一个程序。`replay.py` 按“存在同一白着，对每一合法黑应”递推，明确排除逼和和吃后；`board_check.py` 复算网页的 21 行，`lab_check.cjs` 载入网页中的原脚本，比较 420 个有序选择、512 个图形、5 种批量的图数下界及操作按钮。`diamond.py` 比对第二盘的原局与 24 个后继，分清 e5 单支与所有黑应。网页测试还覆盖四位表所有 16 行、两条误收、三档 e5 门槛和容错公式。`site_cost.py --check` 用整数根式区间比较和独立最短环动态规划；最短环复核的是构造，**不是下界来源**。
- [verify.ps1](verify.ps1) 只往 `.verified/` 写编译产物。默认从 `[local path omitted]` 读取 Lean 4.33.1 和已构建的 mathlib（`0df444a360eaa60ab8c11dca51a86af692955474`），可用 `-Formal` 改目录。另有已编译 mathlib 的机器可预设 `LEAN_PATH`（含其依赖），指定 `-Lean` 为对应 Lean 可执行文件。压缩包不含运行时、求解器、mathlib 或中间编译文件。
- 输入棋规复制自本机 `MathWorkbench/release/Orbit/src/OriginalSpec.lean`，原样保留。[来源声明](input/third_party/open-math-agents/NOTICE) · [许可](input/third_party/open-math-agents/LICENSE)。旧扫描只调用其内存计算入口，不执行文件末尾的输出步骤。源码摘要、编译及 `#print axioms` 结果见[验证日志](verification.txt)：先完整核过 97 个模块，再单编 Octet、读出其 5 个公理报告并检查更新的棋盘，未为这个增量重跑前 97 个模块。
