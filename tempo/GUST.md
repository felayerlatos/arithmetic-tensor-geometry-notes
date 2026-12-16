# 按预印本的答案倒推：一盘棋里，第三轮才亮起的两条线

[导览](README.md) · [棋理与坐标](COMPASS.md) · [筛选证据](INVERSE.md) · [多盘叠加](GUARDS.md)

这里把两篇预印本当作正在使用的数学输入。**取结论，再反问什么棋局会给出它要求的表。** 下面分清三类结果：棋局语义等式用 Lean 从规则证明，预印本的定理引用原文，应用中的代数与不等式一部分用 Lean 核验，其余给出可逐行检查的推导。不把后两者说成预印本全文已经形式化。

## 1　倒推的靶子

地面四个位置固定为 $X=(-1,0),Y=(0,1),U=(0,-1),V=(1,0)$，分别放棋局坐标 $i,j,a,c$ 的标签；它们不是棋盘上测量的长度。要两对标签分别共享，目标就是
$$
T(i,j,a,c)=[i=c][j=a].
$$
独立的共享指标不是四方共知的一个大标签。按[算术张量几何，平面上的谱价格与两误差定理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L277)，一条 $D$ 值线的价格是端点距乘 $\log_2 D$；两条独立线价格相加。若两对各有 $2^k$ 个字母，$w(T)=4k$。四点凸包半周长 $\Delta=2\sqrt2$ 是把一个比特同时送到四端的成本，在普通和的估价中也会用到。不要把 $\Delta$ 直接当两条线的总价。

[坐标构造](COMPASS.md)把 $T$ 放进**一盘棋**。令 $x=h+2i$，把白方最少强制将死手数记作 $q$，$P_r$ 表示从 [R5](R5.md) 开始做 $r$ 次白黑成对的最坏应答更新：

$$\begin{aligned}
P_0=P_1=P_2 &= 2x+1,\\
P_3=q &= 2x+2-T,\\
[\text{预先指定的横移将军不是最优着}]&=T.
\end{aligned}$$

最少边长为 $4h+4\cdot 2^k+4\cdot 4^k+25$（$k\ge1,h\ge4$）。变化的是估值输出，不是说第一轮的候选着表、或者坐标本身没有信息。**同一着在任何输入都合法且不送后**。它实际始终要 $2x+2$ 着，而贴身将军有时可以抢先。见 [Gust.Table.score, action, jump, robust](GustPrice.lean) 与 [Compass.Frame.sharp](CompassWidth.lean)。

## 2　为什么这个变化也发生在未经加工的实数值上

前三张表只依赖 $i$，是非零简单张量，价格 0。第三轮的真手数是**整数**，且 $q\equiv T\bmod 2$。直接对 $q$ 调用预印本：

1. 固定 $k$；另取独立放大长度 $m$，让原文的 $Y=T$, $Z_m=q^{\otimes m}$，分母位 $b_m=0$，模数位为 1，范数误差 $L_m=0$。$T^{\otimes m}-Z_m$ 逐项为偶数，可放入允许任意大的模误差。
2. [逐份下界](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L279-L301)给出 $\liminf_m\mathcal P(Z_m)/m\ge4k$。单个谱乘法性与对全体谱取上确界给出 $\mathcal P(Z_m)=m\mathcal P(q)$。于是 $\mathcal P(q)\ge4k$。
3. 中心星形方案能以 $4k$ 生成任意这四种维度的表。故 $\mathcal P(q)=4k$，是**每个 $k$ 都取等**，不是拟合。整个论证没有先从 $q$ 减去一个依赖输入的基线。决策位本身就是 $T$，直接同价。

所以在这个模型中价格是 **$0,0,0,4k$**。它不等于手数增加 $4k$；棋上只差一着。这里用的预印本正好把“某张 0/1 表很贵”提升到“给这张表加上任意逐项偶整数也不能更便宜”。这一步看奇偶图本身并不能代替。

**其他两种验证对象。** [ShoalBoard](ShoalBoard.lean) 用 $W=B+(-1,2)$，给出第一轮就出现的 $T$；真值的奇偶方向相反，[ShoalLens](ShoalLens.lean) 通过端点上的线性变换后使用同一个定理。[Brim](BRIM.md) 固定黑王，四个字母各两值，改的是白王、白后的横纵坐标；它的多盘代价也严格上升，但不能把它混作这里的单盘结论。

## 3　能从这个价格读出什么算法界

允许每个乘积项各选一种**整条标签**分组：
$$A(i,j)B(a,c)\quad\text{或}\quad C(i,a)D(j,c).$$
第一种分开两王和后，第二种分开横纵轴。每个因子任意，域上相加，允许抵消。分组内可做任意复杂的局部计算，同一项却不能把部分比特用第一种分法、剩余比特用第二种。若只取一种切法，目标的展平是 $4^k$ 阶置换矩阵。

混用两种切法，最小总项数的指数为
$$\lim_{k\to\infty}\frac{\log_2 m_k}{k}=\sqrt2.$$
原因：[欧氏预印本，移位交叉分解](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L21-L38)提供整数系数的上界，[交叉指数的尖锐性](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L146-L185)给任意域的下界。两组的最大秩和总秩最多差一个因子 2，矩阵秩就是该组最少乘积项数。原文宽度是 $2^{k+o(k)}$，对 $(1\pm\epsilon)k$ 的构造截取或补齐本题字母表，令 $\epsilon$ 下降到 0。真钟 $q$ 与 $-T$ 只差一个单项，最小项数之差至多 1，指数相同。按最小盘边长 $n$，固定 $h$ 时为 $n^{1/\sqrt2+o(1)}$。

**别混同计算模型。** 读全局坐标、直接比较两个整数，棋上只用常数次算术运算。上式不是任何程序的时间下界，也不是 GPU 物理通信量的下界。它回答“若只允许这两种局部表再相乘相加，最少要多少项”。

## 4　允许误判也要付代价

预测用整数乘积之和 $Z$。判断次优时只读奇偶；预测实际手数时要求整数值完全正确。两种情况的错误数均在**全部 $16^k$ 个输入**上统计，漏报、误报都算错。以真命中的 $4^k$ 为分母，$g=1-\#\text{错}/4^k$。全猜“不慢”或总报 $2x+2$ 对应 $g=0$，避免拿全表正确率接近 100% 自欺。

若 $0\le\delta\le\sqrt2$，总项数 $\le 2^{(\sqrt2-\delta)k}$，则
$$g\le 8\cdot 2^{-\delta^2 k/(8\sqrt2)}.$$

**条件推导。** 令 $P(A)=2^{(\mathcal P(A)-4k)/\Delta}$，零表取 0；$E(A)=\|A\|_F/\|T\|_F$。乘幂时用 $4km$ 和 $\|T\|_F^m$ 归一化。普通和由分块直和经局部映射得到，对归一化的谱价有次可加性；星形上界给任何单表 $P\le1$。两种账同时指数小违反上述逐份下界，这就是 [TwoBills.Barrier](market/TwoBills.lean) 的来源。

写 $B=Z\bmod2$，$L=T-B$。把 $(B+L)^{\otimes m}$ 按每个位置选 $B$ 或 $L$ 展开。每串可把 $B$ 换为 $Z$，算谱价，差额全是偶数；也可保留原串算范数误差。逐串选两者更低的一项，以几何平均控制每次较小值之和。如果下式右侧小于 1，两张账都指数小，矛盾：
$$1\le\sqrt{P(Z)E(B)}+\sqrt{P(L)E(L)}.$$
当 $g\ge0$，$E(L)^2=1-g$ 且 $E(B)\le2$。代入得 $g^2\le32P(Z)$。按切法分组，每组用两个内点收拢四条线，中心连接传该组的秩。取 $a=\sqrt2\delta/4$，每组总线长不超过
$$4k\sqrt{(1-a)^2+a^2}+2\sqrt2a(\sqrt2-\delta)k\le4k-\delta^2k/2.$$
相加，开平方，得所示界。对真手数，奇偶错误必然也是整数错误。见 [Hubs](market/Hubs.lean)、[Parity](market/Parity.lean)、[ChessParity](market/ChessParity.lean)、[GustPrice](GustPrice.lean)。这些 Lean 定理的 `Market` 是显式参数，绝不是把原文当作新公理偷偷加入内核。

这是便于比较的基准式。若两类乘积预算不同，见[分开计费](ARC.md)。
