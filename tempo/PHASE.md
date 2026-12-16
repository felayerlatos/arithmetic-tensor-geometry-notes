# 不按补项分包：让两种切法消掉奇数次重叠

[从哪张真实手数表来](BRIM.md) · [前一版上界和现行下界](SAIL.md) · [精确演算](crossphase.py)

**状态：本轮纸笔推导和独立小规模复算，尚非 Lean 定理。** 沿用 [SAIL](SAIL.md) 的特征零、两种整串分组和多盘**乘积**口径。下界仍来自[算术张量几何](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L279-L301)和[欧氏双中继估价](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex#L145-L185)。现在把上界从 $1.82523830$ 改进到
$$
m_k\le 4\cdot 2^k \sum_{s=0}^{\lfloor k/4\rfloor}\binom{k}{s},
\qquad
\limsup_k \frac{\log_2 m_k}{k}
 \le 1+H_2(1/4)=1.811278124459\ldots .
$$
这里 $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$。这是能写出每个因子的算法，不是把两张表的实测耗时作比较。小 $k$ 可与逐项列出的 $4^k$ 取较小值。

## 1　先让手数显出一个异或守恒式

实际单盘钟是 $M(i,j,a,c)=r+[j=a](i-1+(2j-1)c)$，$r\ne0$。令 $b=1-a$，引入两个求和位 $x,z$（不是棋盘坐标）：
$$
G(x,j,b,z)=[xz=0]\,[x\oplus j=b\oplus z](-1)^{jz}.
$$
在第一端用行 $(r,r+i-1)$，第四端用列 $(1,-c/r)^\top$，夹住 $G$ 得到 $M$。逐项看，$x=z=0$ 贡献 $r[j\ne a]$；另两项合计 $(r+i-1+(2j-1)c)[j=a]$。操作都是局部线性映射，取 $k$ 次幂仍不增加任何切法的项数。

**顺带得到一个反向桥。** 这两个二阶变换的行列式分别为 $r$ 和 $-1/r$，第三端只做翻转。所以二者其实是局部可逆的，$G^{\otimes k}$ 与 $M^{\otimes k}$ 在每个 $k$ 上的两类项数可行域相同。下一轮可以直接研究 $G$，无需再代棋盘尺寸和手数常量。

## 2　把两个坏答案加出好答案

现在字母都是 $k$ 位串。记 $w=|x\cap z|$。无论交不交，
$$
x\oplus j=b\oplus z\quad\Longleftrightarrow\quad x\oplus b=j\oplus z.
$$
第一种切法按公共值 $t=x\oplus j=b\oplus z$ 分项，附符号 $(-1)^{t\cdot z}$；第二种按公共值 $u=x\oplus b=j\oplus z$ 分项，附符号 $(-1)^{j\cdot z}$。这里点积在指数里只看奇偶。两符号的比是 $(-1)^w$，故相加天然**消掉全部奇数重叠**。每种符号只需该项一侧的变量和已经枚举的标签。

把输入分成两个不相交的直积：
- $|x|\le k/2$，$z$ 任意；
- $|x|>k/2$，$|z|\le k/2$。

剩下的两边都重，必然相交，直接给零。两个直积内都有 $w\le\lfloor k/2\rfloor$。只需在两种切法里共同乘
$$
P(w)=\frac12\prod_{s=1}^{\lfloor k/4\rfloor}\left(1-\frac{w}{2s}\right).
$$
于是 $(1+(-1)^w)P(w)=[w=0]$。原本需要逐盘判断有无重叠，现在只要单独管正偶数。

令 $d=\lfloor k/4\rfloor$。用二项式基展开 $P(w)=\sum_{s=0}^d\lambda_s\binom{w}{s}$，且
$$
\binom{w}{s}=\sum_{|S|=s}[S\subseteq x][S\subseteq z].
$$
每项恰好能拆到任一切法的左右两侧。例如第一种的一项是
$$
\lambda_{|S|}\,[x\oplus j=t][S\subseteq x]\ \cdot\
[b\oplus z=t][S\subseteq z](-1)^{t\cdot z},
$$
再在 $x,z$ 两侧分别乘相应的重量条件。第二种换成 $x\oplus b=u$ 与 $j\oplus z=u$ 即可。两个区域、两种切法、每种 $2^k$ 个标签，得到开头的有限上界。二项和界由把各项乘 $p^s(1-p)^{k-s}$ 后求和不超过 1 得出，取 $p=1/4$。

**这条构造限定在特征零。** 不能把系数 $1/2$ 取模 2。这里用奇偶作为相消的符号，不是把整个计算丢到二元域。下界中却是给原整数表计价、对另一张整数表读奇偶，两边的操作不同。

## 3　计算证据和下一道门

`py -3.13 -I -B crossphase.py` 核对 80 次有理局部变换，对 $k=1,\dots,5$ 的全部 $16^k$ 个变换后输入逐项检查，另在 9 个较大尺寸上只检验一元多项式与二项式展开。128 盘的显式项数上限小于 $2^{231}$，旧单切法是 $2^{256}$，下界大于 $2^{162}$。没有实际展开天文数量的项。

下一步不应继续给 $P$ 机械加根。若两切法乘完全相同的只依赖 $w$ 的多项式，零点数已强迫次数至少 $\lfloor k/4\rfloor$。**先攻能否让权重依赖公共标签 $t,u$ 或分开使用两个低秩矩阵**，借此打破一元次数瓶颈。这个零点论证不排除更一般算法，也不是 $m_k$ 的下界。
