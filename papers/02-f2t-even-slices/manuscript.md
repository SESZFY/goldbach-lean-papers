---
bibliography: refs.bib
csl: nature.csl
---

%% 文档标题 F₂[X] 上偶数分支 Frobenius 分裂切片的指数型 Chowla 界：从多项式损失到纯指数衰减

%% 副标题 Exponential Chowla bounds on even-branch Frobenius-split slices over F₂[X]: turning polynomial loss into pure exponential decay

%% 作者 茂叠哈基醚$^{1}$\
$^{1}$四川大学化学学院，成都 610064，中国。通讯作者：3147159492@qq.com

%% 摘要标题 摘要

%% 摘要 Chowla 猜想断言 Liouville 函数沿任意固定平移的相关和是小量；在函数域上，同一问题可以写成多项式环 $\mathbb{F}_2[X]$ 上的表述，并用代数工具处理。本文给出这一图景中"偶数分支 Frobenius 分裂切片"上的一个定量结果，并在 Lean 4 与 Mathlib 中完成形式化。设 $s\ge1$、$h_0,\dots,h_{2s-1}$ 为两两不同的多项式、$\theta\in(1/2,1)$，令 $d=\lfloor\theta m\rfloor$，$\mathcal{F}_{m,d}$ 为族 $F_0^{2}+X F_1^{2}$（$F_0$ 首一 $m$ 次，$\deg F_1\le d$）。我们证明：存在常数 $C,c>0$，使所有 $m\ge2$ 满足 $\lvert\mathcal{F}_{m,d}\rvert^{-1}\lvert\sum_{f_0,f_1}\prod_{j<2s}\mu(F_0^{2}+XF_1^{2}+h_j^{2})\rvert\le C e^{-cm}$。证明分三步：用两个显式双射把系数向量求和改写为族上的求和（Frobenius 分裂唯一性给出 $\lvert\mathcal{F}_{m,d}\rvert=2^{m+d+1}$）；把条件式定义的 $\mu$ 与库中的 Liouville 函数对齐；把前件的多项式损失 $m^{C_s}2^{-\delta_\theta m}$ 压成纯指数 $K e^{-cm}$，其中 $c=\delta_\theta\ln2/2$、$N=\lceil C_s\rceil$、$K=N!/c^{N}$。指数率因此减半，代价是一次性常数 $K$；本文把这一取舍写清楚并给出数值（$s=3$、$\theta=2/3$ 时 $c=0.0578$、$K\approx2.2\times10^{6}$）。

%% 关键词 **关键词**：Chowla 猜想；Liouville 函数；函数域；Frobenius 分裂；指数节省；形式化数学；Lean 4

%% 摘要标题 Abstract

%% 摘要 Chowla's conjecture asserts that correlations of the Liouville function along any fixed shift vanish on average; over a function field the same question can be phrased in the polynomial ring $\mathbb{F}_2[X]$ and attacked with algebraic tools. We give a quantitative result on even-branch Frobenius-split slices in that picture and formalise it in Lean 4 with Mathlib. Let $s\ge1$, let $h_0,\dots,h_{2s-1}$ be pairwise distinct polynomials, let $\theta\in(1/2,1)$, put $d=\lfloor\theta m\rfloor$, and let $\mathcal{F}_{m,d}$ be the family $F_0^{2}+X F_1^{2}$ with $F_0$ monic of degree $m$ and $\deg F_1\le d$. We prove that constants $C,c>0$ exist with $\lvert\mathcal{F}_{m,d}\rvert^{-1}\lvert\sum_{f_0,f_1}\prod_{j<2s}\mu(F_0^{2}+XF_1^{2}+h_j^{2})\rvert\le C e^{-cm}$ for every $m\ge2$. The proof has three steps: two explicit bijections rewrite the coefficient-vector sum as a sum over the family (Frobenius splitting is unique, so $\lvert\mathcal{F}_{m,d}\rvert=2^{m+d+1}$); the conditionally defined $\mu$ is identified with the library Liouville function; and the polynomial loss $m^{C_s}2^{-\delta_\theta m}$ of the antecedent theorem is compressed into $K e^{-cm}$ with $c=\delta_\theta\ln2/2$, $N=\lceil C_s\rceil$ and $K=N!/c^{N}$. The exponential rate is therefore halved, at the price of a one-off constant $K$; we state that trade-off explicitly and evaluate it ($c=0.0578$, $K\approx2.2\times10^{6}$ at $s=3$, $\theta=2/3$).

%% 关键词 **Keywords**: Chowla conjecture; Liouville function; function fields; Frobenius splitting; exponential saving; formal mathematics; Lean 4

# 引言

Chowla 猜想断言，对任意固定平移 $h$，Liouville 函数的相关和 $\sum_{n\le X}\lambda(n)\lambda(n+h)$ 是 $o(X)$；推广到 $2s$ 个固定平移时，它要求相应的 $2s$ 重相关同样消失[@chowla1965]。这一猜想与 Sarnak 关于零熵系统的预言同源[@sarnak2010]，其对数平均形式已被证明[@tao2016; @taoTervainen2019]，而按自然密度平均的形式仍开放。经典解析数论处理这类问题时依赖圆法、大筛与乘性函数均值定理[@iwaniec2004; @montgomery2007; @tenenbaum2015]，工具重、常数隐。

函数域提供了另一条路。在 $\mathbb{F}_q[X]$ 里，Liouville 函数照搬整数情形的定义——平方自由时取不可约因子个数的奇偶，否则取零——而多项式环的代数结构（Frobenius、结式、部分分式）让许多相关和可以直接算[@rosen2002]。本项目的 $\mathbb{F}_2[t]$ 系列沿着这条路推进，本文处理其中一个切片。

具体对象如下。在特征 $2$ 的 $\mathbb{F}_2[X]$ 中，平方映射是 Frobenius，且 $F=A^{2}+X B^{2}$ 的分解唯一：偶次项系数决定 $A$，奇次项系数决定 $B$。于是每个 $F_0$ 首一、$m$ 次与每个 $\deg F_1\le d$ 给出族

$$\mathcal{F}_{m,d}=\{\,F_0^{2}+X\,F_1^{2}:\ F_0\in\mathcal{M}_m,\ \deg F_1\le d\,\},$$

其基数为 $2^{m+d+1}$。$\mathcal{F}_{m,d}$ 在 $\mathcal{M}_{2m}$ 中占的比例是 $2^{1-(m-d)}$，故当 $d=\lfloor\theta m\rfloor$ 且 $\theta<1$ 时它指数稀疏；"切片"指的就是这个由 $\theta$ 参数化的族。

为什么值得盯住这个族？因为在特征 $2$ 下 $(F_0+h)^{2}=F_0^{2}+h^{2}$，所以把 $h_j^{2}$ 加到 $F_0^{2}+XF_1^{2}$ 上，等于把偶坐标 $F_0$ 平移 $h_j$、奇坐标 $F_1$ 不动。换言之，$\mathcal{F}_{m,d}$ 上的 $2s$ 重 Chowla 相关，正是 Liouville 函数沿"偶坐标平移"的相关；族越稀疏，这个相关问题就越像一个受约束的动力系统问题。

本文的贡献是把这一相关的一个已知定量界整理成纯指数形式。前件结果（项目内 `Part23b2` 的定理 1.3(i)）给出的是

$$\Bigl|\sum_{F\in\mathcal{F}_{m,d}}\prod_{j<2s}\mu(F+h_j^{2})\Bigr|\ \le\ C_0\,m^{C_s}\,2^{-\delta_\theta m}\,\lvert\mathcal{F}_{m,d}\rvert,$$

即"多项式因子乘指数"。本文把它换成 $\lvert\mathcal{F}_{m,d}\rvert\cdot K e^{-cm}$：指数率从 $\delta_\theta\ln2$ 降到 $c=\delta_\theta\ln2/2$，代价是一次性常数 $K=N!/c^{N}$。对后续装配而言，纯指数更好用——只需引用一个率 $c$，不必再背多项式因子的次数。

三项工作分别是：其一，把系数向量上的二重求和与族上的求和严格对接（两个显式双射加 Frobenius 分裂唯一性）；其二，把条件式（ite）定义的 $\mu$ 与库中的 Liouville 函数对齐，使前件可以按库里的记号调用；其三，完成多项式因子到指数的吸收，并把常数算出来。全文在 Lean 4 与 Mathlib 中核验[@demoura2021; @mathlib2020]。

边界要说清楚：本文不证明 Chowla 猜想，也不证明 Goldbach 猜想。它把一个前件定理的误差项改写成更适合下游引用的形状，仅此而已；凡涉及解析估计的部分都在前件里，本文不重证。

# 结果

## 设定：$\mathbb{F}_2[X]$ 上的 Liouville 函数与 Frobenius 分裂族

记 $\mathbb{F}_2=\mathbb{Z}/2\mathbb{Z}$，$\mathbb{F}_2[X]$ 上的多项式一律首一化后再谈次数。对 $F\in\mathbb{F}_2[X]$，令 $\Omega(F)$ 为 $F$ 的不可约因子个数（计重数），并令 $\mu(F)=(-1)^{\Omega(F)}$ 当 $F$ 平方自由、$\mu(F)=0$ 当 $F$ 含平方因子。这正是整数 Liouville 函数的函数域版本：$\mu$ 完全乘性，$\mu(F)=0$ 当且仅当 $F$ 含平方因子。形式化里它写成 `if Squarefree F then (-1) ^ (normalizedFactors F).card else 0`。

记 $\mathcal{M}_m$ 为首一 $m$ 次多项式的集合，$D_d$ 为次数不超过 $d$ 的多项式的集合。定义 1 给出本文的主角。

**定义 1**（Frobenius 分裂族） 对整数 $m,d\ge0$，令

$$\mathcal{F}_{m,d}=\{\,F_0^{2}+X\,F_1^{2}:\ F_0\in\mathcal{M}_m,\ F_1\in D_d\,\}.$$

**命题 1**（分裂唯一与基数） 映射 $(F_0,F_1)\mapsto F_0^{2}+XF_1^{2}$ 是 $\mathcal{M}_m\times D_d$ 到 $\mathcal{F}_{m,d}$ 的双射；当 $d<m$ 时 $\lvert\mathcal{F}_{m,d}\rvert=2^{m+d+1}$。

**证明** 若 $A^{2}+XB^{2}=A'^{2}+XB'^{2}$，比较偶次项得 $A^{2}=A'^{2}$，即 $A=A'$（特征 $2$ 中平方映射是单射）；比较奇次项得 $XB^{2}=XB'^{2}$，即 $B=B'$。故表示唯一。基数由 $\lvert\mathcal{M}_m\rvert=2^{m}$、$\lvert D_d\rvert=2^{d+1}$ 相乘得到。

**注 1**（平移只动偶坐标） 在特征 $2$ 中 $(F_0+h)^{2}=F_0^{2}+h^{2}$，故

$$F_0^{2}+X F_1^{2}+h_j^{2}=(F_0+h_j)^{2}+X F_1^{2}.$$

也就是说，相关和里的平移 $h_j$ 只作用在 $\mathcal{F}_{m,d}$ 的偶坐标上。这正是把族写成 Frobenius 分裂形式的好处：平移变成了 $F_0$ 的平移，而 $F_1$ 是旁观者。

**定义 2**（切片与偶分支余类不变性） 给定 $\theta\in(0,1)$，称 $d=\lfloor\theta m\rfloor$ 为 $\theta$-切片。称子集 $A\subseteq\mathcal{F}_{m,d}$ 是偶分支余类不变的，若"$F_1$ 整除 $F_0-F_0'$"蕴含"$F\in A$ 与 $F'\in A$ 等价"，其中 $F$、$F'$ 分别由 $(F_0,F_1)$、$(F_0',F_1)$ 生成。全族 $\mathcal{F}_{m,d}$ 显然满足此性质。

## 主定理

**定理 1**（偶数分支切片的指数型 Chowla 界） 对任意整数 $s\ge1$、任意两两不同的多项式 $h_0,\dots,h_{2s-1}\in\mathbb{F}_2[X]$、任意 $\theta\in(1/2,1)$，存在常数 $C>0$ 与 $c>0$，使对每个 $m\ge2$，置 $d=\lfloor\theta m\rfloor$，都有

$$\begin{aligned}&\frac{1}{2^{m}\,2^{d+1}}\Bigl|\sum_{f_0\in\mathbb{F}_2^{m}}\ \sum_{f_1\in\mathbb{F}_2^{d+1}}\ \prod_{j<2s}\mu\bigl(M_m(f_0)^{2}+X\,D_d(f_1)^{2}+h_j^{2}\bigr)\Bigr|\\ &\qquad\le\ C\,e^{-cm},\end{aligned}$$ {#eq-main}

其中 $M_m(f_0)=X^{m}+\sum_{i<m}f_0(i)X^{i}$、$D_d(f_1)=\sum_{i\le d}f_1(i)X^{i}$，求和遍历所有系数向量。

定理 1 是形式化文件 `F2tPart23EvenSlicesExpDecay.lean` 中的声明 `Conjectures.Goldbach.F2tPart23EvenSlicesExpDecay` 的逐字翻译；把 $f_0$、$f_1$ 换成系数向量而非多项式，是为了让求和写成对 $\mathbb{F}_2^{m}\times\mathbb{F}_2^{d+1}$ 的显式枚举，便于机器处理。

**注 2**（归一化） 左端的除数 $2^{m}2^{d+1}$ 正是 $\lvert\mathcal{F}_{m,d}\rvert$，不是 $\lvert\mathcal{M}_{2m}\rvert=2^{2m}$。由于 $d<m$ 时 $\lvert\mathcal{F}_{m,d}\rvert\le2^{2m}$，按族自身归一化比对全空间归一化更强：它要求相关在稀疏子族内部就已经消失，而不是靠分母变大来稀释。

**注 3**（偶分支） 平移的个数是 $2s$，取偶数，且每个平移以平方 $h_j^{2}$ 的形式出现。这正是"偶数分支"的含义：相关在偶坐标上取值，前件的余类分解也正是按偶分支设计的。奇数分支不在本文范围内。

## 三条归约

定理 1 的证明由三段互不干扰的归约拼成。

**引理 1**（系数向量与族） 存在显式双射，把式（@eq-main）左端的二重求和改写为 $\sum_{F\in\mathcal{F}_{m,d}}$ 上的求和。

**证明** 取 $\varphi_m:\mathbb{F}_2^{m}\to\mathcal{M}_m$，$f\mapsto X^{m}+\sum_{i<m}f(i)X^{i}$；它在 $m$ 维系数空间与首一 $m$ 次多项式之间是双射（首项系数被钉为 $1$）。同样，$\psi_d:\mathbb{F}_2^{d+1}\to D_d$，$g\mapsto\sum_{i\le d}g(i)X^{i}$，是双射。两者复合再与命题 1 的表示唯一性相接，得到 $\mathbb{F}_2^{m}\times\mathbb{F}_2^{d+1}\simeq\mathcal{F}_{m,d}$，且该等价保持被求和项不变。形式化里这三个映射分别是 `monicEquivFunZ2`、`degLTEquivFunZ2` 与库中的 `fmdEquiv`。

**引理 2**（两种 $\mu$ 一致） 条件式定义的 $\mu$ 与库中的 `muZMod2` 作为整值函数相等。

**证明** 分两种情形。若 $F$ 平方自由，两式都等于 $(-1)^{\Omega(F)}$，其中 $\Omega(F)$ 由 `normalizedFactors` 的基数给出，两边取幂的指数一致。若 $F$ 不平方自由，两式都取 $0$。形式化里这是一次 `by_cases` 加两次改写（`mu_eq_pow_factors`、`mu_of_not_squarefree`）。

**引理 3**（多项式因子被指数吸收） 令

$$C_s=\max\bigl(2,\ \sqrt{6s}-1\bigr),\qquad \delta_\theta=\min\Bigl(\theta-\frac{1}{2},\ \frac{1-\theta}{2}\Bigr),$$ {#eq-exp}

并令 $N=\lceil C_s\rceil$、$c=\delta_\theta\ln2/2$、$K=N!/c^{N}$。则对每个 $m\ge1$，

$$m^{C_s}\,2^{-\delta_\theta m}\ \le\ K\,e^{-cm}.$$ {#eq-absorb}

**证明** 由 $m\ge1$ 与 $C_s\le N$ 得 $m^{C_s}\le m^{N}$。又

$$m^{N}=K\cdot\frac{(cm)^{N}}{N!}\le K\,e^{cm},$$

最后一步是阶乘-指数不等式 $(cm)^{N}/N!\le e^{cm}$（$c>0$）。另一方面，$\delta_\theta m\ln2=2cm$，故

$$2^{-\delta_\theta m}=e^{-cm}\cdot e^{-cm}.$$

两式相乘即得 $m^{C_s}2^{-\delta_\theta m}\le K e^{cm}\cdot e^{-cm}\cdot e^{-cm}=K e^{-cm}$。

**定理 1 的证明** 取 $\theta$-切片 $d=\lfloor\theta m\rfloor$ 与 $A=\mathcal{F}_{m,d}$（由定义 2，它满足偶分支余类不变性）。前件定理给出

$$\Bigl|\sum_{F\in\mathcal{F}_{m,d}}\prod_{j<2s}\mu(F+h_j^{2})\Bigr|\le C_0\,m^{C_s}\,2^{-\delta_\theta m}\,\lvert\mathcal{F}_{m,d}\rvert,$$

除以 $\lvert\mathcal{F}_{m,d}\rvert=2^{m+d+1}$ 并用引理 1 把左端改写为系数向量形式、用引理 2 把 $\mu$ 换成库中的记号，再用引理 3 吸收多项式因子，即得式（@eq-main），其中 $C=C_0K$、$c=\delta_\theta\ln2/2$。

## 常数与它们的量级

**命题 2**（常数的显式形式） 定理 1 中的常数可取 $C=C_0K$ 与 $c=\delta_\theta\ln2/2$，其中 $C_0$ 来自前件定理，$K=N!/c^{N}$、$N=\lceil C_s\rceil$。

这个 $K$ 是"把多项式因子一次性买断"的价格：它等于 $\sup_{m\ge1}m^{N}e^{-cm}$ 的显式上界，因而必须随 $N$ 增长而迅速变大。数值上（取 $\theta=2/3$，此时 $\delta_\theta=1/6$、$c=0.0578$）：$s=1$ 时 $N=2$、$K\approx6.0\times10^{2}$；$s=3$ 时 $N=4$、$K\approx2.2\times10^{6}$；$s=10$ 时 $N=7$、$K\approx2.3\times10^{12}$。$\theta$ 偏离 $2/3$ 会降低 $c$，使 $K$ 进一步增大（图 1）。

值得强调的是指数率的损失：前件的率是 $\delta_\theta\ln2$，本文的率是它的一半。这不是技术瑕疵，而是"用一个常数换掉一个多项式因子"的必然结果——$m^{N}$ 的增长必须由某个指数因子来覆盖，覆盖它的正是 $2^{-\delta_\theta m}$ 中拆出的一半。

![](fig/fig1.png){width=15.4cm}

%% 图片题注 **图 1** 指数率、吸收与常数的量级。**a**，节省率 $\delta_\theta=\min(\theta-1/2,(1-\theta)/2)$ 随切片参数 $\theta$ 的变化：它在 $\theta=2/3$ 处取峰值 $1/6$，向两端线性退化，说明切片既不能太靠近 $d=0$（纯平方族），也不能太靠近 $d=m$（几乎全空间）。**b**，多项式损失 $m^{C_s}2^{-\delta_\theta m}$（红）与纯指数 $Ke^{-cm}$（黑）在 $s=3$、$\theta=2/3$ 时的比较（双对数）：黑线恒在红线之上，且斜率约为红线的一半，这正是引理 3 所付的代价。**c**，显式常数 $K=N!/c^{N}$ 随 $N=\lceil C_s\rceil$ 的增长（双对数，三条曲线对应三个 $\theta$）；空心圆标出 $s=1,2,3,5,10$ 对应的 $N$。常数可计算，但随 $s$ 迅速变大。

# 讨论

三条归约的分工值得单独说一句。引理 1 是组合层的：它只用到"平方映射在特征 $2$ 中是单射"这一条，把系数向量与多项式族严格对应起来；形式化时它是两个 `Equiv` 的构造，左右逆各要一次 `funext` 与一次系数提取。引理 2 是定义层的：它保证前件定理里的 $\mu$ 与本文式（@eq-main）里的 $\mu$ 是同一个函数，否则两处"$\mu$"只是同名的两个东西，整个归约就断了。引理 3 是分析层的：它只有一个输入——阶乘-指数不等式，其余全是初等代数。三层各自独立，改动任何一层都不会牵动另外两层，这是把长证明拆开写的好处。

"纯指数"为什么值得追求，可以从下游的角度看。多项式因子 $m^{C_s}$ 是一族随 $s$ 变化的因子，任何引用它的后续步骤都必须同时记住次数 $C_s$ 与前件的适用条件；而 $Ke^{-cm}$ 只有一个率 $c$ 与一个常数 $K$，后续只要写"某项被 $e^{-cm}$ 控制"即可。代价是率减半与常数变大，但对"存在指数节省"这一级别的结论，两者都不影响。

常数的量级需要如实交代。$K=N!/c^{N}$ 随 $N$ 阶乘式增长，$\theta$ 偏离 $2/3$ 时 $c$ 变小、$K$ 更大；$s=10$ 时 $K$ 已到 $10^{12}$。这类常数在渐近命题里无害，但若要把定理用作显式估计，就必须重新算——例如把 $N=\lceil C_s\rceil$ 换成实数版 $C_s$ 并改用 Stirling 公式，或在吸收时保留 $e^{-\varepsilon m}$ 而让常数依赖 $\varepsilon$。本文没有做这层优化，因为它会把"一句话的常数"变成"一页纸的常数"。

$\theta$ 的两个端点也值得注意。$\theta\to1/2^{+}$ 时 $\delta_\theta\to0$，切片退化为 $d\approx m/2$，指数节省消失；$\theta\to1^{-}$ 时同样 $\delta_\theta\to0$，切片逼近全空间 $d=m-1$，此时族几乎是整个 $\mathcal{M}_{2m}$，前件的余类分解失去稀疏性带来的好处。峰值 $\theta=2/3$（$\delta_\theta=1/6$）是两端之间的最优折中，这也解释了为什么该参数在项目里被反复使用。

本文的局限有三条。第一，主定理依赖前件：$C_0$ 与率 $\delta_\theta\ln2$ 都来自 `Part23b2` 的定理 1.3(i)，本文不重证它。第二，只处理偶数分支与 $\mathbb{F}_2$；奇分支与一般 $q$ 需要另外的余类分解。第三，归一化按族自身，因此结论是"族内相关消失"，不能直接读成"全空间相关消失"。至于与 Goldbach 的关系：本项目的 $\mathbb{F}_2[t]$ 线把 Chowla 型输入用于后续的奇偶性与装配步骤，本文提供其中一块砖，本身不构成任何 Goldbach 型定理。

# 方法

## 形式化环境与文件结构

主文件是 `F2tPart23EvenSlicesExpDecay.lean`，命名空间 `Conjectures.Goldbach`，只导入一个前件模块 `Part23b2Theorem13EvenBranch`。工具链固定为 Lean `v4.36.0`，Mathlib 固定在提交 `fc4f59e` 上；文件不含 `sorry`，也不引入新公理。除主定理外，文件里还有三个私有构造（两个双射与一次 $\mu$ 对齐），它们都只为定理 1 服务。

代码块给出主定理在源码中的签名。原文的求和写在同一行，这里为适应版心做了折行并以省略号代表示和项（其内容即式 @eq-main）。

```lean
theorem Conjectures.Goldbach.F2tPart23EvenSlicesExpDecay :
    (∀ (s : ℕ), 1 ≤ s → ∀ (h : Fin (2 * s) → Polynomial (ZMod 2)),
      Function.Injective h → ∀ (θ : ℝ), 1 / 2 < θ → θ < 1 →
        ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ m : ℕ, 2 ≤ m → …) := by
```

## 双射与求和改写

第一个双射把 $\mathbb{F}_2^{n}$ 送到次数小于 $n$ 的多项式：$f\mapsto\sum_{j<n}f(j)X^{j}$。它的构造要点是"系数即坐标"——正向取系数展开，反向逐项取系数；左右逆各用一次 `Finset.sum_eq_single` 把求和塌缩到单项。第二个双射在其上加一项 $X^{n}$，得到首一 $n$ 次多项式；这里要用到 $X^{n}$ 的次数严格大于低次部分的次数，否则首项系数会被抵消。

求和改写是这两个双射与前件的 `fmdEquiv` 的复合。由于 `fmdEquiv` 的逆由选择公理给出，源码先用 `Frobenius` 分裂唯一性证明表示唯一，再把"对 $(f_0,f_1)$ 求和"逐项搬到"对族元素求和"；搬运用 `Fintype.sum_equiv`，逐项相等则用引理 2。这一步的形式化难点不在数学，而在让 Lean 接受"两个求和指标的替换不改变被求和项"。

## 基数与指数核算

基数 $2^{m+d+1}$ 来自 $\lvert\mathcal{M}_m\rvert=2^{m}$（首项系数固定，其余 $m$ 位自由）与 $\lvert D_d\rvert=2^{d+1}$，源码里写作 `family_Fmd_card_exact` 的一次改写。指数核算则是三段不等式的串联：$m^{C_s}\le m^{N}$（单调性）、$m^{N}\le Ke^{cm}$（阶乘-指数不等式）、$2^{-\delta_\theta m}=e^{-cm}e^{-cm}$（对数换底），最后用一次 `calc` 把三段接起来。整段证明里唯一的分析输入是 `Real.pow_div_factorial_le_exp`，即 $(cm)^{N}/N!\le e^{cm}$。

## 数值复核与作图

图 1 由 Python 脚本生成，脚本只读入闭式常量（$\delta_\theta$、$C_s$、$N$、$K$ 的定义），不含拟合参数。图中三个面板的数值都可以手算复核：$\delta_{2/3}=1/6$；$s=3$ 时 $C_s=\sqrt{18}-1=3.243$、$N=4$、$c=0.0578$（即 $\delta_\theta\ln2/2$）、$K=24/c^{4}=2.16\times10^{6}$；$s=10$ 时 $C_s=\sqrt{60}-1=6.746$、$N=7$、$K\approx2.3\times10^{12}$。

%% 表题 **表 1** 形式化声明与数学命题的对应

| Lean 声明 | 数学命题与作用 |
|:-------------------------------------|:---------------------------------------------|
| `degLTEquivFunZ2` | $\mathbb{F}_2^{n}$ 与次数 $<n$ 的多项式集双射：系数即坐标（引理 1） |
| `monicEquivFunZ2` | $\mathbb{F}_2^{n}\simeq\mathcal{M}_n$：加首项 $X^{n}$（引理 1） |
| `frobenius_split_unique` | $A^{2}+XB^{2}=A'^{2}+XB'^{2}\Rightarrow A=A',B=B'$（命题 1） |
| `family_Fmd_card_exact` | $\lvert\mathcal{F}_{m,d}\rvert=2^{m+d+1}$（$d<m$） |
| `muZ2_eq_part7` | 条件式 $\mu$ 与库中 `muZMod2` 相等（引理 2） |
| `isEvenCosetInvariant_univ` | 全族满足偶分支余类不变性 |
| `theorem_1_3_i_exponential_saving` | 前件：$C_0m^{C_s}2^{-\delta_\theta m}$ 界 |
| `F2tPart23EvenSlicesExpDecay` | 主定理：$C_0Ke^{-cm}$（式 @eq-main） |

%% 表注 注：左列为 Lean 4 与 Mathlib 中的声明名（主定理在 `Conjectures.Goldbach`，其余在前件命名空间），右列为对应的数学命题与作用。全部声明不含 `sorry`，不引入新公理。

# 数据与代码可用性

本文不含实测数据。形式化源码为 `F2tPart23EvenSlicesExpDecay.lean`（前件 `Part23b2Theorem13EvenBranch.lean` 随项目提供），与图 1 的绘图脚本、参考文献库一并随稿件提供；脚本只读入闭式常量，重跑即可复现图 1 的全部曲线。

# 作者贡献

茂叠哈基醚：提出研究问题，完成形式化证明与数值复核，撰写全文。

# 利益冲突声明

作者声明无利益冲突。

# 致谢

感谢 Lean 与 Mathlib 社区维护的形式化数学基础设施。

%% 参考文献标题 参考文献