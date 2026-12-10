---
bibliography: refs.bib
csl: nature.csl
---

%% 文档标题 近平衡角窗下的半素数分解：角窗等价、丢弃集可忽略性与零价格

%% 副标题 Semiprime decompositions in a near-balanced angular window: window equivalence, negligibility of the discarded set, and a vanishing price

%% 作者 茂叠哈基醚$^{1}$\
$^{1}$四川大学化学学院，成都 610064，中国。通讯作者：3147159492@qq.com

%% 摘要标题 摘要

%% 摘要 强 Goldbach 问题要求把偶数写成两个素数之和；把其中一个加数松弛为半素数，就得到筛法文献中的 $P_{2}$ 型问题。本文研究这一松弛的受限版本：要求半素数的两个素因子 $r\le q$ 落在角窗 $q^{47}\le r^{53}$ 内，即二者在对数尺度上近平衡。我们在 Lean 4 与 Mathlib 中完整形式化了三项结果。其一，窗的乘积侧形式 $(rq)^{47}\le r^{100}$ 与比值侧形式 $q^{47}\le r^{53}$ 严格等价，该等价把窗识别为双曲分割 $rq=N$ 的临界线 $q=N^{53/100}$。其二，以 $m=N-p$ 作变量替换，平衡计数与主体计数之差被四条通道完整覆盖，得 $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+\lfloor\sqrt{N}\rfloor+\omega(N)$，进而 $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert+2\sqrt{N}+\log_{2}N$。其三，在 Hardy--Littlewood 尺度 $\mathfrak{s}(N)$ 下，对任意 $\delta>0$ 及充分大的 $N$ 有 $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert+\delta\,\mathfrak{s}(N)$；由于主体是平衡集的子集，归一化价格 $\mathfrak{p}(N)$ 满足 $0\le\mathfrak{p}(N)\to0$。角窗在主项尺度上不收费。文末给出算术一致性证书 $5.8\ln(53/47)<0.697<5.802\ln(53/47)$，其中 $53/47=(1+3/50)/(1-3/50)$ 使三级数截断的误差约为 $10^{-9}$，比证书区间宽度 $2.4\times10^{-4}$ 小五个数量级。全文不假设任何筛法上界，也不对主体的渐近性作断言。

%% 关键词 **关键词**：Goldbach 问题；半素数；角窗；双曲方法；形式化数学；Lean 4；Hardy--Littlewood 奇异级数

%% 摘要标题 Abstract

%% 摘要 The strong Goldbach problem asks for a representation of an even integer as a sum of two primes; relaxing one summand to a semiprime gives the $P_{2}$ problem of sieve theory. We study a restricted version in which the two prime factors $r\le q$ of the semiprime satisfy the angular window $q^{47}\le r^{53}$, i.e. they are near-balanced on a logarithmic scale. Three results are formalised in Lean 4 with Mathlib. First, the product-side form $(rq)^{47}\le r^{100}$ of the window is strictly equivalent to the ratio-side form $q^{47}\le r^{53}$, and this equivalence identifies the window with the critical line $q=N^{53/100}$ of the hyperbola method. Second, substituting $m=N-p$ covers the difference between the balanced count and the bulk count by four explicit channels, giving $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+\lfloor\sqrt{N}\rfloor+\omega(N)$ and hence $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert+2\sqrt{N}+\log_{2}N$. Third, against the Hardy--Littlewood scale $\mathfrak{s}(N)$ the discarded mass stays below $\delta\,\mathfrak{s}(N)$ for every $\delta>0$ and all large $N$, so the normalised price $\mathfrak{p}(N)$ tends to $0$: the window is free at main-term order. We also certify $5.8\ln(53/47)<0.697<5.802\ln(53/47)$. No sieve upper bound is assumed and no asymptotics for the bulk is asserted.

%% 关键词 **Keywords**: Goldbach problem; semiprimes; angular window; hyperbola method; formal mathematics; Lean 4; Hardy--Littlewood singular series

# 引言

强 Goldbach 猜想断言每个不小于 4 的偶数都是两个素数之和。它的经验验证[@oliveira2014]已推进到 $4\times10^{18}$，奇数情形的三素数定理已被证明[@helfgott2013]；而在解析一侧，经典路线是 Hardy--Littlewood 圆法与奇异级数渐近[@hardy1923; @vaughan1997; @montgomery2007; @iwaniec2004]，以及 Brun 筛与 Chen 定理给出的 $P_{2}$ 型结论——每个充分大的偶数可写成一个素数加上一个至多两个素因子的整数[@brun1920; @chen1973; @halberstam1974]。这条线索上的每一步都要与"因子被筛掉多少"打交道，而筛法对因子大小几乎没有分辨力：它只数剩余，不问形状。

本文关心一个形状问题。把偶数 $N$ 拆成 $N=p+rq$，其中 $p$、$r$、$q$ 都是素数。若对 $r$ 与 $q$ 不作任何约束，计数对象就是全部"素数加半素数"的分解；若要求 $r$ 与 $q$ 不悬殊，例如 $q^{47}\le r^{53}$，就得到一个楔形约束。这个指数对不是随手挑的：$47+53=100$，于是 $q^{47}\le r^{53}$ 与 $(rq)^{47}\le r^{100}$ 是同一个条件，而后者正是把双曲线 $rq=N$ 按指数 $(47,100)$ 分割时出现的形式。等价地，窗的边界 $r=q^{47/53}$ 与 $rq=N$ 的交点恰好是 $q=N^{53/100}$。换句话说，"近平衡"并非人为收紧，而是双曲方法的自然分界：窗内就是双曲分割能留住的那一半质量（图 1a）。

由此得到本文要回答的定量问题：加上近平衡约束，计数要付多少代价？答案是零——至少在主项尺度上是零。代价只出现在 $T+\lfloor\sqrt{N}\rfloor+\omega(N)$ 这样的初等余项里，而它在 $N/(\ln N)^{2}$ 面前可忽略。本文把这个结构写成一条可机械核验的归约链，并在 Lean 4 与 Mathlib 中逐条形式化[@demoura2021; @mathlib2020]。

三项结果分别是。一是窗的齐次等价：乘积侧指数与比值侧指数互相翻译，且边界 $q^{47}=r^{53}$ 不可能被一对素数取到，因此窗也可以用严格不等式书写（定理 1）。二是四通道结构分解：以 $m=N-p$ 作变量替换，凡不属于主体的平衡素数必落入"乘积很小""两因子相等""$p$ 整除 $N$"三条退化通道之一，于是平衡计数与主体计数之差被完整覆盖，余项就是 $T$、$\lfloor\sqrt{N}\rfloor$ 与 $\omega(N)$（定理 4 至定理 6）。三是零价格：以 Hardy--Littlewood 奇异级数定义的尺度 $\mathfrak{s}(N)$ 为标尺，丢弃集的质量对任意 $\delta>0$ 最终小于 $\delta\,\mathfrak{s}(N)$，于是归一化价格趋于零（定理 7 至定理 9、推论 1）。文末的常数证书（定理 9）是一条独立的算术一致性检查：它把窗的对数宽度 $\ln(53/47)$ 与十进制常数 $0.697$ 以三位有效数字钉在一起，供后续把窗宽写成实数参数时引用。

需要强调边界：本文不证明 Goldbach 猜想，也不给出主体的下界估计。它是一个归约——任何针对平衡计数的渐近估计，都可以等价地只针对主体做，从而免去近平衡约束与三类退化情形。

# 结果

## 计数对象、主体与角窗

全文固定整数 $N\ge2$，记 $\mathbb{P}$ 为素数全体，$\omega(N)$ 为 $N$ 的不同素因子个数。

**定义 1**（平衡计数） 令

$$\mathfrak{B}(N)=\{\,p<N:\ p\in\mathbb{P},\ \exists\,r,q\in\mathbb{P},\ r\le q,\ N=p+rq,\ q^{47}\le r^{53}\,\}.$$ {#eq-bal}

即 $\mathfrak{B}(N)$ 收集那些使 $N-p$ 分解为一个近平衡半素数的素数 $p$。由于 $p\mapsto N-p$ 是单射，$\lvert\mathfrak{B}(N)\rvert$ 同时也是"$N$ 的可行近平衡半素数分解"的个数。

**定义 2**（主体） 对阈值 $T\ge0$，令

$$\begin{aligned}\mathfrak{U}(N,T)=\{\,p<N:\ &p\in\mathbb{P},\ \exists\,r,q\in\mathbb{P},\ r<q,\ N=p+rq,\\ &T<rq,\ \gcd(rq,N)=1,\ (rq)^{47}\le r^{100}\,\}.\end{aligned}$$ {#eq-bulk}

与定义 1 相比，定义 2 收紧了两处并新增两条：两因子严格不等（$r<q$）、乘积超过阈值（$rq>T$）、乘积与 $N$ 互素，以及把窗改写成乘积侧指数形式（定理 1 表明它与定义 1 的写法等价）。前三条正是后面四条通道要补回来的缺口。

**注 1** 主体为什么要写成乘积侧指数。条件 $(rq)^{47}\le r^{100}$ 看起来比 $q^{47}\le r^{53}$ 更"大"，实际是同一窗（定理 1）。保留乘积侧写法有两个好处：它与双曲分割 $rq\le N$ 处在同一套指数里，因此可以直接比较，不必先取对数；它在形式化时只用到 $r>0$ 与 $100=47+53$ 两个事实，证明长度只有一行。

## 角窗的齐次等价

**定理 1**（齐次等价） 设整数 $r>0$，则

$$(rq)^{47}\le r^{100}\iff q^{47}\le r^{53}.$$ {#eq-window}

**证明** 由 $100=47+53$ 得 $r^{100}=r^{47}\cdot r^{53}$，又 $(rq)^{47}=r^{47}\cdot q^{47}$。两边同除以正数 $r^{47}$ 即得。

**注 2** 定理 1 说明窗只依赖比值。把 $q^{47}\le r^{53}$ 写成 $r\ge q^{47/53}$，再除以 $q$，得

$$q^{-6/53}\le\frac{r}{q}\le1 .$$

窗口在对数尺度上的宽度是 $\frac{6}{53}\ln q$，斜率 $-6/53\approx-0.1132$；当 $q$ 很大时下界趋于 $1$，因此"近平衡"随 $q$ 增长而越来越严（图 1a）。另一方面，把 $r=q^{47/53}$ 代入 $rq=N$ 得 $q^{100/53}=N$，即 $q=N^{53/100}$：窗的边界与双曲线恰在指数 $53/100$ 处相交。这正是双曲方法把 $rq\le N$ 拆成两半时使用的临界指数，于是定义 1 与定义 2 的窗不是外加的几何条件，而是双曲分割自身的分界线。

**定理 2**（边界不可达） 若 $r,q$ 均为素数，则 $q^{47}\neq r^{53}$。

**证明** 设 $q^{47}=r^{53}$。由 $q\mid r^{53}$ 与 $q$、$r$ 素得 $q=r$，代回得 $r^{47}=r^{53}$，与 $r>1$ 矛盾。

定理 2 的实际用途是把窗写成闭不等式而不损失任何素数对：边界上没有任何点，所以 $q^{47}\le r^{53}$ 与 $q^{47}<r^{53}$ 在素数对上给出同一个集合。形式化中保留非严格形式，因为它使四条通道的补集判定更直接。

**定理 3**（包含关系） 对任意 $N$、$T$ 有 $\mathfrak{U}(N,T)\subseteq\mathfrak{B}(N)$。

**证明** 设 $p\in\mathfrak{U}(N,T)$，取定义 2 中的 $r<q$。则 $r\le q$ 成立；由定理 1，$(rq)^{47}\le r^{100}$ 给出 $q^{47}\le r^{53}$。其余条件与定义 1 相同，故 $p\in\mathfrak{B}(N)$。

## 四通道结构分解

**定理 4**（四通道分解） 对任意 $N$、$T$，

$$\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+\lfloor\sqrt{N}\rfloor+\omega(N).$$ {#eq-four}

**证明** 只需证明覆盖

$$\mathfrak{B}(N)\subseteq\bigl(\mathfrak{U}(N,T)\cup\{N-m:\ 1\le m\le T\}\bigr)\cup\{N-r^{2}:\ 1\le r\le\lfloor\sqrt{N}\rfloor\}\cup\{\,p:\ p\mid N\,\}.$$

设 $p\in\mathfrak{B}(N)$，并取定分解 $N=p+rq$。若 $rq\le T$，则 $p=N-rq$ 落在第二个集合里，该集合是区间 $[1,T]$ 在映射 $m\mapsto N-m$ 下的像，元素不超过 $T$。若 $r=q$，则 $p=N-r^{2}$，由 $r^{2}<N$（因 $p\ge2$）得 $r\le\lfloor\sqrt{N}\rfloor$，落在第三个集合里，元素不超过 $\lfloor\sqrt{N}\rfloor$。若 $p\mid N$，则 $p$ 落在第四个集合里，元素个数为 $\omega(N)$。余下的情形同时满足 $rq>T$、$r\neq q$ 与 $p\nmid N$：由 $r\le q$ 与 $r\neq q$ 得 $r<q$；由 $N=p+rq$ 得 $\gcd(rq,N)=\gcd(rq,p)$，而 $p$ 素且 $p\nmid N$，故 $\gcd(rq,p)=1$——若不然，$p\mid rq$ 迫使 $p$ 等于 $r$ 或 $q$，从而 $p\mid N$，与 $p\nmid N$ 矛盾。再结合定理 1，得 $p\in\mathfrak{U}(N,T)$。四个集合的基数之和给出右端，证毕。

**注 3** 三条退化通道各有算术含义。$rq\le T$ 是"乘积很小"：这些 $p$ 集中在 $N$ 的尾端，个数由阈值直接控制，与素性无关。$r=q$ 是"平方退化"：$N-p$ 为素数平方，$p$ 只能取 $N-r^{2}$，个数受 $\sqrt{N}$ 控制——这也是窗在 $r=q$ 处退化成一个点的几何后果。$p\mid N$ 是"整除钉住"：$p$ 是 $N$ 的素因子，个数就是 $\omega(N)$。三条通道都不需要任何分布假设，这是覆盖论证最重要的优点。

**定理 5**（$\omega$ 的对数界） 对 $N\ge1$，

$$\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+\lfloor\sqrt{N}\rfloor+\log_{2}N.$$

**证明** 每个素因子不小于 $2$，故 $2^{\omega(N)}\le\prod_{p\mid N}p\le N$，即 $\omega(N)\le\log_{2}N$；代入定理 4 即得。

**定理 6**（对数被平方根吸收） 对 $N\ge16$，

$$\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+2\sqrt{N}.$$

**证明** 先证 $k\ge4$ 时 $k^{2}\le2^{k}$：$k=4$ 时 $16=2^{4}$ 取等，归纳步用 $(k+1)^{2}\le2k^{2}$（$k\ge3$ 成立）。于是 $\log_{2}N\le\sqrt{N}$：若 $\log_{2}N\ge4$ 用它自己的平方估计，否则 $\log_{2}N\le4$ 而 $16\le N$。代入定理 5。

**注 4** 定理 6 说明阈值 $T$ 可以任意选。只要 $T=T(N)$ 满足 $T+2\sqrt{N}=o\bigl(N/(\ln N)^{2}\bigr)$，本文的零价格结论就成立；$T=N^{\alpha}$（$0<\alpha<1$）都可以。图 1b 画出了 $T=\sqrt{N}$ 与 $T=N^{1/4}$ 两条丢弃上界，它们与主尺度之间相差十余个数量级并持续拉开。

## 丢弃集在主项尺度下可忽略

**定理 7**（绝对可忽略） 对任意 $\delta>0$，当 $N\to\infty$ 时最终有

$$\lvert\mathfrak{B}(N)\rvert\le\bigl|\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\bigr|+\delta\,\frac{N}{(\ln N)^{2}} .$$ {#eq-neg}

**证明** 由定理 6 只需证 $3\sqrt{N}\le\delta N/(\ln N)^{2}$ 最终成立，等价于 $3(\ln N)^{2}\le\delta\sqrt{N}$。这正是不等式 $(\ln x)^{2}=o(x^{1/2})$ 的内容：把 $\varepsilon=\delta/3$ 代入该渐近关系，即得最终 $(\ln N)^{2}\le(\delta/3)\sqrt{N}$。

定理 7 的证明只用到一个解析输入——对数幂被任意正幂次吸收。这一点值得强调：整个归约不涉及圆法、大筛或任何特征和估计，输入越少，形式化的可信面就越窄。

## Hardy--Littlewood 尺度与零价格

定理 7 的余项是相对 $N/(\ln N)^{2}$ 说的。为了把"价格"写成无量纲量，需要一个与 Goldbach 型计数同阶的标尺。

**定义 3**（价格尺度） 令

$$\begin{aligned}\mathfrak{s}(N)&=\Bigl(\prod_{l>2}\bigl(1-(l-1)^{-2}\bigr)\Bigr)\\ &\qquad\cdot\Bigl(\prod_{3\le l\le N,\ l\mid N}\frac{l-1}{l-2}\Bigr)\cdot\frac{N}{(\ln N)^{2}}.\end{aligned}$$ {#eq-scale}

第一个因子是孪生素数常数 $2C_{2}=1.3203\cdots$，即 $\prod_{l>2}(1-(l-1)^{-2})$；第二个因子是 Goldbach 奇异级数中属于 $N$ 的局部修正；第三个因子是尺度本身。定义 3 的形状直接取自 Hardy--Littlewood 对偶数 $N$ 的猜想主项[@hardy1923; @vaughan1997]，本文只把它当标尺：不主张 $\lvert\mathfrak{B}(N)\rvert\sim\mathfrak{s}(N)$，也不主张任何方向。

**定理 8**（尺度下界） 对每个 $N$ 有 $\mathfrak{s}(N)\ge\frac{1}{2}N/(\ln N)^{2}$。

**证明** 局部修正因子每一项 $(l-1)/(l-2)\ge1$（$l\ge3$），故第二个因子不小于 $1$。第一个因子不小于 $1/2$：对 $k\ge0$，部分积满足

$$\prod_{l\le k+2}\Bigl(1-\frac{1}{(l-1)^{2}}\Bigr)\ge\frac{k+2}{2(k+1)} ,$$

对 $k$ 归纳即可（$k=0$ 时两端为 $1$；归纳步把新因子 $1-(k+2)^{-2}$ 乘进去并整理）。右端趋于 $1/2$，故无穷乘积不小于 $1/2$；若该乘性族不可乘，按约定无穷乘积取 $1$，结论更强。

**定理 9**（零价格） 对任意 $\delta>0$，当 $N\to\infty$ 时最终有

$$\lvert\mathfrak{B}(N)\rvert\le\bigl|\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\bigr|+\delta\,\mathfrak{s}(N).$$ {#eq-price}

**证明** 由定理 7 与定理 8，$\delta N/(2(\ln N)^{2})\le\delta\,\mathfrak{s}(N)$，代入即得。

**推论 1**（价格趋于零） 定义归一化价格

$$\mathfrak{p}(N)=\frac{\lvert\mathfrak{B}(N)\rvert-\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert}{\mathfrak{s}(N)} .$$

则 $\mathfrak{p}(N)\ge0$，且 $\mathfrak{p}(N)\to0$。

**证明** 非负性由定理 3（主体含于平衡集）。对任意 $\delta>0$，定理 9 给出最终 $\mathfrak{p}(N)\le\delta$，故极限为 $0$。

推论 1 是本文的主结论。它把"近平衡要付多少代价"变成一个极限：价格非负、趋于零，而且这个结论对阈值 $\lfloor\sqrt{N}\rfloor$ 之外的任何 $T=o(N/(\ln N)^{2})$ 同样成立。用一句更直白的话说：把半素数限制在角窗内，在主项尺度上看不出损失；损失全部藏在三条可以逐条数清的退化通道里。

## 常数证书

**定理 10**（常数证书）

$$5.8\ln\frac{53}{47}<\frac{697}{1000}<5.802\ln\frac{53}{47}.$$ {#eq-cert}

**证明要点** 取 $x=3/50$，则 $(1+x)/(1-x)=53/47$。对数级数

$$\ln\frac{1+x}{1-x}=2\sum_{k\ge0}\frac{x^{2k+1}}{2k+1}$$

在 $\lvert x\rvert<1$ 时收敛；截断到 $k\le2$ 后，Mathlib 的奇次幂级数余项引理给出显式误差界。把 $x=3/50$ 代入并对有理数做精确运算，得 $\ln(53/47)\in(0.1201443,0.1201444)$，两端分别乘以 $5.8$ 与 $5.802$ 后与 $0.697$ 比较即可。

数值上 $5.8\ln(53/47)=0.696837$，$5.802\ln(53/47)=0.697077$，区间宽度 $2.4\times10^{-4}$；而三级截断的余项约为 $2x^{7}/7\approx8\times10^{-10}$，比区间宽度小五个数量级（图 1c）。因此这条证书不是"紧到危险"的数值断言，它的证明余量充足，机器核验也只是把有理数比较逐项做完。取 $x=3/50$ 而非 $x=6/47$ 的原因正在于此：后者使 $(1+x)/(1-x)$ 不等于 $53/47$，而前者是精确的。

![](fig/fig1.png){width=15.4cm}

%% 图片题注 **图 1** 角窗的几何、丢弃质量与常数证书。**a**，窗在对数坐标中的形状：横轴为 $\log_{10}q$，纵轴为 $\log_{10}(r/q)$，着色区为 $q^{47}\le r^{53}$（即 $r/q\ge q^{-6/53}$），上边界 $r=q$ 是完全平衡，下边界斜率为 $-6/53$。蓝色曲线为双曲线 $rq=N$（$N=10^{6}$ 与 $N=10^{12}$），它与窗边界的交点恰在 $q=N^{0.53}=N^{53/100}$（空心圆），说明窗就是双曲分割的临界线。**b**，三条丢弃通道与主尺度随 $N$ 的比较（双对数）：主尺度下界 $N/(2\ln^{2}N)$、丢弃上界 $T+2\sqrt{N}$（$T=\sqrt{N}$ 与 $T=N^{1/4}$）以及 $\omega(N)\le\log_{2}N$；丢弃项比主尺度小十余个数量级且持续拉开。**c**，常数证书：区间 $[0.696837,0.697077]$（左端为 $5.8\ln(53/47)$，右端为 $5.802\ln(53/47)$，宽度 $2.4\times10^{-4}$）覆盖 $0.697$。

# 讨论

三条通道的算术含义值得单独说一句。$rq\le T$ 与 $r=q$ 都是"几何退化"：前者把 $p$ 推到 $N$ 的尾端，后者把窗收缩到对角线上一点。$p\mid N$ 则是"算术钉住"：$N$ 的素因子个数平均只有 $\ln\ln N$[@tenenbaum2015]，所以这条通道几乎不贡献。三者相加给出 $T+\lfloor\sqrt{N}\rfloor+\omega(N)$，这正是定理 4 的右端。换言之，近平衡约束之所以"免费"，不是因为素数分布太平滑，而是因为违反约束的方式太少——只有三种，且三种都能直接数清。

与筛法的关系需要分清。筛法给出的是"剩余多少"，本文给出的是"形状不合适的能有多少"；两者方向不同，可以叠加使用。本文的归约不含任何筛法上界，因此它既能与 Brun--Chen 型下界拼接，也不会因为筛法参数的选取而失效。这也是我们选择覆盖论证而非圆法的主要原因：覆盖论证的每一步都是集合运算，形式化代价极低，而可信度最高。

形式化的收益主要体现在两处容易出错的地方。第一处是互素性：从 $N=p+rq$ 与 $p\nmid N$ 推出 $\gcd(rq,N)=1$，人手推时容易漏掉中间那一步——因为 $p$ 是素数，$p\mid rq$ 只能给出 $p=r$ 或 $p=q$，两种情况都与 $p\nmid N$ 冲突；漏掉它，整个主体判定就断了。第二处是四条通道的互斥与穷尽：写文章时常把 $r=q$ 与 $rq\le T$ 这两个条件的先后弄反，导致某个 $p$ 既不进主体也不进任何退化集，覆盖出现缝隙。机器核验把这两处都压实了：覆盖关系是一个 $\subseteq$ 命题，四条通道的构造是显式的有限集，任何缝隙都会让证明无法通过。

本文的局限同样明确。第一，不给主体的下界：$\lvert\mathfrak{U}(N,T)\rvert$ 可以为零，此时定理 9 退化为"平衡计数很小"，这不是 Goldbach 型结论。第二，尺度只是标尺：定理 8 只用到乘积的一个下界，没有使用奇异级数的解析性质；若要把它变成渐近，需要圆法与现代筛法的完整机器，远超本文范围。第三，常数证书的作用边界：定理 10 只保证 $0.697$ 落在以 $\ln(53/47)$ 为单位的窄区间内，它不声称 $0.697$ 是某个渐近展开的系数。

一个自然的后续是把阈值选到最优。定理 6 允许任意 $T=o(N/(\ln N)^{2})$，因此余项的"真实形状"取决于主体的定义能否承受更大的 $T$；若把主体中的互素条件换成对 $N$ 的局部修正，余项还有进一步压缩的空间。另一条后续是把窗指数一般化：对任意互素指数对 $(a,b)$，条件 $q^{a}\le r^{b}$ 与 $(rq)^{a}\le r^{a+b}$ 的等价性（定理 1）逐字成立，临界指数变为 $b/(a+b)$；本文的 $(47,53)$ 只是其中一例，选择它是因为 $47$、$53$ 都是素数且 $53/47$ 的对数足够小，使定理 10 的区间能落在四位小数内。

# 方法

## 形式化环境与文件结构

全部声明位于 Lean 4 项目 `Conjectures` 的命名空间 `NearBalancedAngular` 中，集中在单一文件 `NearBalancedAngularSemiprimePrice.lean`。首七行的导入只有 Mathlib：五个内容模块（对数级数与幂函数渐近、自然数因子分解、自然数对数、区间有限集）与两个策略模块（`Linarith`、`NormNum`）。工具链固定为 Lean `v4.36.0`，Mathlib 固定在一个提交上，因此任何一次重跑都面对同一套定义与引理名。文件不含 `sorry`，也不引入新公理；表 1 列出全部主要声明与数学命题的对应。

%% 表题 **表 1** 形式化声明与数学命题的对应

| Lean 声明 | 数学命题与作用 |
|:-------------------------------------|:---------------------------------------------|
| `angular_window` | $(rq)^{47}\le r^{100}\iff q^{47}\le r^{53}$（$r>0$）：窗的齐次等价 |
| `angular_boundary_ne` | $q^{47}\neq r^{53}$（$r,q$ 素）：边界不可达 |
| `bulk_subset` | $\mathfrak{U}(N,T)\subseteq\mathfrak{B}(N)$：主体含于平衡集 |
| `balanced_card_le` | $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,T)\rvert+T+\lfloor\sqrt{N}\rfloor+\omega(N)$：四通道覆盖 |
| `balanced_card_le_log` | 上式把 $\omega(N)$ 换成 $\log_{2}N$ |
| `balanced_card_le_sqrt` | $N\ge16$ 时把对数换成 $2\sqrt{N}$ |
| `discarded_negligible` | 最终 $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert+\delta N/(\ln N)^{2}$：绝对可忽略 |
| `twinFactor`、`twin_product_lower` | $\frac{1}{2}\le\prod_{l>2}\bigl(1-(l-1)^{-2}\bigr)$：孪生素数常数下界 |
| `scale`、`scale_lower` | $\frac{1}{2}N/(\ln N)^{2}\le\mathfrak{s}(N)$：尺度下界 |
| `discarded_relative` | 最终 $\lvert\mathfrak{B}(N)\rvert\le\lvert\mathfrak{U}(N,\lfloor\sqrt{N}\rfloor)\rvert+\delta\,\mathfrak{s}(N)$：零价格 |
| `angular_coefficient_comparison` | $5.8\ln(53/47)<0.697<5.802\ln(53/47)$：常数证书 |

%% 表注 注：左列为 Lean 4 与 Mathlib 中的声明名（命名空间 `NearBalancedAngular`），右列为对应的数学命题与作用；各行自上而下依次对应定理 1 至定理 7、尺度常数下界、定理 8 至定理 10。全部声明不含 `sorry`，不引入新公理。


代码块给出主定理在源码中的签名（为适应版心，长行做折行，断行处不影响 Lean 语法），可与定理 9 逐字对照。

```lean
theorem discarded_relative (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((balanced N).card : ℝ) ≤
      ((bulk N N.sqrt).card : ℝ) + δ * scale N := by
  filter_upwards [discarded_negligible (δ / 2) (by positivity)]
    with N hN
  have hs := mul_le_mul_of_nonneg_left (scale_lower N) hδ.le
  calc
    _ ≤ _ := hN
    _ = ((bulk N N.sqrt).card : ℝ) +
        δ * ((1 / 2 : ℝ) * N / (Real.log N) ^ 2) := by ring
    _ ≤ _ := add_le_add_right hs _
```

## 覆盖论证的机器编码

四条通道在源码中分别落成三个有限集与一个因子集：`small` 是区间 $[1,T]$ 在 $m\mapsto N-m$ 下的像，`squares` 是区间 $[1,\lfloor\sqrt{N}\rfloor]$ 在 $r\mapsto N-r^{2}$ 下的像，`N.primeFactors` 是 $N$ 的素因子集，`bulk N T` 是主体。覆盖命题写成

$$\mathfrak{B}(N)\subseteq\bigl((\mathfrak{U}(N,T)\cup S)\cup Q\bigr)\cup P,$$

其中 $S$、$Q$、$P$ 分别是上述三个有限集。随后用三次 `Finset.card_union_le` 与一次 `Finset.card_le_card` 把它转成基数不等式，最后由 `omega` 完成线性算术。三条通道的基数估计都借着 `Finset.card_image_le`：像的基数不超过定义域的基数，于是 $T$ 与 $\lfloor\sqrt{N}\rfloor$ 直接读出，不需要任何计数技巧。

互素性那一步的形式化值得记录。源码用 `Nat.coprime_add_self_right` 把 $\gcd(rq,N)$ 化成 $\gcd(rq,p)$，再用 `Nat.Prime.coprime_iff_not_dvd` 把"$p$ 不整除 $N$"翻译成互素；反方向若 $p\mid rq$，则由 `Nat.prime_eq_prime_of_dvd_pow` 一类的素性引理得 $p$ 必为 $r$ 或 $q$，与 $p\nmid N$ 冲突。这段推理在人写的证明里通常一句话带过，在源码里是四行。

## 渐近估计的三个输入

定理 7 用到 $(\ln x)^{2}=o(x^{1/2})$，源码取 `isLittleO_log_rpow_rpow_atTop` 在指数 $2$ 与 $1/2$ 处的实例，把 $\varepsilon=\delta/3$ 代入 `.bound` 得到最终不等式。定理 5 用到 $k^{2}\le2^{k}$（$k\ge4$），由 `Nat.le_induction` 归纳。定理 8 用到部分积的显式下界 $(k+2)/(2(k+1))$，由 `Finset.prod_range_succ` 逐项乘入。三个输入都是初等的，没有一个需要解析数论的深层估计；这也是把余项写成 $T+\lfloor\sqrt{N}\rfloor+\omega(N)$ 的回报——余项越显式，形式化越短。

## 数值复核与作图

图 1 由 Python 脚本生成，脚本与稿件同目录，读入的只有闭式表达（$\ln(53/47)$、$6/53$、$53/100$ 等），不含拟合参数。图中所有数值均可由定理 10 的区间复核：$5.8\ln(53/47)=0.696837$ 与 $5.802\ln(53/47)=0.697077$ 之间的宽度为 $2.4\times10^{-4}$，与三级截断余项 $8\times10^{-10}$ 相差五个数量级。


# 数据与代码可用性

本文不含实测数据。形式化源码为 `NearBalancedAngularSemiprimePrice.lean`，与本文图 1 的绘图脚本、参考文献库一并随稿件提供；脚本只读入闭式常量，重跑即可复现图中的全部曲线与标注。

# 作者贡献

茂叠哈基醚：提出研究问题，完成形式化证明与数值复核，撰写全文。

# 利益冲突声明

作者声明无利益冲突。

# 致谢

感谢 Lean 与 Mathlib 社区维护的形式化数学基础设施。

%% 参考文献标题 参考文献