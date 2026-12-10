# Goldbach / 函数域 Lean 形式化：两篇中文论文与源码

本仓库收录两份从 Lean 4 形式化源码整理出的中文论文，以及它们对应的源码文件。

- 作者：茂叠哈基醚（四川大学化学学院，3147159492@qq.com）
- 论文排版：Nature 风格单栏（A4、宋体 / Times New Roman 五号、章标题黑体、三线表、上标数字引用）
- 全部公式为 Word 原生 OMML，参考文献由 CSL（`nature.csl`）生成

## 目录

```
papers/
  01-near-balanced-angular/   近平衡角窗半素数分解（整数侧，9 页）
  02-f2t-even-slices/         F₂[X] 偶数分支 Frobenius 切片 Chowla 界（函数域侧，7 页）
lean/
  lean-toolchain, lakefile.toml
  Conjectures/Goldbach/…      两篇论文对应的源码模块（含三个前件模块）
```

每篇论文目录里有：`.docx`（交付版）、`.pdf`（同版预览）、`manuscript.md`（稿件源文件）、`format.txt`（版式要求）、`refs.bib`（文献库）、`fig1.py` 与 `fig/fig1.png`（图 1 及其生成脚本）。

## 两篇论文的结论

**第一篇（整数侧）** 设 $N$ 为整数、$p$ 为素数，要求 $N-p=rq$ 是"近平衡"半素数，即 $q^{47}\le r^{53}$。三个结果：

1. 窗的乘积侧形式 $(rq)^{47}\le r^{100}$ 与比值侧形式 $q^{47}\le r^{53}$ 严格等价，该等价把窗识别为双曲分割 $rq=N$ 的临界线 $q=N^{53/100}$；
2. 以 $m=N-p$ 作变量替换，平衡计数与主体计数之差被四条通道完整覆盖，得 $|\mathfrak{B}(N)|\le|\mathfrak{U}(N,T)|+T+\lfloor\sqrt N\rfloor+\omega(N)$，进而 $|\mathfrak{B}(N)|\le|\mathfrak{U}(N,\lfloor\sqrt N\rfloor)|+2\sqrt N+\log_2 N$；
3. 在 Hardy–Littlewood 尺度 $\mathfrak{s}(N)$ 下，丢弃集对任意 $\delta>0$ 最终小于 $\delta\,\mathfrak{s}(N)$，故归一化价格 $\mathfrak{p}(N)\to0$——角窗在主项尺度上不收费。

另附算术一致性证书 $5.8\ln(53/47)<0.697<5.802\ln(53/47)$。

**第二篇（函数域侧）** 在 $\mathbb{F}_2[X]$ 上，对偶数分支 Frobenius 分裂族 $\mathcal{F}_{m,d}=\{F_0^2+XF_1^2\}$ 的 $\theta$-切片（$d=\lfloor\theta m\rfloor$，$1/2<\theta<1$）证明

$$
\frac{1}{|\mathcal{F}_{m,d}|}\Bigl|\sum_{f_0,f_1}\prod_{j<2s}\mu\bigl(F_0^2+XF_1^2+h_j^2\bigr)\Bigr|\le C\,e^{-cm},
$$

即把前件的多项式损失 $m^{C_s}2^{-\delta_\theta m}$ 压成纯指数 $Ke^{-cm}$，其中 $c=\delta_\theta\ln2/2$、$N=\lceil C_s\rceil$、$K=N!/c^N$。指数率因此减半，代价是一次性常数 $K$。

两篇都**不**声称证明 Goldbach 猜想；第一篇是归约，第二篇依赖前件定理，均已在文中"局限"一节写明。

## 重新生成 Word

需要 `md-to-word` 4.1.0（`pip install md-to-word-docx`）：

```bash
cd papers/01-near-balanced-angular
md-to-word manuscript.md -f format.txt -o 近平衡角窗半素数分解_中文稿_茂叠哈基醚.docx
```

```bash
cd papers/02-f2t-even-slices
md-to-word manuscript.md -f format.txt -o 偶数分支Frobenius切片Chowla界_中文稿_茂叠哈基醚.docx
```

## 关于 `lean/` 目录

这里放的是两篇论文直接引用的模块：主文件两个，前件三个（`Part7`、`Part23b1`、`Part23b2`）。**它们不是可独立构建的完整工程**——完整工程还包含数十个上游模块，体积远大于本仓库，因此只收录论文中点名引用、需要对照阅读的部分。

- `NearBalancedAngularSemiprimePrice.lean`：第一篇的全部 11 个声明。
- `F2tPart23EvenSlicesExpDecay.lean`：第二篇的主定理；`F2tPart23EvenSlicesExpDecay/` 下的三个模块定义 $\mu$、族 $\mathcal{F}_{m,d}$、常数 $C_s$ 与 $\delta_\theta$，以及第二篇依赖的前件定理 1.3(i)。

工具链：Lean `v4.36.0`，Mathlib 固定在提交 `fc4f59e`（见 `lean/lakefile.toml`）。两个主文件均不含 `sorry`，不引入新公理。

## 许可

论文与源码仅作学术交流使用；如需引用或转载，请先联系作者。