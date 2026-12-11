# Perron 截断误差的形式化证明（常数 $C=12$）

> 本期归档于 [`math`](../README.md) 仓库 · 2026-12 · 主题目录 `perron-truncation/`

Lean 4 / Mathlib 形式化：**加权 Perron 矩形截断误差**，即 Goldbach 开放证明研究台双素数台（desk `twin-primes`）问题

> **`L-twin-primes-vaughan-perron-weighted-rectangle-error`**
> 赛道 `09-almost-prime-twins` · 角色 `lemma` · 分值 4

的冻结命题的一份**完整、无 `sorry`** 的独立证明。

* 研究台入口：<https://www.movan.tech/goldbach/>
* 冻结命题原文：[`desk/frozen-statement.txt`](desk/frozen-statement.txt)
* 开放题筛查报告：[`SCREENING.md`](SCREENING.md)（三台 895 道可领题的定量判定 + 复现脚本）
* 数学报告（中英双语全文）：[`PAPER.md`](PAPER.md) 索引 · [`PAPER.zh.md`](PAPER.zh.md) 中文 · [`PAPER.en.md`](PAPER.en.md) English

## 结论

```lean
theorem frozen_perron_task : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M*R ≤ N →
    ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ, … ‖…‖ ≤ C*(N : ℝ)/T*(∑ b ∈ B, ‖a b.1 b.2‖)) := by
  exact PerronWindow.perron_rectangle_error
```

> 代码块中的 `…` 为省略号，完整原文见 [`desk/frozen-statement.txt`](desk/frozen-statement.txt)；`PerronFinal.lean` 末尾使用的是**逐字原文**，编译通过即证明两边命题等价。

取 $C = 12$。单频估计为
$$\Bigl|\frac{1}{2\pi}\int_{-T}^{T}\frac{e^{(\sigma+it)a}}{\sigma+it}dt-\mathbf 1_{Y>1}\Bigr|<\frac{1}{2\pi}\Bigl(\frac{2e^{\sigma a}}{|a|\,T}+\varepsilon\Bigr),\qquad a=\log Y .$$

## 状态声明（重要）

该研究台问题在我们完成形式化的过程中**已被另一份提交通过**（台方 `catalogue-status` 显示 `proved: true`）。
因此本仓库

* **不主张**任何解题优先权、积分或「首个通过」记录；
* 发布的是同一冻结命题的一份**独立形式化**，用于沉淀 Perron 截断层的可复用机器；
* 未向研究台仓库推送任何分支、未创建任何 PR。

## 验证

* `PerronFinal.lean`：**1777 行、78 条定理 + 5 个定义，0 处 `sorry`、0 自定义公理**，`0` 编译错误。
* 公理依赖：仅 `propext`、`Classical.choice`、`Quot.sound`。
* 复现步骤见 [`VERIFY.md`](VERIFY.md)。

工具链：Lean `v4.37.0-rc2`，Mathlib `42016187e892c1851de2e03ed93829650f33b101`（见 `lean-toolchain`、`lakefile.toml`）。

## 仓库结构

```
PerronFinal.lean          主交付物：全部引理 + 冻结命题（自包含，仅 import Mathlib）
split/
  PerronWindow.lean       算术层：X/b 比较、log 双边估计、逐点→加权归约
  PerronContour.lean      复分析层：矩形 Cauchy–Goursat、绕数、pG 整函数、截断误差
  PerronMerged.lean       上述两者合并（不含冻结命题）
  GoldbachToolkit.lean    原始特征 → 除数 Möbius 分解（另题用途）
  NineHarmonicWindow.lean 中央窗口拆分与质量归约（另题用途）
desk/
  frozen-statement.txt    台方冻结命题原文
  brief.txt               台方题面说明（zh/en）
SCREENING.md              开放题筛查报告（含复现命令）
tools/screen.py           筛查复现脚本
PAPER.md                  论文索引（双语摘要 + 元数据）
PAPER.zh.md               中文全文
PAPER.en.md               English full text
VERIFY.md                 验证与复现说明
```

## 证明一句话概括

把极点留在矩形 $[-\sigma_1,\sigma]\times[-T,T]$ 内部，用整函数
$G_a(z)=\mathrm{dslope}(\exp(\cdot a),0)(z)=(e^{az}-1)/z$ 吸收可去奇点，则
$\oint e^{az}/z\,dz=\oint G_a+\oint dz/z=0+2\pi i$，而 $\oint dz/z$ 的绕数由四个 $\arctan$ 配对给出**精确**的 $2\pi$——**全程不需要 Dirichlet 积分 $\int\sin x/x=\pi/2$**（Mathlib 中没有）。
