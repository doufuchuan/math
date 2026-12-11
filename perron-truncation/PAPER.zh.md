# 加权 Perron 矩形截断误差的一个形式化证明（常数 $C=12$）

*（English version: [`PAPER.en.md`](PAPER.en.md)；索引页: [`PAPER.md`](PAPER.md)）*

---

## 摘要

本文给出一份 Lean 4 / Mathlib 形式化证明，内容是对**单个频率**上 Perron 截断积分与阶跃函数的误差估计，并把它沿有限权族求和，得到加权矩形和误差的显式常数 $C=12$。该命题来自 Goldbach 开放证明研究台（`movan.tech/goldbach`）双素数台（desk slug `twin-primes`）的问题
**`L-twin-primes-vaughan-perron-weighted-rectangle-error`**（赛道 `09-almost-prime-twins`，角色 `lemma`，分值 4）。

证明的关键在于**绕开 Dirichlet 积分**：不把围道收缩到极点（那将要求 $\int_0^\infty \sin x/x = \pi/2$，Mathlib 中没有），而是把极点留在矩形内部，用一个整函数
`dslope (fun z => exp (z*a)) 0` 吸收可去奇点，于是
$$\oint_{\partial R}\frac{e^{az}}{z}\,dz=\oint_{\partial R}G(z)\,dz+\oint_{\partial R}\frac{dz}{z}=0+2\pi i .$$
绕数的计算是**精确等式**而非极限：$T$ 方向的四个 $\arctan$ 两两配对成 $\pi/2$，总和恰为 $\pi$。

形式化规模：单文件 **1777 行、78 条定理、5 个定义、0 处 `sorry`、0 个自定义公理**，`#print axioms` 仅显示 `propext`、`Classical.choice`、`Quot.sound`。

---

## 1. 问题出处与编号

| 项目 | 内容 |
|---|---|
| 研究计划 | Goldbach 开放证明研究台（Perron 公式 / Vaughan 恒等式 / 殆素数双子） |
| 入口文档 | <https://www.movan.tech/goldbach/> ，领取指南 `join-zh.txt` |
| 研究台标识 | `twin-primes`（双素数台） |
| **问题编号** | **`L-twin-primes-vaughan-perron-weighted-rectangle-error`** |
| 赛道 / 角色 / 分值 | `09-almost-prime-twins` / `lemma` / **4 分** |
| 依赖 | 无（`depends_on = []`，`takes_cuts = false`） |
| 台方状态 | 目录接口 `catalogue-status` 显示 **`proved: true`** |

**关于优先权**：该题在我们完成形式化的过程中已被另一份提交通过，因此**本文不主张任何解题优先权或积分**。本文发布的是同一冻结命题的一份**独立形式化**，目的是把「Perron 截断 + 加权求和」这一层的可复用机器沉淀下来——它是同族问题（`vaughan-perron-half-integer-bound`、`vaughan-singleton-square-kernel`、`vaughan-balanced-signed-hyperbola`、`vaughan-transition-signed-hyperbola` 等）的直接前置件。

冻结命题原文见 [`desk/frozen-statement.txt`](desk/frozen-statement.txt)，与 Lean 文件末尾的 `frozen_perron_task` 逐字一致。

---

## 2. 数学背景

### 2.1 Perron 公式

对 $Y>0$、$\sigma>0$，

$$\frac{1}{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty}\frac{Y^{s}}{s}\,ds=\begin{cases}1,& Y>1,\\[2pt] 0,& Y<1.\end{cases}$$

令 $s=\sigma+it$、$a=\log Y$，被积核即 $e^{(\sigma+it)a}/(\sigma+it)$，实数形式为

$$K_T(a,\sigma):=\frac{1}{2\pi}\int_{-T}^{T}\frac{e^{(\sigma+it)a}}{\sigma+it}\,dt .$$

**截断误差**的经典结论是

$$\bigl|K_T(a,\sigma)-\mathbf 1_{Y>1}\bigr|\ \lesssim\ \frac{1}{T\min(\sigma,|a|)} ,$$

其中 $a\to0$（即 $Y\to1$）是最坏情形——这正是本题把 $X$ 取成**半整数** $X=N+\tfrac12$ 的原因：对整数 $b$，$a=\log(X/b)$ 不可能接近 $0$，从而 $\min(\sigma,|a|)\gtrsim 1/N$。

### 2.2 把逐项误差升成加权和误差

设 $B$ 是 $(M,2M]\times(R,2R]$ 的整点集，$a_b\in\mathbb C$ 是任意复权。则

$$\Bigl\|\sum_{b\in B,\ b_1b_2\le N}a_b-\frac{1}{2\pi}\int_{-T}^{T}\sum_{b\in B}a_b\,\frac{X^{s_b}}{s_b}\,dt\Bigr\|\le C\,\frac{N}{T}\sum_{b\in B}|a_b|$$

只需要两项输入：**逐点**的 $|K_T-\mathbf 1|\le C N/T$（对 $b_1b_2\le N$ 与 $>N$ 两个分支各一次），以及**有限和与积分可交换**（核在竖线上连续，因为 $\sigma>0$）。

---

## 3. 主定理

### 3.1 冻结命题（Lean，逐字）

```lean
theorem frozen_perron_task : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M*R ≤ N →
    ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ,
    let B := (Finset.Ioc M (2*M)).product (Finset.Ioc R (2*R))
    let X : ℝ := (N : ℝ)+1/2
    let σ : ℝ := 1/Real.log (N : ℝ)
    let kernel := fun (t : ℝ) (b : ℕ × ℕ) =>
      let s := (σ : ℂ)+Complex.I*(t : ℂ)
      Complex.exp (s*(Real.log (X/((b.1*b.2 : ℕ) : ℝ)) : ℂ))/s
    ‖(∑ b ∈ B.filter (fun b => b.1*b.2 ≤ N), a b.1 b.2) -
      (1/(2*(Real.pi : ℂ)))*(∫ t in -T..T, ∑ b ∈ B, a b.1 b.2 * kernel t b)‖ ≤
      C*(N : ℝ)/T*(∑ b ∈ B, ‖a b.1 b.2‖)) := by
  exact PerronWindow.perron_rectangle_error
```

### 3.2 主定理（工作形式）

```lean
theorem perron_rectangle_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M * R ≤ N →
      ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ, … := …
```

取 $C=12$。核心的**单频估计**是

```lean
theorem perron_one_near (a σ T : ℝ) (ha : 0 < a) (hσ : 0 < σ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ‖1 − (1/(2π)) * ∫_{-T}^{T} pK a (σ + i t) dt‖ < (1/(2π)) * (2·(e^{σa}/a)/T + ε)
```

及其 $a<0$ 的对偶形式 `perron_zero_near`（右移围道，误差项为 $2e^{\sigma a}/((-a)T)+\varepsilon$）。

---

## 4. 证明结构

记 $R=[-\sigma_1,\sigma]\times[-T,T]$，$pK(a,z)=e^{za}/z$，$G_a(z)=\mathrm{dslope}(\exp(\cdot a),0)(z)$。

| 阶段 | 内容 | 代表引理 |
|---|---|---|
| 0 | 算术层：$X/b$ 与 $1$ 的比较、$\log$ 的双边估计、$\sigma$ 下界 | `one_lt_X_div_iff`、`log_lower_of_le`、`log_upper_of_le`、`min_sigma_log_lower` |
| 1 | 矩形上的 Cauchy–Goursat（$\varepsilon>0$ 版本，避开极点） | `contour_boundary_zero`、`contour_vertical_rearrange` |
| 2 | 整函数化：$G_a$ 整、$e^{az}/z=G_a(z)+1/z$ | `pG_differentiable`、`exp_div_eq_pG_add`、`contour_pG_zero` |
| 3 | 绕数：$\int dy/(u^2+y^2)$ 的 $\arctan$ 原函数；四条边合成 | `integral_one_div_sq_add_sq`、`integral_inv_vertical`、`winding_rect` |
| 4 | 绕数为**精确** $2\pi$（无需取极限） | `winding_sum_eq_pi` |
| 5 | 横边/左竖边衰减 | `horizontal_decay`、`left_edge_bound_two` |
| 6 | 单频误差 $O(1/T)$ | `perron_R_bound`、`perron_R_near`、`perron_one_near` |
| 7 | $a<0$ 分支：右移围道（矩形不含原点），远边 $e^{Ra}/R\to0$ | `bdry_exp_div_shift`、`perron_zero_R_bound`、`perron_zero_near` |
| 8 | 常数 $C=12$；求和/积分交换；三角不等式装配 | `const_bound`、`zero_branch_const`、`perron_pointwise_bound`、`integral_finset_kernel_gen`、`perron_rectangle_error` |

### 4.1 为什么绕开 Dirichlet 积分

把围道收缩到极点（$\varepsilon\to0^+$）是最直观的路线，但半留数 $\pi$ 之外还需要 $\int_0^\infty\sin(ax)/x\,dx=\pi/2$ 才能凑出 $2\pi$。**Mathlib 没有 Dirichlet 积分**（也没有 `Real.integral_exp`，我们自行用微积分基本定理补了 `integral_exp_interval`）。因此本文采用**跨极点**路线：

$$G_a(z)=\frac{e^{az}-1}{z}\ (z\ne0),\qquad G_a(0)=a,$$

`dslope` 天生就是「可去奇点已被填好」的函数，于是 `pG_differentiable` 只需三行：

```lean
rw [← differentiableOn_univ]
rw [pG, Complex.differentiableOn_dslope (s := Set.univ) (c := 0) univ_mem]
intro w _; fun_prop
```

完全不需要黎曼可去奇点定理的繁琐形式。

### 4.2 绕数是精确的

$$\oint_{\partial R}\frac{dz}{z}=i\Bigl(\arctan\frac{\sigma}{T}+\arctan\frac{\sigma_1}{T}+\arctan\frac{T}{\sigma}+\arctan\frac{T}{\sigma_1}\Bigr).$$

由 $\arctan u+\arctan(1/u)=\pi/2\ (u>0)$，$\{\sigma/T,\,T/\sigma\}$ 与 $\{\sigma_1/T,\,T/\sigma_1\}$ 各贡献 $\pi/2$，总和**恰为** $\pi$。所以

$$\oint_{\partial R}\frac{dz}{z}=2\pi i\quad\text{（等式，不是极限）}.$$

这一点在形式化里很有价值：省掉了 $T\to\infty$ 与 $\sigma_1\to\infty$ 的所有收敛性论证；$\sigma_1\to\infty$ 只在最后消去左竖边 $O(e^{-\sigma_1a}/\sigma_1)$ 时用到。

### 4.3 半整数核的余量

对整数 $b$，$a=\log(X/b)$ 且 $X=N+\tfrac12$：

* $b\le N$：$X/b-1\ge \tfrac{1}{2b}\ge\tfrac1{2N}$，故 $a\ge \frac{1}{2N+2}$；
* $b\ge N+1$：$1-X/b\ge\tfrac1{2b}$，故 $a\le -\frac{1}{2N+2}$。

两分支都得到 $1/|a|\le 2N+2$，与 $\sigma=1/\log N$ 同阶——这正是题面里 $\sigma$ 与 $N/T$ 因子能对上的原因。

---

## 5. 常数 $C=12$ 的确定

单频误差为 $\frac{1}{2\pi}\bigl(\frac{2e^{\sigma a}}{|a|\,T}+\varepsilon\bigr)$，取 $\varepsilon=N/T$。

| 分支 | $e^{\sigma a}$ | $1/\lvert a\rvert$ | 分子上界 | 除以 $2\pi\ge 6$ 后 |
|---|---|---|---|---|
| $b_1b_2\le N$（$a>0$） | $\le e^2\le 9$ | $\le 2N+2$ | $2\cdot 9(2N+2)+N=37N+36$ | $\le (37N+36)/(6T)\le 12N/T$ |
| $b_1b_2> N$（$a<0$） | $\le 1$ | $\le 2N+2$ | $2(2N+2)+N=5N+4$ | $\le (5N+4)/(6T)\le 12N/T$ |

因 $N\ge3$：$37N+36\le 72N\le 24\pi N$ 与 $5N+4\le 72N$ 均成立（用了 $\pi>3$，即 `Real.pi_gt_three`）。故 $C=12$ 足够；实现中最紧的可取常数约 $4.4$，但我们只追求**显式可核验**，未做最优化。

---

## 6. 形式化要点（踩过的坑）

1. **`Complex.ofReal_div` 是 `simp` 引理**：它会把 $\uparrow(\sigma/(\sigma^2+y^2))$ 推成 $\uparrow\sigma/\uparrow(\sigma^2+y^2)$，此后 `.re` 再也化不动。正确做法是用**裁剪过的 `simp only` 列表**，绝不放 `Complex.ofReal_div`，并手工提供 $\uparrow\sigma^2+\uparrow y^2=\uparrow(\sigma^2+y^2)$。
2. **不要在 $\mathbb C$ 上用 `field_simp` 硬碰 $i^2=-1$**：会生成 $i^3$ 项，`ring` 永远关不掉。横边恒等式 $1/(x-iT)-1/(x+iT)=2iT/(x^2+T^2)$ 的正确证明是**复用**已证的 $1/(\sigma+iy)$ 的实虚分解（把 $T$ 与 $-T$ 各代一次），相减后只剩纯 cast 代数。
3. **`div_le_iff₀` 与 `le_div_iff₀` 不等价**：左边是除法用前者，右边是除法用后者（这个坑踩了四次）。
4. **`Tendsto.add` 右结合**、而目标里 `a+b+c+d` 左结合，括号对不上会报「类型不匹配」而看不出原因。
5. **大目标必须拆成小定理**：把「原样套引理」与「算术变形」写进同一个 `theorem` 会触发 `whnf` 死循环，把 `maxHeartbeats` 提到 $8\times10^6$ 也无济于事；拆开后立刻通过。这条纪律在本文件里最有效。
6. `(σ₁)` 类参数只要求 $\ne0$ 时，**可以直接代负数**：右移矩形 $[\sigma,R]$ 的「边界积分为零」直接由 `bdry_exp_div` 代 $\sigma_1=-\sigma$ 得到，省掉整套四边重证。

---

## 7. 验证与复现

```bash
# 需要 Lean 4.37.0-rc2 + Mathlib 42016187e892c1851de2e03ed93829650f33b101
lake exe cache get          # 或预先 lake build Mathlib
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 PerronFinal.lean
```

* 规模：**1777 行**，78 条 `lemma`/`theorem` + 5 个 `def`（共 83 个声明），**0 处 `sorry`**，0 个自定义 `axiom`。
* 公理检查：

```
'frozen_perron_task' depends on axioms: [propext, Classical.choice, Quot.sound]
'PerronWindow.perron_rectangle_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

即：不含 `sorryAx`，不含任何超出 Lean 三条标准公理的假设。

---

## 8. 与研究台其他问题的关系

本题是 Vaughan/Perron 家族的**逐项核估计**（其 brief 自述：「半整数核已逐个 $k$ 估计；在有限矩形内交换积分与求和并取三角不等式，把截断误差明确落到真实系数的绝对值总和」）。它本身不产生素数分布输入，但下游的

* `L-twin-primes-vaughan-balanced-signed-hyperbola`（平衡区，800 分）
* `L-twin-primes-vaughan-transition-signed-hyperbola`（过渡区，800 分）

都需要「同一频率的 Möbius 和 + 带符号 Vaughan 权在积分内的节省」。本文交付的 `PerronFinal.lean` 已经把其中**与素数无关的那一半**（核的截断误差、求和/积分交换、绝对值质量）完全形式化，下游只需补 Möbius/Vaughan 部分。

同一套围道/绕数/截断机器也可直接复用给 Goldbach 台里所有形如
$\bigl|\sum a_b-\frac1{2\pi}\int\sum a_b K_b\bigr|\le C\,W/T$ 的题。

---

## 9. 文件清单

| 文件 | 内容 |
|---|---|
| `PerronFinal.lean` | **主交付物**：全部引理 + 冻结命题 `frozen_perron_task`（1777 行、83 个声明，自包含，仅 `import Mathlib`） |
| `split/PerronWindow.lean` | 算术层（$X/b$ 比较、$\log$ 估计、逐点→加权的归约） |
| `split/PerronContour.lean` | 复分析层（围道、绕数、$pG$、截断误差） |
| `split/PerronMerged.lean` | 上述两者的合并版（不含冻结命题） |
| `split/GoldbachToolkit.lean` | 原始特征 → 除数 Möbius 分解工具箱（另题用途，13 条引理） |
| `split/NineHarmonicWindow.lean` | 中央窗口拆分与质量归约（另题用途） |
| `PAPER.zh.md` / `PAPER.en.md` / `PAPER.md` | 本文中文全文 / 英文全文 / 双语索引 |
| `desk/frozen-statement.txt` | 台方冻结命题原文 |
| `desk/brief.txt` | 台方题面说明原文（zh/en） |

---

## 10. 参考文献

1. O. Perron, *Die Lehre von den Kettenbrüchen*, Teubner, 1913（Perron 公式）。
2. E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford, 1939（围道积分与 $\zeta$ 的显式公式）。
3. R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge, 1997（Vaughan 恒等式、Type I/II 和）。
4. L. Schoenfeld, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$ II*, Math. Comp. 30 (1976)（显式界传统）。
5. The Mathlib Community, *Mathlib4*, <https://github.com/leanprover-community/mathlib4>（`dslope`、`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`、`intervalIntegral.*`）。
6. Goldbach 开放证明研究台，<https://www.movan.tech/goldbach/>，问题 `L-twin-primes-vaughan-perron-weighted-rectangle-error`。
