# 加权 Perron 矩形截断误差的形式化证明（常数 $C=12$）
# A Formal Proof of the Weighted Perron Rectangle Error ($C=12$)

**完整论文 / Full paper：**
[`PAPER.zh.md`](PAPER.zh.md)（中文全文） · [`PAPER.en.md`](PAPER.en.md)（English full text）

---

## 问题出处 / Provenance

| 项目 / Item | 内容 / Value |
|---|---|
| 研究台 / Desk | Goldbach 开放证明研究台 · `twin-primes` |
| 入口 / Entry | <https://www.movan.tech/goldbach/> |
| **问题号 / Problem number** | **`L-twin-primes-vaughan-perron-weighted-rectangle-error`** |
| 赛道 / Track | `09-almost-prime-twins` |
| 角色 / Role | `lemma` |
| 分值 / Points | **4** |
| 台方状态 / Desk status | `proved: true`（已由另一份提交通过 / solved by another submission） |
| 本文立场 / Our claim | **不主张优先权**，发布独立形式化 / **no priority claimed**, independent formalization |

---

## 摘要 / Abstract

**中文.** 本文给出 Lean 4 / Mathlib 形式化证明：单个频率上 Perron 截断积分与阶跃函数的误差
$\bigl|K_T(a,\sigma)-\mathbf 1_{Y>1}\bigr|\lesssim 1/(T\min(\sigma,|a|))$，并沿有限复权族求和，得到加权矩形误差的**显式常数 $C=12$**。证明把极点留在矩形内部、用整函数 `dslope (fun z => exp (z*a)) 0` 吸收可去奇点，从而
$\oint e^{az}/z\,dz=0+2\pi i$，**完全不需要 Dirichlet 积分** $\int\sin x/x=\pi/2$（Mathlib 无此结果）；绕数由四个 $\arctan$ 配对给出**精确** $2\pi$，无需任何极限论证。规模：1777 行、78 条定理 + 5 个定义、0 `sorry`、0 自定义公理。

**English.** We formalize in Lean 4 / Mathlib the single-frequency truncated Perron error
$\bigl|K_T(a,\sigma)-\mathbf 1_{Y>1}\bigr|\lesssim 1/(T\min(\sigma,|a|))$ and sum it over a finite family of complex weights, yielding the weighted rectangle error with the **explicit constant $C=12$**. Keeping the pole inside the rectangle and absorbing the removable singularity with the entire function `dslope (fun z => exp (z*a)) 0` gives $\oint e^{az}/z\,dz=0+2\pi i$ and **dispenses with the Dirichlet integral** $\int\sin x/x=\pi/2$ (absent from Mathlib). The winding number is an **exact** $2\pi$ — four arctangents pair off — so no limiting argument is needed. Size: 1777 lines, 78 theorems + 5 definitions, 0 `sorry`, 0 custom axioms.

---

## 主结果 / Main result

$$\boxed{\;\Bigl\|\sum_{\substack{b\in B\\ b_1b_2\le N}}a_b-\frac{1}{2\pi}\int_{-T}^{T}\sum_{b\in B}a_b\,\frac{X^{s_b}}{s_b}\,dt\Bigr\|\le 12\,\frac{N}{T}\sum_{b\in B}|a_b|\;}$$

其中 $X=N+\tfrac12$、$\sigma=1/\log N$、$s_b=\sigma+it$、$B=(M,2M]\times(R,2R]$、$MR\le N$、$T\ge1$，$a_b\in\mathbb C$ 任意。

/ Here $X=N+\tfrac12$, $\sigma=1/\log N$, $s_b=\sigma+it$, $B=(M,2M]\times(R,2R]$, $MR\le N$, $T\ge1$, and $a_b\in\mathbb C$ are arbitrary weights.

Lean 侧对应 `PerronWindow.perron_rectangle_error`，并由 `frozen_perron_task` 逐字对齐台方冻结命题
（`/ The Lean counterpart is PerronWindow.perron_rectangle_error, aligned verbatim with the desk's frozen statement by frozen_perron_task.`）。

---

## 验证 / Verification

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 PerronFinal.lean
```

```
'frozen_perron_task' depends on axioms: [propext, Classical.choice, Quot.sound]
```

工具链 / Toolchain：Lean `v4.37.0-rc2`、Mathlib `42016187e892c1851de2e03ed93829650f33b101`。详见 [`VERIFY.md`](VERIFY.md)。
