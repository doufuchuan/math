# Why the proved real-character tail cannot be extended / 实特征尾项方法为何无法推广

Analysis of the only 194-point proved leaf in the reduction tree
(`L-goldbach-alpoge-smooth-real-negative-prime-tail`, 1372 lines, GitHub `main`),
undertaken to see whether its method can prove the remaining open leaf
`L-goldbach-alpoge-smooth-nonreal-negative-prime-tail` (340 pts, `T ≤ 15/512`).

分析归约树中唯一的高分已证叶子（194 分、1372 行源码），目的是判断其方法能否
证出仍开放的 `smooth-nonreal-negative-prime-tail`（340 分，`T ≤ 15/512`）。

---

## 1. The proved master lemma / 已证主引理

`AlpogeSmoothRealNegativePrimeTail.lean` 的 `SmoothTail.energy`：

```
theorem energy (hN : 625001627654 ≤ N) (hg : LocalGRH N)
    (P : DirichletCharacter ℂ N → Prop) [DecidablePred P]
    (hP : ∀ χ, P χ → χ ∈ OddBudget.family N ∧ 64 < χ.conductor) :
    (2 / (N.totient : ℝ)) * ∑ χ, (if P χ then (smoothPrime N χ.primitiveCharacter).re ^ 2 else 0)
      ≤ 1/1728
```

其中 `OddBudget.family N` = **实值奇特征**
`(∀ u, (χ u).im = 0) ∧ χ(-1) = -1`。文件注释明说：该界对实奇特征的**任意子族**
成立，不需要符号限制，也不需要中心消失假设。

因为 `1/1728 < 1/512`，这个引理直接给出 194 分题目的结论（题目只需 1/512，
实际余量约 3.4 倍）。

## 2. Proof anatomy / 证明解剖

`energy` 的证明只有四步：

| 步骤 | 源码定理 | 内容 | 是否依赖实值性 |
|---|---|---|---|
| 逐点界 | `RealOddResponse.character_bound` | `|Re smoothPrime χ| ≤ (13/4)·log N` | **否**（对所有导子 >64 的奇特征成立） |
| 计数限制 | `OddBudget.real_count_double` | `2·|family N| ≤ nroot N` | **是**（关键） |
| 预算 | `OddBudget.sharp_six` | `(2/φ)·(|family|·(6 log N)²) ≤ 1/512` | 是（经计数） |
| 缩放 | `169/576` + `norm_num` | `(169/576)·(1/512) ≤ 1/1728` | 否 |

`real_count_double` 的证明：实奇特征满足 `χ² = 1`（由 `χ⁻¹ = χ`，因为
`(χ u).im = 0` 使 `star (χ u) = χ u`），于是把 `family` 与其乘一个固定 ρ 的
平移 `T` 一起经 `DirichletCharacter.mulEquiv_units` 注入到
`{x : ZMod N | x² = 1}`，得到 `2|family| ≤ nroot N`。`nroot N` 约为 `2^ω(N)`，
由 `nroot_odd`/`nroot_two`/`root_bound` 控制为 `N` 的很小幂次；配合
`log N ≤ 28·(N/6.25e11)^(1/8)`（`finish_six`）得到常数 1/512。

**结论：常数预算完全来自"实奇特征极少"这个计数事实，而不是来自解析逐点界。**
The constant budget comes entirely from the counting restriction, not from the
analytic pointwise bound.

## 3. The obstruction / 推广障碍

非实奇特征的数量是 `φ(N)/2`（几乎全部特征的一半），与 `nroot N ≈ 2^ω(N)`
相差数量级。对全奇特征族使用同一个逐点界：

```
(2/φ) · (φ/2) · ((13/4)·log N)² = ((13/4)·log N)²
```

这是随 `N` 增长的量，在题设 `N ≥ 625001627654`（`log N ≈ 27`）时约为
`(13/4·27)² ≈ 7700`，而目标常数只有 `15/512 ≈ 0.0293`。相差五个数量级。
所以 **`energy` 型论证不可能给出非实特征版的常数界**。

这一诊断已形式化为 `GoldbachReductionChain.lean` 中可编译的定理：
`energy_scale`、`energy_margin`、`real_tail_margin`、`count_fraction`、
`full_family_pointwise_unbounded`、`full_family_budget_exceeds_target`。
它们把上述缩放恒等式、计数比例与"全族预算超目标"变成 Lean 核验的事实。

## 4. What the open task actually needs / 开放题真正需要什么

`smooth-nonreal-negative-prime-tail` 的题面还带三个筛选条件：非实、中心为零
(`LFunction (1/2) = 0`)、负响应 (`Re primitivePrime < −1/8`)。共轭对 `(χ, χ̄)`
的 `smoothPrime` 互为共轭，实部相同，因此负响应特征成对出现；中心消失比例
（已有 `small-odd-center-nonvanishing` 等证书）只能限制支集大小。但这些**都
不能替代**在 φ(N) 量级族上控制带权平方和所需的实质性输入。

Brief 明确指向：按共轭对与诱导导子归组、研究中心消失与负素数响应的联合大值，
需要**同一特征内零点相关估计或在单一模数上一致的对数导数界**（Li–Liu §8 /
Alpöge 未公开证明），或带权大筛。这正是平台把它标为 340 分研究级的原因。

## 5. Honest conclusion / 诚实结论

* 已证 194 分引理的方法**不能**推广到 340 分开放题；原因是结构性的（计数瓶颈），
  不是技术细节或常数调优能绕过的。
* 因此这条链的最底层确实需要新的数学工具，现有 Mathlib + 研究台已验证模块
  不足以完成。
* 结合上一轮结论（每个开放节点都留一个开放输入、两道零点对题被 CLOSED 且
  尚无反证裁决），**当前最现实的得分路径是形式化反证**，而非硬攻开放叶子；
  但构造满足冻结题面的严格反例本身也需要具体零点数据，同样不易。
* 本轮成果是**精确的负面诊断 + 可编译的预算核算**，不谎称证出任何开放题。
  `GoldbachReductionChain.lean` 全部定理经 Lean 4.37.0-rc2 + Mathlib 编译，
  公理仅 `[propext, Classical.choice, Quot.sound]`。
