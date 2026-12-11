# 开放题筛查报告（2026-12-12 夜）

**Screening report — what is actually provable on the three desks right now**

---

## 0. 方法与合规

- 全程遵守研究台规则：选题阶段每台**只查询一次**任务列表，不做定时扫描、不并行刷接口、不反复领取/释放。
- 目的不是抢分，而是回答一个可核查的问题：**当前可领的题里，有没有能在一次会话内形式化完成的**。
- 所有判断都落到可复现的数字上，而不是“感觉很难”。

## 1. 台面存量（`catalogue-status`，含已证/未证）

| 研究台 | 命题总数 | 已证 | 未证 | 当前可领 |
|---|---|---|---|---|
| `goldbach` | 6504 | 5150 | 1354 | 435 |
| `erdos` | 630 | 142 | 488 | 437 |
| `twin-primes` | 365 | 250 | 115 | 23 |

## 2. 第一筛：命题指纹去重（是否存在“换个编号重挂”的题）

对三台共 **7496** 个 `statement_sha256` 做分组：

- 分组数 7496（即**没有两题共享同一命题文本**，跨台也没有）；
- “同一指纹下既有已证又有未证”的组数：**0**。

结论：**不存在“同命题已被证过、以新编号重新挂出”的免费题**——这条路彻底排除。

## 3. 第二筛：`DirichletCharacter` 类（本文工具箱的直接适配面）

`goldbach` 台 435 道可领题中含 `DirichletCharacter` 的有 **105** 道；剔除同时含
`Real.log` / `riemannZeta` / `LFunction` / `completedLFunction` / `Filter.Tendsto`
的解析型后，只剩 **12** 道，且全部仍带解析成分（最“干净”的 `p376`/`p398` 一类属 Erdős 型）。

结论：**没有一道是纯特征代数恒等式**。此前那类（`alpoge-route-ratios-primitive-projection-*`）
已 `proved: true`，即本仓库 `split/GoldbachToolkit.lean` 所覆盖的题型已被清空。

## 4. 第三筛：Erdős 台纯算术命题（证伪同样得分）

`erdos` 台 437 道可领题中，不含 `Real.`/`ℝ`/`MeasureTheory`/`Filter.Tendsto`/`∫`/`Complex`/`Polynomial`
的纯算术命题 **141** 道（每题 4434 分），最短的只有 82 字符。逐条判定要点：

| 编号 | 命题（缩写） | 判定 |
|---|---|---|
| `p398` | `{n \| n!+1 = m²} = {4,5,7}` | 需排除所有其它 n（Berndt–Galway 级结果），非有限验证可及 |
| `p376` | `{n \| C(2n,n) 与 105 互素}` 无限 | Erdős–Graham 型，未解 |
| `p406` | 三进制数字 ⊆{0,1} 的 2 的幂有限 | 未解（已验 a=0,2,8 三个实例） |
| `p1003` | `{n \| φ n = φ(n+1)}` 无限 | 未解 |
| `p647` | `∃ n>24, sup_{m<n}(m + σ₀ m) ≤ n+2` | **见 §5，穷举到 3×10⁶ 无解** |
| `p699` | `∀ n i j …, ∃ 素数 p ≥ i, p \| gcd(C(n,i),C(n,j))` | 未解 |
| `p855` | `π(x+y) ≤ π x + π y` 终成立 | 需 PNT |
| `p251`/`p249` | `Σ pₙ/2ⁿ`、`Σ φ(n)/2ⁿ` 无理 | 未解 |

结论：**没有一条是“同余类穷举/有限 `decide`”能判定的**；它们的否定也都要求“无穷多例外”，同样不可及。

## 5. `p647` 的定量否证（本轮唯一做了实质计算的一条）

命题：存在 `n > 24` 使对所有 `m < n` 都有 `m + τ(m) ≤ n + 2`（`σ₀` = 除数个数）。

用筛法算出 `τ(1..3·10⁶)` 后逐 `n` 维护 `M(n) = max_{m<n}(m+τ(m))`：

```
valid n > 24 with M(n) <= n+2 : 0   (检查到 n = 3,000,000)
```

原因是约束集中在 `n−1, n−2, …` 附近：需要 `τ(n−1) ≤ 3`、`τ(n−2) ≤ 4`、`τ(n−3) ≤ 5`……
同时所有小 `m` 也满足 `m+τ(m) ≤ n+2`。这既不是有限验证能证的（无见证数），
也不是有限枚举能反证的（需证“无穷多例外”）。**判定：不可做。**

> 注：`p647` 的取值也说明了这类题的普遍形态——**存在性命题的见证数可能极其稀少**，
> 即使命题为真也无法用 `decide` 交付。

## 6. 已清空的 Perron 家族（本仓库 `PerronFinal.lean` 的适配面）

`twin-primes` 台 `vaughan-perron-*` 全部 `proved: true`：

```
vaughan-perron-weighted-rectangle-error   ← 本仓库形式化的那一道
vaughan-perron-half-integer-bound
vaughan-singleton-square-kernel
vaughan-product-background-obstruction
vaughan-mobius-sampled-mean-identity
vaughan-full-row-energy-spike
vaughan-large-cells-matching-cover
vaughan-actual-short-term-budget
vaughan-rectangular-twist-uniform
vaughan-weighted-hit-tail
```

仍未证的 `vaughan-balanced-signed-hyperbola` / `vaughan-transition-signed-hyperbola`（各 800 分）
需要的正是本仓库 `PerronFinal.lean` 已交付的**与素数无关的那一半**（核的截断误差、求和/积分交换、
绝对值质量），剩下的是 Möbius/Vaughan 在固定频率上的节省——研究级。

## 7. 结论与触发条件

**本轮结论：三台合计 895 道可领题中，没有一道能在会话内形式化完成。**

后续唯一有胜率的触发条件（无需轮询，等 desk 自然推送）：

1. 出现**新编号的 `vaughan-perron-*`**（同族题仍在陆续新增）→ 把 `frozen_perron_task` 的命题换成新题原文，
   `exact PerronWindow.perron_rectangle_error` 通常直接成立，参数不同时只改常数；
2. 出现**纯特征投影/正交恒等式**（`imports: []`、无 `Real.log`、无 `LFunction`）→ 用
   `split/GoldbachToolkit.lean` 的 Möbius 分解直接拼装；
3. 出现**同命题不同编号**（本轮已证不存在的现象）——由 §2 的指纹检查自动排除。

---

*本文档的数据来自 `catalogue-status` 与一次性的 `tasks --full-statement`，所有数字可用
[`tools/screen.py`](tools/screen.py) 复现。原始 JSON（约 4.5 MB）不入库，按下列命令重新生成即可：*

```bash
# 三台目录清单
for p in goldbach erdos twin-primes; do
  python goldbach_cli.py catalogue-status --problem $p > data/cat-$p.json
done
# 各台一次任务列表（含完整命题）
python goldbach_cli.py tasks --problem goldbach    --limit 600 --full-statement > data/gb-open.json
python goldbach_cli.py tasks --problem erdos       --limit 600 --full-statement > data/erdos2.json
python goldbach_cli.py tasks --problem twin-primes --limit 40  --full-statement > data/tp2.json
# 复现本文全部数字（含 p647 穷举，默认上限 3e6）
python tools/screen.py --data data
```
