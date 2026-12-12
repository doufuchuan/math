# GRH → 结论 选题：`odd-moment-floor`

研究台题目：`L-goldbach-alpoge-li-liu-fixed-smooth-odd-moment-floor`（实时 402 分，track `li-liu-spectral`；旧缓存 59 分）。
租约分支：`goldbach/L-goldbach-alpoge-li-liu-fixed-smooth-odd-moment-floor/80ba2e2f`（repo `goldbach-r2`，已领取）。

## 为什么选这道

工作区全量扫描了 894 道任务，其中约 62 道是 "GRH → 结论" 形式：前提写成
`let GRH := …; GRH → 结论` 或 `localGRH N → 结论`。这类题的前提是**假设**，证明时
`intro hGRH` 即可合法拿到，**不需要证明 GRH 本身**。

> 澄清：`LeventRhZeroLine` / `GrhProgressionError` 等"已 Lean 验证 GRH"模块，命题都是
> `RiemannHypothesis → 某推论`，GRH 仍是假设，不是公理。

在这 62 道里，本题结论最"解析"：全是有限求和 + `Real.smoothTransition` 光滑权，
无积分、无穷级数、零点求和，分值也较低。它是 Alpöge / Li–Liu 谱方法链中的一环。

## 冻结命题

`localGRH N → P(N) ≤ diagonal(N) − 1/32`，其中
- `P(N) = (2/φ(N)) Σ_{χ 奇 mod N} ‖(1/√N) Σ_n Λ(n) χ(n) w(n)‖²`
- `diagonal(N) = (1/N) Σ_{n ≤ N, (n,N)=1} Λ(n)² w(n)²`
- `w` 支撑在 `[3/8,5/8]`，在 `[7/16,9/16]` 上等于 1。

## 已严格证明的部分

`OddMomentFloorPartial.lean` 证明了**无条件**弱化版：

    P(N) ≤ diagonal(N)

方法：import 研究台已验证的奇特征 Parseval 恒等式
`Conjectures.Goldbach.LiLiuOddCharacterProjection`（main 上 proved），它给出精确等式

    A(N) = diagonal(N) − P(N),   A(N) = (1/N) Σ Λ(n)Λ(N−n) w(n)w(N−n)

因 `Λ ≥ 0`（`ArithmeticFunction.vonMangoldt_nonneg`）且 `w ≥ 0`，得 `A(N) ≥ 0`，
故 `P ≤ diagonal`。文件在 Lean 4.37.0-rc2 + mathlib（env37 环境）编译通过，0 sorry / 0 axiom。

## 未解决的缺口（诚实记录）

冻结命题要的是严格缺口 `P ≤ diagonal − 1/32`。研究台 brief 明确给出等价拆分，链条中：

| 组件 | 状态 |
|---|---|
| `li-liu-odd-character-projection`（Parseval，D−P = 加法相关） | proved |
| `fixed-smooth-prime-zero-transfer`（P 与零点矩 C 的转移，|C−P| ≤ 1/32） | proved |
| `fixed-smooth-zero-moment-gap`（C ≤ D − 1/16） | **open** |
| 本题 `fixed-smooth-odd-moment-floor`（P ≤ D − 1/32） | **open（本租约）** |

唯一硬缺口是 `zero-moment-gap`：零点平方矩严格小于对角线 1/16，这是 Li–Liu 谱方法的
核心研究级定理，官方标注"原始命题尚无完整公开证明"。工作区中所有已验证的中央质量模块
（`CentralSecondMoment`、`CentralPositiveDensity` 等）都只是无条件粗界，给不出这个精确常数缺口。

**结论**：本题无法在现有工具下完成；部分结果 `P ≤ diagonal` 已落地，但没有提交
（提交需要类型逐字匹配 `P ≤ diagonal − 1/32`，不能谎称解决）。

## 后续：完整归约树测绘与条件化链（2026-12-12 续）

继续研究后把整棵拆分树递归展开到最底层（24+ 节点），见 **`REDUCTION_TREE.md`**（中英文）。
新发现：

- **每个开放节点都恰好留一个开放输入**，平台刻意逐层保留研究级缺口；不存在"所有输入已验证"
  因而可直接组合提交的开放题。
- 底层两道 `smooth-cutoff-near/far-zero-pairs` 已被平台 **CLOSED**，理由分别是"远零点对
  有符号和可能不满足 1/32 上界""依 Hengbote 数值质疑暂停领取"，且**尚无正式反证裁决**。
  对它们给出形式化反证会是被接受的有效提交。
- `smooth-real-negative-prime-tail` 已 proved（194 分，1372 行源码），说明尾项估计可形式化；
  非实特征版本 `smooth-nonreal-negative-prime-tail`（340 分）仍开放。

`GoldbachReductionChain.lean` 把整条链的**预算算术**形式化（18 个定理，0 缺口、
公理仅 `[propext, Classical.choice, Quot.sound]`）：配方预算 `a·r + a²/2 ≥ −r²/2`、
`r ≥ −1/8 ⇒ r² ≤ 1/64`、逐层分数恒等式，以及主定理 `reduction_chain`——
"所有零点侧开放叶子成立 ⇒ 冻结命题成立"。开放叶子全部是显式假设，绝非假定事实。
Lean 4.37.0-rc2 + mathlib 编译通过，`#print axioms` 已核验。

**仍未提交**：条件链与弱化版都不匹配冻结命题类型。

## 再续：194 分已证引理的方法解剖（同日）

继续攻最底层时，读了归约树中唯一的高分已证叶子
`alpoge-smooth-real-negative-prime-tail`（194 分，1372 行）的全部源码，判断其方法能否
推广到仍开放的 `smooth-nonreal-negative-prime-tail`（340 分）。结论是**结构性障碍**：

- 主引理 `SmoothTail.energy` 给出 1/1728（强于题目所需 1/512），但它的常数预算
  **完全来自 `real_count_double`：`2·|实奇特征| ≤ nroot N ≈ 2^ω(N)`**；
  逐点解析界 `|Re smoothPrime| ≤ (13/4)log N` 对所有大导子奇特征都成立，并非关键。
- 非实奇特征有 φ(N)/2 个；用同一逐点界得到的是 `((13/4)log N)²`（题设 N 下约 7700），
  而目标只有 15/512 ≈ 0.0293，相差五个数量级。**该方法不可能推广**，必须引入
  同一特征内零点相关 / 大筛型输入。

诊断已形式化为 6 个可编译定理（见 `TAIL_METHOD_ANALYSIS.md` 与
`GoldbachReductionChain.lean` 末节），公理仅 `[propext, Classical.choice, Quot.sound]`。

## 文件

- `LiLiuOddCharacterProjection.lean`：研究台 main 上已验证的 Parseval 证明（270 行）。
- `OddMomentFloorPartial.lean`：投影证明 + 本项目的 `odd_moment_le_diagonal` 定理，可独立编译。
- `GoldbachReductionChain.lean`：整条归约链的条件化预算算术 + 计数瓶颈诊断（18 定理，可独立编译）。
- `REDUCTION_TREE.md`：完整拆分树、预算恒等式、节点状态与诚实结论（中英文）。
- `TAIL_METHOD_ANALYSIS.md`：194 分已证实特征尾项引理的证明解剖，及"为何不能推广到非实特征"的精确障碍（中英文）。
