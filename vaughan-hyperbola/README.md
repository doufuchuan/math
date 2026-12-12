# Vaughan 平衡区带符号双曲和：初等层 + 归约（800 分题）

> 本期归档于 [`math`](../README.md) 仓库 · 2026-12 · 主题目录 `vaughan-hyperbola/`

**目标题**：`L-twin-primes-vaughan-balanced-signed-hyperbola`
（Goldbach 研究台 · `twin-primes` · 赛道 `09-almost-prime-twins` · 角色 `lemma` · **800 分** · 开放）

冻结命题（见 [`desk/frozen-statement.txt`](desk/frozen-statement.txt)）要求：对任意
$\varepsilon,A,c_0,C_0$，存在 $C$ 与 $N_0$，使得对 $N\ge N_0$、$2Q\le N^{1-\varepsilon}$、
任意满足 $(a_q,q)=1$、$|c_q|\le1$ 的权，有

$$\Bigl|\sum_{q\in(Q,2Q]}c_q\sum_{m\in(U,N]}\mu(m)\sum_{\substack{r\in(U,N/m]\\ \mathrm{cell}(m,r)}}\beta_U(r)\,K_q(a_q)(mr)\Bigr|
\ \le\ C\frac{N}{(\log N)^A},$$

其中 $U=\lfloor N^{\varepsilon/8}\rfloor$、$\beta_V(r)=\sum_{d\mid r,\ d>V}\Lambda(d)$、
$K_q(a)(n)=\mathbf 1_{n\equiv a\ (q)}-\mathbf 1_{(n,q)=1}/\varphi(q)$，
$\mathrm{cell}$ 由二进块 `left n = 2^{⌊log₂(n−1)⌋}` 的平衡条件给出。

## 本期交付：`VaughanHyperbola.lean`（231 行、24 个声明、**0 `sorry`**）

### 一、已完全形式化的部分（不需要任何素数分布输入）

| 引理 | 内容 |
|---|---|
| `one_div_totient_le_one` | $1/\varphi(q)\le1$（含 $\varphi(0)=0$ 的退化情形） |
| `K_le_one` / `abs_K_le_one` | **核的界**：$|K_q(a)(n)|\le1$ |
| `beta_nonneg` / `beta_le_log` / `beta_mono` | **截断 von Mangoldt 和**：$0\le\beta_V(r)\le\log r$，且关于 $V$ 单调（用 `ArithmeticFunction.vonMangoldt_sum`） |
| `left_pos` / `left_le_pred` / `left_le` / `left_one` | 二进块函数：`left n ≤ n−1`（$n\ge2$）、`left n ≤ n`（$n\ge1$）、`left 1 = 1` |
| `abs_moebius_real_le_one` | $|\mu(n)|\le1$ |
| `abs_rsum_le` / `abs_msum_le` | 逐层取绝对值：$r$-和 $\le$ 其 $\beta$-质量，$m$-和 $\le$ 其 $\beta$-质量 |
| **`hyperbolaSum_abs_le`** | **总绝对质量界**：$|S|\le\sum_q|c_q|\sum_m\sum_{r\in\mathrm{cell}}\beta_U(r)$ |
| `hyperbolaSum_le_of_mass` | 若总质量 $\le B$，则 $|S|\le B$ |
| `hyperbolaSum_abs_le_log` | 无条件粗界：$|S|\le\sum_q|c_q|\sum_m\sum_{r\in\mathrm{cell}}\log r$ |

### 二、归约定理（忠实保持冻结命题的量词结构）

```lean
theorem hyperbola_task_of_uniform_budget :
  ∀ ε A c₀ C₀, 0 < ε → ε < 1 → 0 < A → 0 < c₀ → c₀ < C₀ →
    (∃ C, 0 < C ∧ ∃ N₀, 4 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ Q > 0, 2Q ≤ N^(1−ε) →
      Σ_q Σ_m Σ_{r ∈ cell} β_U(r) ≤ C·N/(log N)^A) →
    ∃ C, 0 < C ∧ ∃ N₀, 4 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ Q > 0, 2Q ≤ N^(1−ε) →
      ∀ a c, (∀ q, (a q).Coprime q ∧ |c q| ≤ 1) →
        |hyperbolaSum Q U N c a (balCell N c₀ C₀)| ≤ C·N/(log N)^A
```

即：**整道题的全部解析内容，被压缩成一条“平衡格上的 $\beta$ 质量预算”**
$\sum_q\sum_m\sum_{r\in\mathrm{cell}}\beta_U(r)\le C\,N/(\log N)^A$。
`cell` 是参数，所以**过渡区那一题**（`vaughan-transition-signed-hyperbola`，
`cell = ¬bal ∧ ¬easy`）自动被同一条归约覆盖。

### 三、缺口有多大（定量）

无条件粗界给出

$$|S|\ \le\ \sum_q|c_q|\sum_m\sum_{r\in\mathrm{cell}}\log r\ \ll\ Q\cdot N\log N\cdot\log(N/U),$$

而目标是 $C\,N/(\log N)^A$。因此初等层离目标至少差一个因子

$$Q\cdot(\log N)^{A+2}\log(N/U)\ \gtrsim\ N^{1-\varepsilon}(\log N)^{A+2}.$$

**差额全部来自 $m$-方向**：$\mu(m)$ 与 $\beta_U(r)$ 在同一频率上的相消（带符号 Vaughan 权）。
这正是父题 `vaughan-perron-*` 与本题 brief 所说的“仍须对积分内同一频率的 Möbius 和给出节省”。

## 第二层（新增）：核的零均值与部分和界

这是 brief 里「Abel 求和把离对角总额压到 $O(Q\sum_h B_h)$」策略的**形式化根基**——全部无条件：

| 引理 | 内容 |
|---|---|
| `K_periodic` | 核是 $q$-周期的：$K_q(a)(n+q)=K_q(a)(n)$（$\gcd(n+q,q)=\gcd(n,q)$） |
| **`K_sum_range_eq_zero`** | **零均值**：$\sum_{n<q}K_q(a)(n)=0$——恰一个剩余类命中 $a$，恰 $\varphi(q)$ 个与 $q$ 互素 |
| `sum_range_shift_one` / `sum_range_rotate` | 一般引理：$q$-周期函数在**任意起点**的整周期上求和相同 |
| **`K_sum_full_period`** | $\sum_{n\in[s,s+q)}K_q(a)(n)=0$（任意 $s$） |
| `K_sum_blocks` | $t$ 个整周期之和为 0（归纳） |
| **`abs_K_sum_Ico_le`** | **部分和界**：$\bigl|\sum_{n\in[s,s+L)}K_q(a)(n)\bigr|\le q$——整除分块，$t=\lfloor L/q\rfloor$ 个整周期消掉，余项少于 $q$ 项各 $|K|\le1$ |

这一层的用途：把任意前缀和 $\bigl|\sum_{n\le y}K_q(a)(n)\bigr|$ 控制在 $\le q$，配合分部求和（Abel），
就能把 brief 中「离对角总额」化为 $O(Q\sum_h B_h)$ 形状的预算——这正是父题到本题所需的那一步。

## 第三层（新增）：离散 Abel 求和引擎

第二层的部分和界 + 分部求和，合成加权窗口估计——全部无条件、纯实数：

| 引理 | 内容 |
|---|---|
| `sum_range_sub_succ_telescope` / `sum_Ico_sub_succ_telescope` | 离散 telescoping：$\sum_{n\in[s,t)}(F(n)-F(n{+}1))=F(s)-F(t)$（$s\le t$，含退化窗口） |
| `sum_Ico_single` | 单点区间求和 |
| **`abel_identity`** | **离散 Abel 恒等式**：$\sum_{n\in[s,t)}g(n)f(n)=\bigl(\sum_{[s,t)}g\bigr)f(t)-\sum_{n\in[s,t)}\Bigl(\sum_{m\in[s,n]}g\Bigr)\bigl(f(n{+}1)-f(n)\bigr)$——权重全部转移到 $g$ 的部分和与 $f$ 的差分上 |
| **`abel_bound`** | **Abel 界**：若 $g$ 在窗口上的一切部分和 $\le B$，则 $\bigl|\sum g f\bigr|\le B\cdot\bigl(|f(t)|+\sum_{[s,t)}|f(n{+}1)-f(n)|\bigr)$（末项权 + 总变差） |
| **`abel_kernel_bound`** | 特化到 Ramanujan 核：$\bigl|\sum_{[s,t)}K_q(a)(n)f(n)\bigr|\le q\cdot\bigl(|f(t)|+\sum|\Delta f|\bigr)$——由 `abs_K_sum_Ico_le` 直接给出 $B=q$ |
| **`abel_kernel_sqrt_bound`** | 权 $f(n)=1/\sqrt{n+1}$：变差和恰好 telescopes（$\sum|\Delta f|=f(s)-f(t)$），得干净闭式 $\bigl|\sum_{[s,t)}K_q(a)(n)/\sqrt{n+1}\bigr|\le q/\sqrt{s+1}$ |

数学要点：`abel_identity` 的归纳证明在**退化窗口** $s=t+1$ 处需要单独处理（此时 $s\le t$ 不成立、
区间为空、恒等式两边皆为 0），主情形用 `Finset.sum_Ico_consecutive` 在端点 $t$ 拆和后 `ring` 收尾。
`abel_kernel_sqrt_bound` 之所以能从 Abel 界的 $(|f(t)|+\text{变差})$ 压成单项 $q/\sqrt{s+1}$，
是因为 $1/\sqrt{n+1}$ 单调递减、变差和 telescopes 到 $f(s)-f(t)$，与末项恰好相消。

**对缺口的意义**：窗口型和 $\sum_{r\in\text{cell}}\beta_U(r)\,K_q(a)(mr)$ 中 $\beta$ 是递增截断和、
粗糙；但 Abel 引擎说明**任何**有界变差的权重都只需付 $O(q)$——下一层把 $\beta$-质量预算
$B_h$（二进块）与核的部分和界拼接，即可把 brief 中的「离对角总额」压成 $O(Q\sum_h B_h)$。

## 第四层（新增）：核沿等差数列 + β 的除子展开

这是把 Abel 引擎接到 β-质量上的两块基石——全部无条件：

| 引理 | 内容 |
|---|---|
| `K_periodic_mul` | `K` 对加任意 `q` 的倍数不变（周期迭代） |
| **`K_progression_periodic`** | 沿等差数列 `n = m·d·j`，核以 `p = q/gcd(m·d,q)` 为周期 |
| **`K_progression_period_sum`** | **整周期和 = 𝟙[g∣a] − 𝟙[g=1]**，其中 `g = gcd(m·d,q)`——注意沿数列每周期恰命中一个剩余类、互素类恰 $arphi(q)$ 个，两者相减绝对值 ≤ 1（与 `m = 1` 时的零均值不同，这里沿 `m·d` 推进时周期和是 ±1/0 而非 0，但仍然有界！） |
| `K_progression_full_period` / `abs_K_progression_period_sum_le_one` | 任意起点整周期和相同；绝对值 ≤ 1 |
| `abs_sum_periodic_Ico_le` | 一般周期窗口界：$p$-周期、$\|g\|\le1$、周期和 $\|M\|\le1$ ⟹ $igl\|\sum_{[s,s+L)}gigr\|\le L/p + p$ |
| **`abs_K_progression_sum_Ico_le`** | 特化：核沿数列的窗口和 $\le L/p + p$ |
| **`abel_kernel_progression_bound`** | **Abel 沿数列**：$igl\|\sum_{[s,t)}K_q(a)(m d j)f(j)igr\|\le (	frac{L}{p}+p)\cdot(\|f(t)\|+	ext{变差})$ |
| **`beta_weighted_divisor_swap`** | **β 的除子展开**：$\sum_r eta_U(r) f(r) = \sum_{d>U}\Lambda(d)\sum_{r\in	ext{win},\,d\mid r}f(r)$——把 $eta$ 的除子结构和搬到求和次序外面 |

数学要点：`m = 1` 时核沿窗口零均值（第二层）；但沿 `m·d·j` 推进时，每周期恰有一个 `j` 命中 `a mod q`（若 `g ∣ a`）、且仅当 `g = 1` 时才有 $arphi(q)$ 个互素 `j`——两项相减得 `𝟙[g∣a] − 𝟙[g=1] ∈ {−1,0,1}`。于是窗口和的漂移被压到 `L/p + p`，其中漂移项 `L/p` 正是下一层 Möbius/Vaughan 相消要吃掉的部分。

**对缺口的意义**：`beta_weighted_divisor_swap` 把窗口型 $\sum_r eta_U(r)K_q(a)(mr)$ 变成
$\sum_{d>U}\Lambda(d)\sum_j K_q(a)(mdj)$，后者由 Abel 沿数列给出
$Oigl(\sum_d \Lambda(d)(L_d/p_d + p_d)igr)$——结构上与 brief 中「离对角总额化为
$O(Q\sum_h B_h)$ 预算」的形状已经对齐，剩下的是 $m$-方向 $\mu(m)$ 的相消与求和次序的最终交换。

## 第五层（新增）：β 加权核窗口界的完整拼接

把前四层全部接通，得到 brief 所需的 `O(Q·Σ_h B_h)` 形状预算（尚差 m-方向 μ 相消）：

| 引理 | 内容 |
|---|---|
| `le_mul_ceil_div` | ceil 上界：$a \le d\lceil a/d\rceil$（用 `Nat.div_le_iff_le_mul_add_pred`） |
| **`sum_filter_dvd_param`** | **窗口内 d 的倍数参数化**：$\sum_{r\in[s,t),\,d\mid r}f(r)=\sum_{j\in[\lceil s/d\rceil,\lceil t/d\rceil)}f(dj)$（Finset image 双射） |
| **`beta_inner_kernel_bound`** | **内层核界**：$\bigl|\sum_{r\in[s,t),\,d\mid r}K_q(a)(mr)\bigr|\le\lceil t/d\rceil-\lceil s/d\rceil$ 段落上的 `L/p+p` 窗口界，其中 $p=q/\gcd(md,q)$ |
| **`beta_kernel_window_bound`** | **总界**：$\bigl|\sum_{r\in[s,t)}\beta_U(r)K_q(a)(mr)\bigr|\le\sum_{U<d<t}\Lambda(d)\bigl(\frac{\lceil t/d\rceil-\lceil s/d\rceil}{p_d}+p_d\bigr)$ |

关键拼接链：$\beta$ 除子展开（第四层）→ 窗口 d-倍数参数化 → 等差数列核窗口界（第四层）。

**为什么这个形状对**：对每个大除子 $d>U$，$\beta_U$ 把权重 $\Lambda(d)$ 分散到该除子类；每个类内核沿 $mdj$ 以周期 $p_d=q/\gcd(md,q)$ 震荡，整周期漂移仅 ±1（第四层发现），于是窗口和 $\le L_d/p_d+p_d$。求和后正是 brief 的「离对角总额 $\to O(Q\sum_h B_h)$」的形状。剩下 m-方向 $\mu(m)$ 的相消与求和次序交换是最后一道关。

## 第六层（新增）：dyadic 结构 + 初等质量预算（诚实标注差距）

这一层把平衡 cell 的结构彻底初等化，并给出**无条件**的质量预算——但同时明确标注它与研究目标的差距（不谎称解决）。

| 引理 | 内容 |
|---|---|
| `pred_lt_two_mul_left` | $n-1 < 2\cdot\mathrm{left}(n)$（块上界，用 `Nat.log_lt_iff_lt_pow`） |
| `one_le_left` / `bal_lower_to_m` / `bal_upper_to_m` / `bal_upper_to_r` | dyadic 块与坐标的夹逼 |
| **`balCell_bounds`** | 平衡 cell $\Rightarrow c_0\sqrt N\le m,r\le 2C_0\sqrt N+1$（两个坐标都被钉在 $\sqrt N$ 量级） |
| `beta_le_log_of_le` / `sqrt_le_self_nat` | $\beta_U(r)\le\log N$（$r\le N$）；$\sqrt N\le N$ |
| `mass_per_m_bound` | 单个 m：$\sum_{U<r\le N/m}\beta_U(r)\le (N/m+1)\log N$ |
| **`elementary_mass_bound`** | **无条件初等界**：三重质量和 $\le Q\,(N-U+1)(N/U+1)\log N = O(Q\,N\log N)$（取 $U=N^{\varepsilon/8}$） |

**与研究目标的关系（重要，诚实声明）**：研究台题要求的质量预算是 $C\,N/(\log N)^A$。本层的初等界是 $O(Q\,N\log N)$，两者相差约 $\log^{A+1}$ 因子（及 $Q$ 的处理）。这个缺口**正是** Vaughan 双曲和恒等式要在 m-方向提供的相消——它需要真正的素数分布/双曲和输入，本仓库**不主张**已完成这一步。`hyperbola_task_of_uniform_budget` 仍是"若获得该预算则原不等式成立"的条件式归约，条件本身尚未证明。

## 第七层（新增）：Möbius–beta 卷积完全恒等式

这一层给出双曲和「补全」的解析核心，且**完全不需要素数分布输入**——只用到
Mathlib 中标准的 $\mu * \zeta = 1$。

| 引理 | 内容 |
|---|---|
| `lamTrunc` / `betaAF` | 把 $\Lambda_{>V}(n)=\mathbf 1_{V<n}\Lambda(n)$ 与 `beta V` 包装成算术函数 |
| **`betaAF_eq_lamTrunc_mul_zeta`** | $\beta_V=\Lambda_{>V}*\zeta$（截断 von Mangoldt 和 = 截断 von Mangoldt 的约数和卷积） |
| **`mu_mul_betaAF`** | **卷积完全恒等式**：$\mu * \beta_V=\Lambda_{>V}$，由 $\mu*\zeta=1$ 与结合/交换律直接推出 |
| **`completion_pointwise`** | **逐点补全**：$\sum_{m\mid n}\mu(m)\,\beta_V(n/m)=\mathbf 1_{V<n}\Lambda(n)$ |

**意义**：带符号权 $\mu(m)\beta_U(r)$ 在 $n=mr$ 的**全部**因子上补全后，恰好塌缩成 von
Mangoldt 函数。这正是双曲和方法的解析心脏：把平衡 cell 上的和写成「全卷积减去两个
「容易」区（$m$ 小 / $r$ 小）」时，主项就是 $\Lambda(n)$。本层把这一步在无素数输入的
前提下完全形式化，公理仅 $[propext, choice, Quot.sound]$。剩下的 $\Lambda$-和仍需
Siegel–Walfisz / Bombieri–Vinogradov 型素数分布输入——这是研究台题的真正难点，
本仓库**不主张**已完成。

## 第八层（新增）：Vaughan 型 Type-I/II 分解 + 素数分布边界

第七层的补全恒等式把解析核心压缩到 Λ-和。本层记录权本身的 Vaughan 分解，并**明确标注**剩余步骤的输入边界。

| 引理 | 内容 |
|---|---|
| `betaSmall` | 小除子部分 $\beta^{\le V}(r)=\sum_{d\mid r,\ d\le V}\Lambda(d)$ |
| **`beta_eq_log_sub_betaSmall`** | **Vaughan 分解**：$\beta_V(r)=\log r-\beta^{\le V}(r)$ |
| `betaSmall_nonneg` / `betaSmall_le_log` | $0\le\beta^{\le V}(r)\le\log r$ |
| `beta_add_betaSmall` | $\beta_V(r)+\beta^{\le V}(r)=\log r$ |

### 为什么这道题无法在当前 Mathlib 内闭合（重要）

本轮核查了 `Mathlib/NumberTheory` 的素数分布资源：

- **有**：定性 PNT（`WeakPNT.lean` 的 `tendsto_psi_div_atTop`）、**固定模数**的算术级数 PNT（`tendsto_sum_log_prime_modEq_div_atTop`）、Dirichlet 定理；
- **没有**：Siegel–Walfisz、Bombieri–Vinogradov、**Elliott–Halberstam**，也没有任何对 $q$ 一致、带显式 $N/(\log N)^A$ 误差的估计。

而冻结命题允许 $2Q\le N^{1-\varepsilon}$（$q$ 大到接近 $N$），要求 $\forall A$ 的 $C\,N/(\log N)^A$ 节省——这正是 **Elliott–Halberstam** 型命题（Vaughan 加权版本）的强度。EH 是著名未解决猜想，即使在 GRH 下也只到 $q\le N^{1/2}\log^B$。因此：

**本仓库不主张、也不可能用现有 Mathlib 输入完成该题的完整证明。** 交付的是 8 层无条件形式化结构 + 精确到 EH 的缺口定位。这是对研究台题状态的诚实记录，而非证明主张。

## 第九层（新增）：互补补全恒等式 + 双曲区边界项恒零

把第七、八层合并，得到一对精确的互补恒等式，并据此证明：**在双曲区上，小除子修正项经 μ-补全后恰好为零**。

| 引理 | 内容 |
|---|---|
| `betaSmallAF` / `lamTruncLe` | 小除子部分与小端截断 Λ_{≤V} 的算术函数包装 |
| `betaSmallAF_eq_log_sub_betaAF` | β^{≤V} = log − β_V（逐点） |
| **`mu_mul_betaSmallAF`** | **互补补全**：μ * β^{≤V} = Λ_{≤V}，由 μ*log=Λ（Mathlib `moebius_mul_log_eq_vonMangoldt`）与第七层 μ*β_V=Λ_{>V} 相减得到 |
| `completion_pointwise_small` | 逐点：Σ_{m|n} μ(m) β^{≤V}(n/m) = 1_{n≤V}·Λ(n) |
| **`mu_betaSmall_hyperbola_vanish`** | **双曲区边界项恒零**：若 V≤U² 且 U<m、U<r，则 Σ_{d|mr} μ(d) β^{≤V}(mr/d) = 0 |

### 意义

把第七、九层合起来看，在双曲区 n=mr（m,r>U，V≤U²）上：

- μ*β_V = Λ_{>V}(n) = Λ(n)（因 n>V），
- μ*β^{≤V}(n) = Λ_{≤V}(n) = 0（本层）。

即**在整个双曲区，von Mangoldt 权重完全由「大端」β_V 承载，小端修正项贡献恒为零**。这正是 Vaughan 双曲方法里"边界项消失"的精确代数版本，完全无条件、公理仅 [propext, choice, Quot.sound]。它把对称双曲和的主项精确定位为 Λ_{>V}，把剩余的全部困难隔离到 Λ-和的一致分布（Elliott–Halberstam 层），而不是分散在边界修正上。

## 与 `perron-truncation/` 的关系

[`../perron-truncation/`](../perron-truncation/) 交付的是**与素数无关的核层**
（截断 Perron 积分的 $O(1/T)$ 误差、求和/积分交换、绝对值质量）。
本期交付的是**同一台同族题的下一层**：把带符号双曲和的估计归约成一条纯质量预算。
两者合起来，正好覆盖 brief 里“平衡区与过渡区仍须对积分内同一频率的 Möbius 和给出节省”
中除 Möbius/Vaughan 之外的全部结构。

## 第十层（新增）：把 Elliott–Halberstam 作为显式假设引入，EH ⇒ 冻结命题

按用户选定的路线 1，把 **Elliott–Halberstam（EH）猜想形式化为一个显式的命题参数**
（`EHHyperbola : Prop`），并证明它**严格蕴含**冻结命题。这里 EH 不是 `axiom` 也不是
`sorry`：主定理形如 `eh_implies_frozen : EHHyperbola → 冻结命题`，公理仍只有
`[propext, choice, Quot.sound]`。

### 逻辑结构（非循环）

记单模计数
$T(q,a)=\sum_{m\in(U,N]}\mu(m)\sum_{r\in\mathrm{cell}(m),\beta_U(r)K_q(a)(mr)}$。

- **EH 假设**（独立剩余类形式）：对任意 $a_q$（满足 $(a_q,q)=1$），
  $\sum_{q\in(Q,2Q]}|T(q,a_q)|\le C\,N/(\log N)^A$ —— 这是**先取绝对值再求和**。
- **冻结命题**左端是 $\bigl|\sum_{q}c_q\,T(q,a_q)\bigr|$，绝对值在**整个 $q$-和之外**。

由三角不等式与 $|c_q|\le1$：

$$|S|=\Bigl|\sum_q c_q T_q\Bigr|\le\sum_q|c_q|\,|T_q|\le\sum_q|T_q|\le \frac{CN}{(\log N)^A}.$$

因此 EH 假设（绝对值在求和号内）**强于**冻结命题（绝对值在求和号外），蕴含是严格且
初等的——不需要任何素数分布输入来完成这一步。

### 新增声明

| 声明 | 内容 |
|---|---|
| `T` | 单模计数 $T(q,a)$，逐字匹配冻结命题内层 |
| `hyperbolaSum_eq_sum_T` | `hyperbolaSum = Σ_q c_q · T(q,a_q)`（`rfl`） |
| `EHHyperbola` | **EH 假设**：$\sum_q|T(q,a_q)|\le C N/(\log N)^A$，作为 `Prop` 参数 |
| `hyperbolaSum_le_EHsum` | 三角不等式归约：`|S| ≤ Σ_q |T(q,a_q)|` |
| **`eh_implies_frozen`** | **主定理**：`EHHyperbola → 冻结命题`，完整量词结构逐字匹配 `desk/frozen-statement.txt` |

详见 [`EH_IMPLIES.md`](EH_IMPLIES.md)。**这是条件性结果**：依赖 EH 假设；EH 本身仍是
公开未解猜想（见 `OBSTRUCTION.md`）。本目录**没有**向研究台提交任何证明。

## 验证

见 [`VERIFY.md`](VERIFY.md)。要点：

```
'VaughanHyperbola.hyperbola_task_of_uniform_budget' depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_abs_le'            depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.completion_pointwise'          depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.beta_eq_log_sub_betaSmall'     depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.mu_betaSmall_hyperbola_vanish'  depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.eh_implies_frozen'            depends on axioms: [propext, choice, Quot.sound]
```

**1501 行、82 个声明、`0` 处 `sorry`**、0 编译错误（更新于本仓库同一期，含第二至十层）。

## 状态与声明

- 该题**仍未证**（台方状态 open）；本目录**没有提交任何证明**，也未向台方仓库推送分支或创建 PR。
- 本期第十层交付的是**条件性证明**：EH ⇒ 冻结命题。EH 假设以显式 `Prop` 参数给出，
  **未作为公理引入**；它本身是公开未解猜想，故本结果不是对研究台题的无条件解决。
- 第九层及以前交付“已证的结构层 + 精确的缺口描述”，是下一步攻关的起点。
