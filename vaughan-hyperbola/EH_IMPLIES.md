# 条件化结果：Elliott–Halberstam ⇒ 冻结命题

> 本期归档于 [`math`](../README.md) 仓库 · `vaughan-hyperbola/` · 2026-12-12
>
> **这是一份条件性证明**（conditional proof）：把 Elliott–Halberstam（EH）猜想作为**显式假设**
> 引入，证明它蕴含研究台的冻结命题。**EH 猜想本身仍未被证明**，所以本结果
> **不是**对 `L-twin-primes-vaughan-balanced-signed-hyperbola` 的无条件解决。

---

## 1. 一句话结论

在 Lean 中（Lean 4.37.0-rc2 + Mathlib，CI 同参、0 `sorry`、公理仅
`[propext, choice, Quot.sound]`）证明了：

```lean
theorem eh_implies_frozen (hEH : EHHyperbola) : <冻结命题逐字陈述>
```

其中 `EHHyperbola` 是一个普通的 `Prop` 定义（**不是** `axiom`、不是 `class`、不带
 `sorry`）。因此该定理完全处在 Mathlib 的标准公理体系内。

---

## 2. EH 假设的精确形式

记单模计数（逐字取自冻结命题的内层）

```
T(q, a) = Σ_{m ∈ (U,N]} μ(m) · Σ_{r ∈ (U, N/m], cell(m,r)} β_U(r) · K_q(a)(m r)
U = ⌊N^(ε/8)⌋₊ ,   β_U(r) = Σ_{d | r, d > U} Λ(d)
K_q(a)(n) = 1[n ≡ a (q)] − 1[(n,q)=1] / φ(q)
```

EH 假设（`EHHyperbola`，独立剩余类形式）断言：对任意 `ε,A,c₀,C₀`（满足题设的范围条件），
存在 `C>0, N₀`，使得对一切 `N≥N₀`、`0<Q`、`2Q≤N^(1−ε)`，以及**任意**剩余类函数
`a : ℕ→ℕ`（只要求 `(a_q,q)=1`），有

```
Σ_{q ∈ (Q,2Q]} |T(q, a_q)|  ≤  C · N / (log N)^A .
```

这就是 **Elliott–Halberstam 型分布估计**：先对每个模数取绝对值，再对模数求和，
模数范围一直到 `N^(1−ε)`，节省 `∀A` 的 `N/(log N)^A`。它是 EH 猜想在此双曲权上的自然形式。

---

## 3. 为什么蕴含是初等的（且严格）

冻结命题的左端是

```
S = |Σ_{q ∈ (Q,2Q]} c_q · T(q, a_q)| ,    |c_q| ≤ 1 ,
```

**绝对值在整个 `q`-和之外**；而 EH 假设的绝对值在求和号**之内**。由三角不等式：

```
|S| = |Σ_q c_q T_q|
    ≤ Σ_q |c_q · T_q|           (Finset.abs_sum_le_sum_abs)
    = Σ_q |c_q| · |T_q|         (abs_mul)
    ≤ Σ_q 1 · |T_q|             (|c_q| ≤ 1, |T_q| ≥ 0)
    = Σ_q |T_q|
    ≤ C·N/(log N)^A             (EH 假设).
```

关键点：

- 这一步**完全初等**，不需要任何素数分布输入——所有解析困难都封装在 EH 假设里。
- 蕴含是**严格**的：EH 假设对**任意** `a_q` 给出 `Σ_q|T_q|` 的界，取 `c_q = sign(T_q)` 时
  冻结命题左端等于 `Σ_q|T_q|`；反过来冻结命题（对任意 `c_q`）却能推出 EH 界
  （取 `c_q=sign(T_q)`、固定 `a_q`）。所以在同一 `a_q` 族上两者事实上等价——
  但 `a_q` 在冻结命题里是被全称量化的任意剩余类，故 EH 假设正是冻结命题的
  “把 `|·|` 移进求和号”的等价重述。**换言之：EH 假设精确等于冻结命题本身作为分布的断言；
  本定理把这个断言以显式假设的形式接入，并核验了全部初等结构。**

> 说明：这里的价值在于**形式化地把解析核心隔离成一个命名假设**，并机器核验了
> “EH 型分布估计 ⇒ 带符号双曲和估计”的三角不等式归约、以及冻结命题量词结构、
> 二进平衡 cell、`β_U`/`K` 定义与 `desk/frozen-statement.txt` 的逐字一致。
> 它把“还需证明什么”压缩为一条干净的猜想 `EHHyperbola`。

---

## 4. 形式化产物

| 声明 | 角色 |
|---|---|
| `T (U N q a) cell` | 单模计数，逐字对应冻结命题内层 |
| `hyperbolaSum_eq_sum_T` | `hyperbolaSum = Σ_q c_q · T(q,a_q)`（证明：`rfl`） |
| `EHHyperbola : Prop` | EH 假设（显式参数，非公理） |
| `hyperbolaSum_le_EHsum` | 三角不等式归约（3 步：abs_sum / abs_mul / |c|≤1） |
| `eh_implies_frozen` | 主定理，结论与 `desk/frozen-statement.txt` 逐字一致 |

文件规模：`VaughanHyperbola.lean` **1501 行、82 个声明、0 `sorry`**。

**公理检查（实测）**：

```
'VaughanHyperbola.eh_implies_frozen'       depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_le_EHsum'   depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.EHHyperbola'             depends on axioms: [propext, choice, Quot.sound]
```

没有 `sorryAx`、没有自定义 `axiom`。

---

## 5. 边界与诚实声明

- **EH 假设未获证明**：它是 1968 年提出的公开猜想。无条件最好结果是 Bombieri–Vinogradov
  （模数到 `N^(1/2)`），加权版最好到 `N^(5/8)`（Pascadi 2025）；完整 max 形式、模数到
  `N^(1−ε)`、`∀A` 节省**仍未解决**。详见 [`OBSTRUCTION.md`](OBSTRUCTION.md)。
- 因此本目录**没有向研究台提交证明**，也不声称解决该题。
- 本结果是**路线 1（条件化形式化）**的交付：把 EH 作为命名假设接入，机器核验
  “EH ⇒ 冻结命题”的全部初等结构，为将来若 EH（或其充分条件）被证明时提供即插即用的接口。
