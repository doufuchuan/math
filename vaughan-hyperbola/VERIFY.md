# 验证与复现（vaughan-hyperbola）

## 环境

| 项 | 值 |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc2`（与 `../perron-truncation/lean-toolchain` 相同） |
| Mathlib | `42016187e892c1851de2e03ed93829650f33b101`（`../perron-truncation/lakefile.toml`） |
| 依赖 | 仅 `import Mathlib`；无跨期 import |

## 单文件检查（与 CI 同参数）

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 VaughanHyperbola.lean
```

预期：无 `error`。

## 公理检查

在文件末尾追加：

```lean
#print axioms VaughanHyperbola.hyperbola_task_of_uniform_budget
#print axioms VaughanHyperbola.hyperbolaSum_abs_le
#print axioms VaughanHyperbola.abel_kernel_sqrt_bound
#print axioms VaughanHyperbola.abel_kernel_bound
#print axioms VaughanHyperbola.abel_identity
#print axioms VaughanHyperbola.abel_kernel_progression_bound
#print axioms VaughanHyperbola.beta_weighted_divisor_swap
#print axioms VaughanHyperbola.beta_kernel_window_bound
#print axioms VaughanHyperbola.beta_inner_kernel_bound
#print axioms VaughanHyperbola.sum_filter_dvd_param
#print axioms VaughanHyperbola.elementary_mass_bound
#print axioms VaughanHyperbola.balCell_bounds
#print axioms VaughanHyperbola.betaAF_eq_lamTrunc_mul_zeta
#print axioms VaughanHyperbola.mu_mul_betaAF
#print axioms VaughanHyperbola.completion_pointwise
#print axioms VaughanHyperbola.beta_eq_log_sub_betaSmall
#print axioms VaughanHyperbola.mu_mul_betaSmallAF
#print axioms VaughanHyperbola.mu_betaSmall_hyperbola_vanish
#print axioms VaughanHyperbola.hyperbolaSum_eq_sum_T
#print axioms VaughanHyperbola.hyperbolaSum_le_EHsum
#print axioms VaughanHyperbola.eh_implies_frozen
```

预期输出（2026-12-12 实测）：

```
'VaughanHyperbola.hyperbola_task_of_uniform_budget' depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_abs_le'              depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.abel_kernel_sqrt_bound'           depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.abel_kernel_bound'                depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.abel_identity'                    depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.abs_K_sum_Ico_le'                 depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.K_sum_full_period'                depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.mu_mul_betaAF'                    depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.completion_pointwise'             depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.beta_eq_log_sub_betaSmall'        depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.mu_mul_betaSmallAF'              depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.mu_betaSmall_hyperbola_vanish'   depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_eq_sum_T'        depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_le_EHsum'        depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.eh_implies_frozen'            depends on axioms: [propext, choice, Quot.sound]
```

## 规模

```bash
wc -l VaughanHyperbola.lean          # 1501
grep -c "sorry" VaughanHyperbola.lean # 0
grep -cE "^(theorem|lemma|noncomputable def|def) " VaughanHyperbola.lean  # 82
```

## 用到的 Mathlib 事实（便于日后复查）

| 事实 | 名称 |
|---|---|
| $\sum_{d\mid n}\Lambda(d)=\log n$ | `ArithmeticFunction.vonMangoldt_sum` |
| $\Lambda(n)\ge0$ | `ArithmeticFunction.vonMangoldt_nonneg` |
| $\mu(n)\in\{-1,0,1\}$ | `ArithmeticFunction.moebius_eq_or` |
| $b^{\lfloor\log_b x\rfloor}\le x$ | `Nat.pow_log_le_self` |
| $|\sum f|\le\sum|f|$ | `Finset.abs_sum_le_sum_abs` |
| $\sqrt a\le\sqrt b$（$a\le b$） | `Real.sqrt_le_sqrt` |
| $1/b\le1/a$（$a\le b$, $0<b$） | `one_div_le_one_div_of_le` |
| $\mu*\zeta=1$ | `ArithmeticFunction.coe_moebius_mul_coe_zeta` |
| $(f*\zeta)(x)=\sum_{i\mid x}f(i)$ | `ArithmeticFunction.coe_mul_zeta_apply` |
| 约数反对角求和换元 | `Nat.sum_divisorsAntidiagonal` |
| $|a b|=|a|\,|b|$ | `abs_mul` |
| $|a\le b|\leftrightarrow a\le b\wedge -a\le b$ | `abs_le` |
| 乘右侧非负因子保序 | `mul_le_mul_of_nonneg_right` |
| $b\cdot\sum f=\sum b f$ | `Finset.mul_sum` |
| $Ico$ 拆段求和 | `Finset.sum_Ico_consecutive` |
| $a\cdot(1/b)=a/b$ | `mul_one_div` |
| 子集上的非负函数求和单调 | `Finset.sum_le_sum_of_subset_of_nonneg` |

## 与台方冻结命题的对应

`hyperbola_task_of_uniform_budget` 的结论与冻结命题使用同一个求和对象 `hyperbolaSum`
（定义见文件），其中 `U`、`left`、`bal`/`cell` 的取值与冻结命题逐字一致
（`⌊(N : ℝ) ^ (ε / 8)⌋₊`、`2 ^ Nat.log 2 (n - 1)`、`balOf`）。
第十层的 `eh_implies_frozen` 结论与冻结命题**逐字相同**（`simpa` 展开 `beta/K/balCell/balOf/left`
后对齐），前件是显式假设 `EHHyperbola`——因此它是**条件性证明**（EH ⇒ 命题），不是无条件证明。
此前 `hyperbola_task_of_uniform_budget` 的前件是质量预算，同样不是命题本身。
EH 假设未以 `axiom` 引入：所有定理的公理仍只有 `[propext, choice, Quot.sound]`。
