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
```

预期输出：

```
'VaughanHyperbola.hyperbola_task_of_uniform_budget' depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.hyperbolaSum_abs_le'            depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.abs_K_sum_Ico_le'               depends on axioms: [propext, choice, Quot.sound]
'VaughanHyperbola.K_sum_full_period'              depends on axioms: [propext, choice, Quot.sound]
```

## 规模

```bash
wc -l VaughanHyperbola.lean          # 373
grep -c "sorry" VaughanHyperbola.lean # 0
grep -cE "^(theorem|lemma|noncomputable def|def) " VaughanHyperbola.lean  # 31
```

## 用到的 Mathlib 事实（便于日后复查）

| 事实 | 名称 |
|---|---|
| $\sum_{d\mid n}\Lambda(d)=\log n$ | `ArithmeticFunction.vonMangoldt_sum` |
| $\Lambda(n)\ge0$ | `ArithmeticFunction.vonMangoldt_nonneg` |
| $\mu(n)\in\{-1,0,1\}$ | `ArithmeticFunction.moebius_eq_or` |
| $b^{\lfloor\log_b x\rfloor}\le x$ | `Nat.pow_log_le_self` |
| $|\sum f|\le\sum|f|$ | `Finset.abs_sum_le_sum_abs` |
| 子集上的非负函数求和单调 | `Finset.sum_le_sum_of_subset_of_nonneg` |

## 与台方冻结命题的对应

`hyperbola_task_of_uniform_budget` 的结论与冻结命题使用同一个求和对象 `hyperbolaSum`
（定义见文件），其中 `U`、`left`、`bal`/`cell` 的取值与冻结命题逐字一致
（`⌊(N : ℝ) ^ (ε / 8)⌋₊`、`2 ^ Nat.log 2 (n - 1)`、`balOf`）。
归约定理的前件是**质量预算**，不是命题本身——因此本文件不构成对该题的证明，
只构成“除 Möbius/Vaughan 相消外全部结构已核验”的可复核记录。
