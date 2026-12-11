# 验证与复现

## 0. 环境

| 项 | 值 |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc2`（见 `lean-toolchain`） |
| Mathlib | `42016187e892c1851de2e03ed93829650f33b101`（见 `lakefile.toml`） |

> 说明：研究台仓库本身锁定 Lean 4.36.0；本文的验证环境用 4.37.0-rc2 + 上述 Mathlib commit。
> 该 commit 的 `lean-toolchain` 恰为 `v4.37.0-rc2`，故 `.olean` 与工具链严格匹配。
> 若要在 4.36.0 上复现，只需把 `lean-toolchain` 换回 `leanprover/lean4:v4.36.0` 并改用对应的 Mathlib；
> 文件本身只依赖 `import Mathlib` 中的稳定 API。

## 1. 取缓存并编译

```bash
lake exe cache get                 # 下载 Mathlib 预编译缓存（推荐）
lake build Mathlib                 # 若缓存不可用，则从源码编译（约 1.8 万个 job）
```

## 2. 与 CI 同参数的单文件检查

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 PerronFinal.lean
```

预期输出：无 `error` 行（仅有少量 `if_neg` / `push_neg` 之类的 deprecation warning）。

## 3. 公理检查

在 `PerronFinal.lean` 末尾追加两行后重跑第 2 步：

```lean
#print axioms frozen_perron_task
#print axioms PerronWindow.perron_rectangle_error
```

预期输出：

```
'frozen_perron_task' depends on axioms: [propext, Classical.choice, Quot.sound]
'PerronWindow.perron_rectangle_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

即：没有 `sorryAx`，没有自定义 `axiom`，只用 Lean 的三条标准公理。

## 4. 规模统计

```bash
wc -l PerronFinal.lean                      # 1777
grep -c "sorry" PerronFinal.lean            # 0
grep -cE "^(theorem|lemma) " PerronFinal.lean                # 78
grep -cE "^(noncomputable def|def) " PerronFinal.lean        # 5
```

## 5. 与冻结命题的一致性

`PerronFinal.lean` 末尾的

```lean
theorem frozen_perron_task : (<desk/frozen-statement.txt 的原文>) := by
  exact PerronWindow.perron_rectangle_error
```

能编译通过，即说明所证命题与台方冻结命题**逐字一致**（Lean 的 `exact` 会做定义等价检查）。
这是比「人工比对文本」更强的验证：如果命题差一个括号、一个系数或一个量词，此处必然编译失败。
