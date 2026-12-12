# Reduction tree / 归约树
### `L-goldbach-alpoge-li-liu-fixed-smooth-odd-moment-floor`

Surveys performed 2026-12-12 against the live desk API (`/api/v1/tasks/<id>`).
Points are live values; older local caches still show 37–119 because the desk
raised the payouts. `imports = []` and `depends_on = []` for every node below:
the splits are documented only in the Chinese/English `brief` fields.

调研基于研究台实时 API（2026-12-12）。分数为实时值；旧本地缓存仍是 37–119，
因为平台已上调悬赏。以下每个节点的 `imports` 与 `depends_on` 均为空，拆分关系
只记录在 `brief` 的中英文字段里。

---

## 1. Frozen target / 冻结命题

`localGRH N → P(N) ≤ D(N) − 1/32`, with `N ≥ 625001627654`, `N` even.
`P` = odd Dirichlet character second moment; `D` = prime-side diagonal
`(1/N)·Σ_{n≤N, (n,N)=1} Λ(n)² w(n/N)²`; `w` = fixed `smoothTransition` window
on `[3/8, 5/8]`.

**Key mechanism / 关键机制**: `localGRH N` is an *antecedent inside the frozen
statement*, so `intro hGRH` obtains it for free. No proof of GRH is needed.
The already-verified `LeventRhZeroLine` / `GrhProgressionError` family are
themselves `GRH → corollary` theorems; GRH is not an available axiom.
`localGRH N` 是命题自带前件，`intro` 即可取用，无需证明 GRH。

## 2. The tree / 拆分树

```
odd-moment-floor            OPEN 402   P ≤ D − 1/32
├── li-liu-odd-character-projection      PROVED   1  (Parseval: A = D − P)
├── prime-zero-transfer              PROVED  12  (converges ∧ |C−P| ≤ 1/32)
└── zero-moment-gap             OPEN 400   C ≤ D − 1/16
    ├── noncentral-gap          OPEN 397   C* ≤ D − 1/8
    │   ├── height-cutoff-gap   OPEN 380   Clow ≤ D − 5/32
    │   │   ├── cutoff-near-zero-pairs   CLOSED 327  near ≤ D − 3/16
    │   │   └── cutoff-far-zero-pairs    CLOSED 249  far ≤ 1/32
    │   └── high-zero-tail      PROVED  10  difference ≤ 1/32
    └── central-correction      OPEN 397   correction ≤ 1/16
        ├── center-real-formula PROVED   7  (exact real-part transfer)
        └── rank-prime-bound    OPEN 395   −R/2 − 1/32 ≤ M
            ├── small-odd-center-nonvanishing  PROVED 13
            └── large-conductor-rank  OPEN 393  −1/32 ≤ F
                └── negative-prime-tail  OPEN 389  T ≤ 1/32
                    ├── smooth-real-negative-prime-tail    PROVED 194  ≤ 1/512
                    └── smooth-nonreal-negative-prime-tail OPEN   340  ≤ 15/512
```

Supporting proved lemmas outside the tree (1–13 pts): `mellin-decay-seminorm`,
`odd-center-real-tail`, `odd-center-series-identity`, `odd-center-paired-enclosure`,
`odd-center-real-table32-pos`, `mellin-fourth-decay`, `zero-fourth-tail`,
`odd-center-complex-table64-pos`, `odd-center-finite-table64-pos`,
`pointwise-high-tail`, `odd-center-real-tail`. One refuted node:
`odd-center-finite-table64` (formal refutations are an accepted submission type).

## 3. Budget arithmetic / 预算算术

Every synthesis is exact rational arithmetic (formalised and compiled in
`GoldbachReductionChain.lean`, 18 theorems, no gaps, whitelisted axioms only):

| Step / 步骤 | Identity / 恒等式 |
|---|---|
| near+far → height cutoff | `D − 3/16 + 1/32 = D − 5/32` |
| + high zero tail → noncentral | `D − 5/32 + 1/32 = D − 1/8` |
| + central correction → zero moment | `D − 1/8 + 1/16 = D − 1/16` |
| + prime-zero transfer → frozen | `\|C−P\| ≤ 1/32 ⇒ P ≤ C + 1/32 ≤ (D − 1/16) + 1/32 = D − 1/32` |
| real+nonreal tail | `1/512 + 15/512 = 16/512 = 1/32` |
| rank assembly | `a·r + a²/2 ≥ −r²/2`; `r ≥ −1/8 ⇒ r² ≤ 1/64`; loss `1/64 + T/2 ≤ 1/32` |

The core pointwise inequality is the completing-square budget
`a·r + a²/2 ≥ −r²/2`, proved by `nlinarith [sq_nonneg (a+r)]`.
核心逐项不等式是配方预算 `a·r + a²/2 ≥ −r²/2`。

## 4. Honest status / 诚实结论

* **Every open node has at least one open input.** The desk deliberately keeps
  one research-level gap at each level; there is no open task whose listed
  inputs are all proved. No free combinational submission exists.
  **每个开放节点都恰好留一个开放输入**，平台刻意逐层保留研究级缺口，不存在
  "所有输入已验证"的可白捡组合题。
* The two `cutoff-*-pairs` nodes are **CLOSED with public doubts**:
  - `far-zero-pairs`: "严格间距大于 1 的远零点对有符号和可能不满足 1/32 上界…
    尚无正式反证裁决" (the far-pair signed sum may fail the 1/32 bound; no
    formal refutation ruling yet).
  - `near-zero-pairs`: "依 Hengbote 的数值质疑暂停领取… 尚未给出满足题设的
    严格反例" (paused on numerical challenge; no strict counterexample yet).
  So even the decomposition itself is under review — a formal **refutation**
  of either closed node would be an accepted, valuable submission.
  拆分方案本身正在被复核；对这两道 closed 题给出形式化反证会是有效提交。
* Proved leaves are heavyweight Lean files (345–1372 lines) importing the
  desk's own `GmSmoothedExplicitFormula`, `GmDirichletZeroCount`,
  `MellinDecaySeminorm`, … They live on GitHub `main` and are importable by
  whitelisted tasks, but our `env37` mathlib checkout does not carry those
  modules, so direct reuse here is limited to the interfaces documented above.
* **Not submitted.** Verification requires the theorem type to match the frozen
  statement literally. We proved the unconditional weakening `P ≤ D`
  (`OddMomentFloorPartial.lean`) and the full conditional reduction chain
  (`GoldbachReductionChain.lean`), neither of which matches the frozen type.
  **未提交**：验证要求定理类型逐字匹配冻结命题；弱化版与条件链均不匹配。

## 5. Where the remaining mathematics sits / 剩余数学难点

The only true bottlenecks are the open leaves, all marked by the desk as
"研究级 / 原始命题尚未获得完整公开证明". The most self-contained ones are
`smooth-nonreal-negative-prime-tail` (340 pts, a weighted squared tail for
non-real odd characters), `large-conductor-rank` (393) and the two zero-pair
estimates. All require effective same-character zero correlations or
log-derivative bounds uniform in the single modulus `N` — exactly the tools
Li–Liu §8 / Alpöge's unpublished proof is expected to supply.

真正的瓶颈全在开放叶子，都需要"同一特征内零点相关 / 对数导数在单一模数上
一致有效"的估计，即 Li–Liu §8 与 Alpöge 未公开证明预计提供的工具。
