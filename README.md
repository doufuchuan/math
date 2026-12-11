# math

**形式化数学与开放问题研究记录 / Formalized mathematics & open-problem research notes**

一个仓库装全部成果：**每期一个主题目录**，不再为单个证明另建仓库。
Root README 只做索引；与具体成果无关的临时脚本不入库。

---

## 索引

| 期 | 主题目录 | 内容 | Lean 状态 | 备注 |
|---|---|---|---|---|
| 2026-12 | [`vaughan-hyperbola/`](vaughan-hyperbola/) | Vaughan 平衡区带符号双曲和（800 分题）的初等层与归约：核界、截断 von Mangoldt 界、二进块、绝对质量界，并把整题压缩成一条“平衡格 β 质量预算” | `VaughanHyperbola.lean`：231 行、24 个声明、**0 `sorry`** | 题目仍 open；**未提交证明**，仅交付已证结构层与定量缺口 |
| 2026-12 | [`perron-truncation/`](perron-truncation/) | 加权 Perron 矩形截断误差的完整形式化，常数 $C=12$（Goldbach 研究台 `twin-primes` 问题 `L-twin-primes-vaughan-perron-weighted-rectangle-error`） | `PerronFinal.lean`：1777 行、78 条定理 + 5 个定义、**0 `sorry`**、仅依赖三条标准公理 | 台方已由他人先证；本仓库为**独立形式化**，不主张优先权。附中英双语论文与开放题筛查报告 |

---

## 目录约定

```
<主题目录>/
  README.md            该期总览（问题出处、结论、验证方式）
  PAPER.zh.md          中文全文
  PAPER.en.md          English full text
  PAPER.md             双语索引页（摘要 + 元数据）
  *.lean               主交付物（自包含，import Mathlib）
  split/               同一证明的分层拆分版（便于阅读/复用）
  desk/                台方冻结命题与题面原文（可审计）
  VERIFY.md            复现步骤（含公理检查）
  lean-toolchain       锁定的 Lean 版本
  lakefile.toml        锁定的 Mathlib commit
  SCREENING.md         该期的开放题筛查记录（如有）
  tools/               复现脚本（如有）
```

## 新增一期（3 步）

1. 建目录 `<主题>/`，把上面那套文件放进去（`lean-toolchain` / `lakefile.toml` 标明该期使用的工具链）；
2. 在 `<主题>/README.md` 顶部写一行回链：`> 本期归档于 math 仓库 · <年月> · 主题目录 <主题>/`；
3. 在本表加一行。

## 通用约定

- **Lean 版本随期锁定**：不同期可能用不同 `lean-toolchain` / Mathlib commit，务必按各期 `VERIFY.md` 复现。
- **可核验优先**：每个主文件必须 `#print axioms` 干净（不含 `sorryAx`、不含自定义公理），并在 `VERIFY.md` 写明预期输出。
- **合规声明**：涉及公开研究台的成果，均未向台方仓库推送分支或创建 PR；台方状态与优先权以台方记录为准，本仓库只发布独立形式化。

## 各期速览

### 2026-12 · Vaughan 平衡区双曲和（初等层 + 归约）

把 800 分题 `L-twin-primes-vaughan-balanced-signed-hyperbola` 的全部解析内容压缩成一条
“平衡格上的 $\beta$ 质量预算”：$\sum_q\sum_m\sum_{r\in\mathrm{cell}}\beta_U(r)\le C\,N/(\log N)^A$。
核界 $|K|\le1$、截断 von Mangoldt 界 $\beta_V(r)\le\log r$、二进块界、逐层取绝对值全部已核验；
缺口为因子 $N^{1-\varepsilon}(\log N)^{A+2}$，来自 $m$-方向的 Möbius/Vaughan 相消。
详见 [`vaughan-hyperbola/README.md`](vaughan-hyperbola/README.md)。

### 2026-12 · Perron 截断误差（常数 $C=12$）

$$\Bigl\|\sum_{\substack{b\in B\\ b_1b_2\le N}}a_b-\frac{1}{2\pi}\int_{-T}^{T}\sum_{b\in B}a_b\,\frac{X^{s_b}}{s_b}\,dt\Bigr\|\le 12\,\frac{N}{T}\sum_{b\in B}|a_b|$$

关键手法：极点留在矩形内部，用整函数 `dslope (fun z => exp (z*a)) 0` 吸收可去奇点，于是
$\oint e^{az}/z\,dz=0+2\pi i$，**无需 Dirichlet 积分** $\int \sin x/x=\pi/2$；绕数由四个 $\arctan$ 配对给出**精确** $2\pi$，不需要任何极限论证。

详见 [`perron-truncation/README.md`](perron-truncation/README.md)。
