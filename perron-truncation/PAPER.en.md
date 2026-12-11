# A Formal Proof of the Weighted Perron Rectangle Error with the Explicit Constant $C = 12$

*（中文版: [`PAPER.zh.md`](PAPER.zh.md)；索引页: [`PAPER.md`](PAPER.md)）*

---

## Abstract

We present a complete, `sorry`-free formalization in Lean 4 / Mathlib of the **truncated Perron formula error at a single frequency**, together with its summation over a finite family of complex weights, giving the weighted rectangle error with the **explicit constant $C = 12$**.

The proposition is taken verbatim from the Goldbach open-proof research desk (`movan.tech/goldbach`), twin-primes desk (slug `twin-primes`), problem
**`L-twin-primes-vaughan-perron-weighted-rectangle-error`** (track `09-almost-prime-twins`, role `lemma`, 4 points).

The key device is to **avoid the Dirichlet integral** entirely. Instead of shrinking the contour onto the pole — which would require $\int_0^\infty \sin x/x = \pi/2$, absent from Mathlib — we keep the pole *inside* the rectangle and absorb the removable singularity with the entire function
$\mathrm{dslope}(\exp(\cdot a), 0)(z) = (e^{az}-1)/z$. Then
$$\oint_{\partial R}\frac{e^{az}}{z}\,dz=\underbrace{\oint_{\partial R}G_a(z)\,dz}_{=\,0}+\underbrace{\oint_{\partial R}\frac{dz}{z}}_{=\,2\pi i}.$$
The winding number is obtained as an **exact identity**, not a limit: the four arctangents on the vertical edges pair off via $\arctan u+\arctan(1/u)=\pi/2$ and sum to $\pi$ exactly.

Size: a single self-contained file, **1777 lines, 78 theorems, 5 definitions, 0 `sorry`, 0 custom axioms**; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Provenance: desk, link, problem number

| Item | Value |
|---|---|
| Programme | Goldbach open-proof research desk (Perron formula / Vaughan identity / almost-prime twins) |
| Entry point | <https://www.movan.tech/goldbach/> (Chinese guide: `join-zh.txt`) |
| Desk slug | `twin-primes` |
| **Problem number** | **`L-twin-primes-vaughan-perron-weighted-rectangle-error`** |
| Track / role / points | `09-almost-prime-twins` / `lemma` / **4 points** |
| Dependencies | none (`depends_on = []`, `takes_cuts = false`) |
| Desk status | `catalogue-status` reports **`proved: true`** |

**On priority.** The desk problem was solved by a different submission while we were finishing this formalization. We therefore **claim no priority, no points and no "first accepted" record**. What is published here is an *independent* formalization of the same frozen proposition, whose purpose is to make the "truncated Perron + weighted summation" layer reusable: it is the immediate prerequisite of the sibling tasks `vaughan-perron-half-integer-bound`, `vaughan-singleton-square-kernel`, `vaughan-balanced-signed-hyperbola`, `vaughan-transition-signed-hyperbola`, and of every desk problem of the shape $\bigl|\sum a_b-\frac{1}{2\pi}\int\sum a_b K_b\bigr|\le C\,W/T$.

The frozen statement is stored verbatim in [`desk/frozen-statement.txt`](desk/frozen-statement.txt) and is reproduced character-for-character as `frozen_perron_task` at the end of the Lean file.

---

## 2. Mathematical background

### 2.1 Perron's formula

For $Y>0$ and $\sigma>0$,
$$\frac{1}{2\pi i}\int_{\sigma-i\infty}^{\sigma+i\infty}\frac{Y^{s}}{s}\,ds=\begin{cases}1,& Y>1,\\[2pt] 0,& Y<1.\end{cases}$$

Writing $s=\sigma+it$ and $a=\log Y$, the kernel is $e^{(\sigma+it)a}/(\sigma+it)$, and the truncated object of the problem is
$$K_T(a,\sigma):=\frac{1}{2\pi}\int_{-T}^{T}\frac{e^{(\sigma+it)a}}{\sigma+it}\,dt .$$

The classical truncation estimate is
$$\bigl|K_T(a,\sigma)-\mathbf 1_{Y>1}\bigr|\ \lesssim\ \frac{1}{T\min(\sigma,|a|)} ,$$
with the worst case at $a\to0$, i.e. $Y\to1$. This is exactly why the problem takes the **half-integer** $X=N+\tfrac12$: for integer $b$ the quantity $a=\log(X/b)$ cannot be close to zero, so $\min(\sigma,|a|)\gtrsim 1/N$.

### 2.2 From a pointwise bound to the weighted error

Let $B$ be the integer lattice points of $(M,2M]\times(R,2R]$ and $a_b\in\mathbb C$ arbitrary weights. The claim is
$$\Bigl\|\sum_{\substack{b\in B\\ b_1b_2\le N}}a_b-\frac{1}{2\pi}\int_{-T}^{T}\sum_{b\in B}a_b\,\frac{X^{s_b}}{s_b}\,dt\Bigr\|\le C\,\frac{N}{T}\sum_{b\in B}|a_b| .$$

Only two inputs are needed: a **pointwise** bound $|K_T-\mathbf 1|\le CN/T$ (one branch for $b_1b_2\le N$, one for $b_1b_2>N$), and the **interchange of the finite sum with the integral** (legitimate because the kernel is continuous on a vertical line with $\sigma>0$).

---

## 3. Main theorem

### 3.1 The frozen statement (verbatim Lean)

```lean
theorem frozen_perron_task : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M*R ≤ N →
    ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ,
    let B := (Finset.Ioc M (2*M)).product (Finset.Ioc R (2*R))
    let X : ℝ := (N : ℝ)+1/2
    let σ : ℝ := 1/Real.log (N : ℝ)
    let kernel := fun (t : ℝ) (b : ℕ × ℕ) =>
      let s := (σ : ℂ)+Complex.I*(t : ℂ)
      Complex.exp (s*(Real.log (X/((b.1*b.2 : ℕ) : ℝ)) : ℂ))/s
    ‖(∑ b ∈ B.filter (fun b => b.1*b.2 ≤ N), a b.1 b.2) -
      (1/(2*(Real.pi : ℂ)))*(∫ t in -T..T, ∑ b ∈ B, a b.1 b.2 * kernel t b)‖ ≤
      C*(N : ℝ)/T*(∑ b ∈ B, ‖a b.1 b.2‖)) := by
  exact PerronWindow.perron_rectangle_error
```

### 3.2 Working form

```lean
theorem perron_rectangle_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M * R ≤ N →
      ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ, … := …
```

with $C=12$. The single-frequency core is

```lean
theorem perron_one_near (a σ T : ℝ) (ha : 0 < a) (hσ : 0 < σ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ‖1 − (1/(2π)) * ∫_{-T}^{T} pK a (σ + i t) dt‖ < (1/(2π)) * (2·(e^{σa}/a)/T + ε)
```

and its dual `perron_zero_near` for $a<0$ (contour pushed right, error $2e^{\sigma a}/((-a)T)+\varepsilon$).

---

## 4. Proof architecture

Write $R=[-\sigma_1,\sigma]\times[-T,T]$, $pK(a,z)=e^{za}/z$, and $G_a(z)=\mathrm{dslope}(\exp(\cdot a),0)(z)$.

| Stage | Content | Representative lemmas |
|---|---|---|
| 0 | Arithmetic layer: comparing $X/b$ with $1$, two-sided $\log$ bounds, lower bound for $\sigma$ | `one_lt_X_div_iff`, `log_lower_of_le`, `log_upper_of_le`, `min_sigma_log_lower` |
| 1 | Cauchy–Goursat on the rectangle ($\varepsilon>0$ version, away from the pole) | `contour_boundary_zero`, `contour_vertical_rearrange` |
| 2 | Entire extension: $G_a$ entire, $e^{az}/z=G_a(z)+1/z$ | `pG_differentiable`, `exp_div_eq_pG_add`, `contour_pG_zero` |
| 3 | Winding number: primitive $\arctan$ of $\int dy/(u^2+y^2)$, four edges assembled | `integral_one_div_sq_add_sq`, `integral_inv_vertical`, `winding_rect` |
| 4 | The winding number is **exactly** $2\pi$ (no limit) | `winding_sum_eq_pi` |
| 5 | Horizontal and left vertical edge decay | `horizontal_decay`, `left_edge_bound_two` |
| 6 | Single-frequency error $O(1/T)$ | `perron_R_bound`, `perron_R_near`, `perron_one_near` |
| 7 | $a<0$ branch: shift right (rectangle misses the origin), far edge $e^{Ra}/R\to0$ | `bdry_exp_div_shift`, `perron_zero_R_bound`, `perron_zero_near` |
| 8 | Constant $C=12$; sum/integral interchange; triangle inequality | `const_bound`, `zero_branch_const`, `perron_pointwise_bound`, `integral_finset_kernel_gen`, `perron_rectangle_error` |

### 4.1 Why the Dirichlet integral is bypassed

Shrinking the contour onto the pole ($\varepsilon\to0^+$) is the textbook route, but besides the half-residue $\pi$ one needs $\int_0^\infty\sin(ax)/x\,dx=\pi/2$ to produce $2\pi$. **Mathlib has no Dirichlet integral** (it also has no `Real.integral_exp`; we supplied `integral_exp_interval` from the fundamental theorem of calculus). We therefore **cross the pole** instead:

$$G_a(z)=\frac{e^{az}-1}{z}\ (z\ne0),\qquad G_a(0)=a .$$

`dslope` *is* the "removable singularity already filled in" function, so entire-ness costs three lines:

```lean
rw [← differentiableOn_univ]
rw [pG, Complex.differentiableOn_dslope (s := Set.univ) (c := 0) univ_mem]
intro w _; fun_prop
```

No Riemann removable-singularity theorem in its elaborate form is needed.

### 4.2 The winding number is exact

$$\oint_{\partial R}\frac{dz}{z}=i\Bigl(\arctan\frac{\sigma}{T}+\arctan\frac{\sigma_1}{T}+\arctan\frac{T}{\sigma}+\arctan\frac{T}{\sigma_1}\Bigr).$$

By $\arctan u+\arctan(1/u)=\pi/2$ for $u>0$, the pairs $\{\sigma/T,\,T/\sigma\}$ and $\{\sigma_1/T,\,T/\sigma_1\}$ contribute $\pi/2$ each, so the sum is **exactly** $\pi$ and
$$\oint_{\partial R}\frac{dz}{z}=2\pi i\quad\text{(an identity, not a limit)}.$$

This matters for formalization: all convergence arguments for $T\to\infty$ and $\sigma_1\to\infty$ disappear. The limit $\sigma_1\to\infty$ survives only where it kills the left edge $O(e^{-\sigma_1a}/\sigma_1)$ in the per-frequency bound.

### 4.3 Margins produced by the half-integer kernel

For integer $b$ and $X=N+\tfrac12$, $a=\log(X/b)$ satisfies

* $b\le N$: $X/b-1\ge\frac{1}{2b}\ge\frac{1}{2N}$, hence $a\ge\frac{1}{2N+2}$;
* $b\ge N+1$: $1-X/b\ge\frac{1}{2b}$, hence $a\le-\frac{1}{2N+2}$.

Both branches give $1/|a|\le 2N+2$, of the same order as $\sigma=1/\log N$ — this is what makes the $\sigma$- and $N/T$-factors in the statement line up.

---

## 5. Fixing the constant $C = 12$

The single-frequency error is $\frac{1}{2\pi}\bigl(\frac{2e^{\sigma a}}{|a|T}+\varepsilon\bigr)$; take $\varepsilon=N/T$.

| Branch | $e^{\sigma a}$ | $1/\lvert a\rvert$ | Numerator bound | After dividing by $2\pi\ge 6$ |
|---|---|---|---|---|
| $b_1b_2\le N$ ($a>0$) | $\le e^2\le 9$ | $\le 2N+2$ | $2\cdot 9(2N+2)+N=37N+36$ | $\le(37N+36)/(6T)\le 12N/T$ |
| $b_1b_2>N$ ($a<0$) | $\le 1$ | $\le 2N+2$ | $2(2N+2)+N=5N+4$ | $\le(5N+4)/(6T)\le 12N/T$ |

Since $N\ge3$, both $37N+36\le 72N\le 24\pi N$ and $5N+4\le 72N$ hold (using $\pi>3$, i.e. `Real.pi_gt_three`). So $C=12$ suffices; the sharp constant along this route is about $4.4$, but we optimize for *explicitness*, not sharpness.

---

## 6. Formalization notes (things that bite)

1. **`Complex.ofReal_div` is a `simp` lemma.** It pushes $\uparrow(\sigma/(\sigma^2+y^2))$ into $\uparrow\sigma/\uparrow(\sigma^2+y^2)$, after which `.re` never reduces. Cure: a *curated* `simp only` list that never contains `Complex.ofReal_div`, plus a hand-written $\uparrow\sigma^2+\uparrow y^2=\uparrow(\sigma^2+y^2)$.
2. **Never fight $i^2=-1$ with `field_simp` over $\mathbb C$**: it produces $i^3$ terms that `ring` cannot close. The horizontal-edge identity $1/(x-iT)-1/(x+iT)=2iT/(x^2+T^2)$ is proved correctly by **reusing** the already-established real/imaginary decomposition of $1/(\sigma+iy)$ at $T$ and $-T$; the difference is then pure cast algebra.
3. **`div_le_iff₀` and `le_div_iff₀` are not interchangeable**: the first clears a division on the *left*, the second on the *right* (we hit this four times).
4. **`Tendsto.add` is right-associative** while the goal's $a+b+c+d$ parses left-associatively; the mismatch is reported as a bare "type mismatch".
5. **Split large goals into small theorems.** Putting "apply the lemma verbatim" and "algebraic reshaping" in one `theorem` triggers a `whnf` loop; raising `maxHeartbeats` to $8\times10^6$ does not help, splitting does. This discipline was the single most effective performance measure in the file.
6. **A parameter that only needs $\ne0$ can be fed a negative value**: the "boundary integral vanishes on $[\sigma,R]$" lemma is obtained from `bdry_exp_div` with $\sigma_1=-\sigma$, which removes an entire re-derivation of the four edges.

---

## 7. Verification and reproducibility

```bash
# Lean 4.37.0-rc2 + Mathlib 42016187e892c1851de2e03ed93829650f33b101
lake exe cache get          # or pre-build Mathlib
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 PerronFinal.lean
```

* Size: **1777 lines**, 78 `lemma`/`theorem` + 5 `def` (83 declarations), **0 `sorry`**, 0 custom `axiom`.
* Axiom check:

```
'frozen_perron_task' depends on axioms: [propext, Classical.choice, Quot.sound]
'PerronWindow.perron_rectangle_error' depends on axioms: [propext, Classical.choice, Quot.sound]
```

i.e. no `sorryAx`, nothing beyond Lean's three standard axioms.

* The committed blob (LF line endings) was re-checked after pushing: 0 errors.

---

## 8. Relation to other desk problems

This task is the **per-term kernel estimate** of the Vaughan/Perron family; its own brief says: "the half-integer kernel has been estimated for each $k$; interchange the integral and the finite sum inside the rectangle and take the triangle inequality, so that the truncation error is pinned to the total absolute mass of the true coefficients". It produces no prime-distribution input itself, but the downstream

* `L-twin-primes-vaughan-balanced-signed-hyperbola` (balanced region, 800 points),
* `L-twin-primes-vaughan-transition-signed-hyperbola` (transition region, 800 points)

both need "savings for the Möbius sum at a fixed frequency, with signed Vaughan weights, inside the integral". `PerronFinal.lean` formalizes **the prime-free half** of that job — kernel truncation, sum/integral interchange, absolute mass — so only the Möbius/Vaughan part remains there.

The same contour / winding-number / truncation machinery also serves every Goldbach-desk problem of the shape $\bigl|\sum a_b-\frac{1}{2\pi}\int\sum a_b K_b\bigr|\le C\,W/T$.

---

## 9. File inventory

| File | Content |
|---|---|
| `PerronFinal.lean` | **Main deliverable**: all lemmas + the frozen theorem `frozen_perron_task` (1777 lines, 83 declarations, self-contained, only `import Mathlib`) |
| `split/PerronWindow.lean` | Arithmetic layer ($X/b$ comparison, $\log$ bounds, pointwise → weighted reduction) |
| `split/PerronContour.lean` | Complex-analytic layer (contour, winding number, $pG$, truncation error) |
| `split/PerronMerged.lean` | Merge of the two above (without the frozen theorem) |
| `split/GoldbachToolkit.lean` | Primitive characters → divisor Möbius decomposition (used elsewhere) |
| `split/NineHarmonicWindow.lean` | Central-window splitting and mass reduction (used elsewhere) |
| `PAPER.zh.md` / `PAPER.en.md` / `PAPER.md` | Chinese full text / English full text / bilingual index |
| `desk/frozen-statement.txt` | Frozen statement as published by the desk |
| `desk/brief.txt` | Desk brief (zh/en) |

---

## 10. References

1. O. Perron, *Die Lehre von den Kettenbrüchen*, Teubner, 1913 (Perron's formula).
2. E. C. Titchmarsh, *The Theory of Functions*, 2nd ed., Oxford, 1939 (contour integrals, explicit formula for $\zeta$).
3. R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge, 1997 (Vaughan's identity, Type I/II sums).
4. L. Schoenfeld, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$ II*, Math. Comp. 30 (1976) (the explicit-bound tradition).
5. The Mathlib Community, *Mathlib4*, <https://github.com/leanprover-community/mathlib4> (`dslope`, `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`, `intervalIntegral.*`).
6. Goldbach open-proof research desk, <https://www.movan.tech/goldbach/>, problem `L-twin-primes-vaughan-perron-weighted-rectangle-error`.
