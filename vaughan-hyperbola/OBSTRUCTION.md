# Why `L-twin-primes-vaughan-balanced-signed-hyperbola` cannot be closed with current tools

**Status (2026-12-12): the frozen statement is an Elliott–Halberstam-strength
statement in disguise. It is not provable from Mathlib, and proving it outright
would resolve a conjecture open since 1968. This repository does NOT claim a proof.**

---

## 1. The frozen statement, unpacked

Write `K(q,a,n) = 1[n ≡ a (mod q)] − 1[(n,q)=1]/φ(q)`.
The frozen proposition asks: for all `ε,A,c₀,C₀` with `0<ε<1, 0<A, 0<c₀<C₀`,
there exist `C,N₀` such that for all `N≥N₀`, all `Q` with `2Q ≤ N^(1−ε)`, and
**all** functions `a : ℕ→ℕ`, `c : ℕ→ℝ` satisfying
`(a q,q)=1 ∧ |c q| ≤ 1` on `q ∈ (Q,2Q]`,

```
| Σ_{q∈(Q,2Q]} c(q) · T(q, a(q)) |  ≤  C · N / (log N)^A,

where  T(q,a) = Σ_{m,r balanced(m,r), mr≤N} μ(m) β_U(r) · K(q,a,mr),
       β_U(r) = Σ_{d|r, d>U} Λ(d),   U = ⌊N^(ε/8)⌋₊,
       balanced(m,r) ⇔ left(m), left(r) ∈ [c₀√N, C₀√N].
```

## 2. Why the quantifiers make this the FULL max-form EH

Because the functions `a` and `c` are quantified **universally and independently
for each modulus**, we may take, for a given modulus `q`:

- `a(q)` = the residue class maximizing `|T(q,·)|`;
- `c(q)` = `sign(T(q,a(q)))` (allowed since `|c q| ≤ 1`).

Then the left side becomes `Σ_{q∈(Q,2Q]} |T(q,a(q))|` with the worst class
chosen at every modulus. Hence the frozen statement is **at least** as strong as

```
Σ_{q∈(Q,2Q]} max_{(a,q)=1} |T(q,a)|  ≤  C · N/(log N)^A    for Q up to N^(1−ε).
```

This is precisely the "unrestricted maximum" form of Elliott–Halberstam, except
with the von Mangoldt weight `Λ` replaced by the hyperbolic weight
`w(n) = Σ_{m|n, m,r balanced} μ(m) β_U(n/m)`.

## 3. The weight is a hyperbolic truncation of Λ, not a savior

Layer 7 of `VaughanHyperbola.lean` proves the exact identity

```
μ * β_U = Λ_{>U}    (pointwise: Σ_{m|n} μ(m) β_U(n/m) = 1[U<n] Λ(n)).
```

So the global convolution **is** von Mangoldt. The balanced restriction keeps
only those divisor pairs `(m,n/m)` with both sides in `[c₀√N, C₀√N]`, i.e. a
hyperbolic band around `n ≈ N`. That restriction changes the weight but does not
remove the difficulty: after expanding `T(q,a)`, one still has to control, at
every modulus `q ≤ N^(1−ε)` and for its worst residue class, the deviation of a
positive multiple of a Λ-type weight from its expected value. That is exactly
the EFH distribution problem, now in its hyperbolic/signed form — which is the
form appearing in sieve applications to twin primes.

**No cancellation is thrown away by the signed structure**: on the contrary,
the arbitrary signs `c(q)` force the worst-case (absolute) value at each modulus.

## 4. Known mathematics (literature check, 2026-12-12)

| form | best unconditional modulus range | source |
|---|---|---|
| unrestricted max over `(a,q)=1` (this task's form) | `q ≤ x^(1/2) (log x)^(-B)` — Bombieri–Vinogradov (1965) | BV |
| same, but conjecture | `q ≤ x^(1−ε)` — Elliott–Halberstam (1968) | EH, open |
| fixed residue class `a` | almost all `q ~ x^(1/2+δ)`, up to `x^(11/21)` | Maynard 2025, Mem. AMS 1542 |
| triply-well-factorable weights | `x^(5/8−o(1))` | Pascadi 2025, arXiv:2505.00653 |
| unrestricted max under GRH | still only `q ≤ x^(1/2) (log x)^(-B)` on average | GRH |

Maynard (*Primes in arithmetic progressions to large moduli II*, arXiv:2006.07088)
states verbatim: *"we do not know how to establish (1.1) with the summation
extended to `q ≤ x^(1/2+δ)` for any fixed `δ>0`"*. Terence Tao's
`optimizationproblems` constant page (`C_66`) records `1/2 ≤ C_66 ≤ 1` — the
level of distribution is not known to exceed 1/2 in the unrestricted max form.

The gap between the task (`1−ε`) and the best known unrestricted result (`1/2`)
is the entire Elliott–Halberstam conjecture. Even the strongest *weighted*
results (5/8) are far short, and do not apply because this task forces an
unrestricted maximum over residue classes.

## 5. What this repository actually establishes

Nine unconditional layers of `VaughanHyperbola.lean` (1424 lines, 77 declarations,
0 `sorry`, axioms only `[propext, choice, Quot.sound]`), culminating in:

- exact completion `μ * β_U = Λ_{>U}` (Layer 7);
- Vaughan split `β_U = log − β^{≤U}` (Layer 8);
- complementary completion `μ * β^{≤U} = Λ_{≤U}` and the **hyperbola boundary
  cancellation** `Σ_{d|mr} μ(d) β^{≤U}(mr/d) = 0` whenever `m,r>U, U²≥U` (Layer 9);
- the reduction `hyperbola_task_of_uniform_budget`: a uniform *mass budget*
  implies the frozen statement (Layer 1).

The remaining mass budget is `O(Q · N · log N)` by elementary means
(`elementary_mass_bound`), while the target needs `O(N / log^A N)` — a gap of
about `Q · log^{A+1} N`. Closing it is exactly the EFH problem; no amount of
further algebraic layering in Lean can substitute for the missing analytic input.

## 6. Consequence

Proving the frozen statement unconditionally is **not a feasible task**: it is
equivalent in difficulty to a 58-year-old open conjecture. We therefore do not
submit it, and we record this obstruction so future work is not wasted on it.
The productive options are (a) assume EH/GRH as a hypothesis and formalize the
conditional implication, or (b) work on tasks whose statements are within reach
of current formalizations.

---

## 7. Update 2026-12-12: GRH has now been Lean-verified — this does NOT change the obstruction

**New fact.** On 2026-11-20 Levent Alpöge (with Claude) released a Lean proof of RH and
Dirichlet GRH (~17.4M lines, 175,187 modules, Mathlib v4.33.1). On 2026-11-21 the Lean FRO
and Mathlib Initiative jointly certified it; five core theorems
(`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
`LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) depend only on
`[propext, Classical.choice, Quot.sound]`, with 0 `sorry`/`axiom`, and were checked by
Lean's kernel plus independent kernels (nanoda, con-leche, con-ron, lean4lean). The site now
allows importing `ResearchSupport.GRH` to use these five theorems (confirmed in the CLI:
`_GRH_IMPORT_RE` in `leck_preflight.py`, dedicated GRH resource quota in `submissions.py`).

**Why this still does not prove the frozen statement.** GRH controls *each modulus*
separately. Under GRH, for a single modulus `q`,

    ψ(x;q,a) = x/φ(q) + O(x^(1/2) (log x)^2).

Summing this term-by-term over `q ∈ (Q,2Q]` gives

    Σ_q max_a |ψ(x;q,a) − x/φ(q)| ≪ Q · x^(1/2) (log x)^2,

which is `≪ x/(log x)^A` only when `Q ≲ x^(1/2) (log x)^(−A−2)` — exactly the
Bombieri–Vinogradov ceiling. The frozen task requires `Q` up to `N^(1−ε)` and an
*unrestricted max* over residue classes with arbitrary per-modulus signs. GRH gives no
cancellation *between* moduli (it is a statement about individual L-functions; the
absolute values plus the large-sieve `Q²` barrier remain). Kedlaya's MIT 18.785 notes
state verbatim: *"EH ... is not known to follow from GRH ... Even [the weak version with
Q = x^(1/2+ε)] does not follow from GRH."*

So even granting the five verified GRH theorems, the frozen statement's
`Q ≤ N^(1−ε)` range is unreachable. The gap is structural, not a matter of formalization
effort. The only route that GRH unlocks is the *new* conditional tasks whose frozen
statements are themselves phrased as `GRH → conclusion` (the `alpoge-route-*` family),
where the five verified theorems discharge the premise and only the conclusion remains —
a genuinely different proposition from this one.

**Submission mechanics (unchanged).** A conditional theorem `EH → frozen` or `GRH → frozen`
still cannot be submitted to *this* task: `leck match` requires the proved theorem's type to
equal the bare frozen statement, and GRH is not among the task's allowed imports
(`imports: None`). The site's GRH channel applies only to tasks explicitly whitelisted for it.

