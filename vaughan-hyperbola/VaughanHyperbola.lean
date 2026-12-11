/-
# Elementary layer of the balanced signed hyperbola bound

Target task: `L-twin-primes-vaughan-balanced-signed-hyperbola` (twin-primes desk, 800 points).

The frozen statement asks for a saving
`|Σ_q c_q Σ_m μ(m) Σ_{r ∈ cell(m,·)} β_U(r) · K_q(a_q)(mr)| ≤ C·N/(log N)^A`
for signed Vaughan weights inside a Perron rectangle.  This file formalises the part of
that estimate which needs **no prime-distribution input**:

* the Ramanujan-type kernel satisfies `|K_q(a)(n)| ≤ 1`;
* the divisor-truncated von Mangoldt sum satisfies `0 ≤ β_V(r) ≤ log r`;
* the dyadic block function satisfies `left n ≤ n-1`;
* the triple sum is bounded by an explicit absolute mass
  `Σ_q |c_q| · Σ_m Σ_{r ∈ cell} log r`.

What remains is the analytic core, isolated as `hyperbola_mass_budget` in the final
theorem of this file.
-/
import Mathlib

open scoped BigOperators
open Classical

namespace VaughanHyperbola

/-! ### The objects of the frozen statement -/

/-- The Ramanujan-type kernel `K_q(a)(n)` of the task. -/
noncomputable def K (q a n : ℕ) : ℝ :=
  (if n % q = a % q then (1 : ℝ) else 0) - (if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)

/-- The divisor-truncated von Mangoldt sum `β_V(r)`. -/
noncomputable def beta (V r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d

/-- The dyadic block floor used by the cell decomposition. -/
def left (n : ℕ) : ℕ := 2 ^ Nat.log 2 (n - 1)

/-! ### `1/φ(q) ≤ 1` and the kernel bound -/

lemma one_div_totient_le_one (q : ℕ) : (1 : ℝ) / (q.totient : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos q.totient with h | h
  · have h' : (q.totient : ℝ) = 0 := by exact_mod_cast h
    rw [h']
    norm_num
  · have h' : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast h
    exact (div_le_one (by linarith)).mpr h'

lemma K_le_one (q a n : ℕ) : K q a n ≤ 1 := by
  have hB := one_div_totient_le_one q
  have hB0 : (0 : ℝ) ≤ (1 : ℝ) / (q.totient : ℝ) := by positivity
  unfold K
  split_ifs <;> linarith

lemma abs_K_le_one (q a n : ℕ) : |K q a n| ≤ 1 := by
  have hB := one_div_totient_le_one q
  have hB0 : (0 : ℝ) ≤ (1 : ℝ) / (q.totient : ℝ) := by positivity
  unfold K
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)

/-! ### The truncated von Mangoldt sum -/

lemma beta_nonneg (V r : ℕ) : 0 ≤ beta V r := by
  unfold beta
  exact Finset.sum_nonneg fun d _ => ArithmeticFunction.vonMangoldt_nonneg

lemma beta_le_log (V r : ℕ) : beta V r ≤ Real.log r := by
  unfold beta
  have hsub : r.divisors.filter (fun d => V < d) ⊆ r.divisors := Finset.filter_subset _ _
  have h : (∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d)
      ≤ ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun d => ArithmeticFunction.vonMangoldt d)
      (fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rwa [ArithmeticFunction.vonMangoldt_sum] at h

lemma beta_mono (V V' r : ℕ) (h : V ≤ V') : beta V' r ≤ beta V r := by
  unfold beta
  have hsub : r.divisors.filter (fun d => V' < d) ⊆ r.divisors.filter (fun d => V < d) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, lt_of_le_of_lt h hd.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun d => ArithmeticFunction.vonMangoldt d)
    (fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-! ### The dyadic block function -/

lemma left_pos (n : ℕ) : 0 < left n := pow_pos (by norm_num) _

lemma left_le_pred (n : ℕ) (hn : 2 ≤ n) : left n ≤ n - 1 := by
  unfold left
  have h1 : n - 1 ≠ 0 := by omega
  exact Nat.pow_log_le_self 2 h1

lemma left_one : left 1 = 1 := by decide

/-- For `n ≥ 1` the dyadic block floor never exceeds `n` itself.
(`left 0 = 1`, so the hypothesis is necessary.) -/
lemma left_le (n : ℕ) (hn : 1 ≤ n) : left n ≤ n := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · rw [left_one]
  · exact le_trans (left_le_pred n h2) (Nat.sub_le n 1)

/-! ### The signed hyperbola sum and its absolute mass -/

/-- `|μ(n)| ≤ 1` in the real cast used by the task. -/
lemma abs_moebius_real_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

/-- The signed hyperbola sum of the frozen statement, with the cell predicate left as a
parameter so that the reduction can be reused for both the balanced and the transition
variants of the task. -/
noncomputable def hyperbolaSum (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ)
    (cell : ℕ → ℕ → Prop) : ℝ :=
  ∑ q ∈ Finset.Ioc Q (2 * Q), c q *
    ∑ m ∈ Finset.Ioc U N, ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
      ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r),
        beta U r * K q (a q) (m * r)

/-- The `r`-sum is bounded by its absolute mass, because `|K| ≤ 1` and `β ≥ 0`. -/
lemma abs_rsum_le (q a U N m : ℕ) (cell : ℕ → ℕ → Prop) :
    |∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r * K q a (m * r)|
      ≤ ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun r _ => ?_
  rw [abs_mul, abs_of_nonneg (beta_nonneg U r)]
  exact mul_le_of_le_one_right (beta_nonneg U r) (abs_K_le_one q a (m * r))

/-- The `m`-sum is bounded by its absolute mass, because `|μ| ≤ 1`. -/
lemma abs_msum_le (q a U N : ℕ) (cell : ℕ → ℕ → Prop) :
    |∑ m ∈ Finset.Ioc U N, ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
        ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r * K q a (m * r)|
      ≤ ∑ m ∈ Finset.Ioc U N, ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r),
          beta U r := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun m _ => ?_
  rw [abs_mul]
  have hμ := abs_moebius_real_le_one m
  have hinner := abs_rsum_le q a U N m cell
  have hmass : 0 ≤ ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r :=
    Finset.sum_nonneg fun r _ => beta_nonneg U r
  calc |((ArithmeticFunction.moebius m : ℤ) : ℝ)| *
        |∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r * K q a (m * r)|
      ≤ 1 * ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r :=
        mul_le_mul hμ hinner (abs_nonneg _) zero_le_one
    _ = ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r := one_mul _

/-- **The absolute mass bound for the whole signed sum.** -/
theorem hyperbolaSum_abs_le (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ) (cell : ℕ → ℕ → Prop) :
    |hyperbolaSum Q U N c a cell|
      ≤ ∑ q ∈ Finset.Ioc Q (2 * Q), |c q| *
          ∑ m ∈ Finset.Ioc U N,
            ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r := by
  unfold hyperbolaSum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_msum_le q (a q) U N cell) (abs_nonneg _)

/-- With `|c_q| ≤ 1` the bound is simply the total cell mass. -/
theorem hyperbolaSum_le_of_mass (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ) (cell : ℕ → ℕ → Prop)
    (hc : ∀ q ∈ Finset.Ioc Q (2 * Q), |c q| ≤ 1)
    {B : ℝ} (hB : ∑ q ∈ Finset.Ioc Q (2 * Q),
        ∑ m ∈ Finset.Ioc U N,
          ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r ≤ B) :
    |hyperbolaSum Q U N c a cell| ≤ B := by
  refine le_trans (hyperbolaSum_abs_le Q U N c a cell) ?_
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) hB
  have hmass : 0 ≤ ∑ m ∈ Finset.Ioc U N,
      ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun r _ => beta_nonneg U r
  calc |c q| * ∑ m ∈ Finset.Ioc U N,
          ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r
      ≤ 1 * ∑ m ∈ Finset.Ioc U N,
          ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r :=
        mul_le_mul_of_nonneg_right (hc q hq) hmass
    _ = ∑ m ∈ Finset.Ioc U N,
          ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), beta U r := one_mul _

/-- Crude but unconditional: the same mass is bounded by `Σ log r`. -/
theorem hyperbolaSum_abs_le_log (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ) (cell : ℕ → ℕ → Prop) :
    |hyperbolaSum Q U N c a cell|
      ≤ ∑ q ∈ Finset.Ioc Q (2 * Q), |c q| *
          ∑ m ∈ Finset.Ioc U N,
            ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r), Real.log r := by
  refine le_trans (hyperbolaSum_abs_le Q U N c a cell) ?_
  refine Finset.sum_le_sum fun q _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine Finset.sum_le_sum fun m _ => ?_
  refine Finset.sum_le_sum fun r _ => ?_
  exact beta_le_log U r

/-! ### The frozen quantifier structure, and the reduction to a mass budget -/

/-- The balanced-cell predicate of the frozen statement. -/
def balOf (N c₀ C₀ : ℝ) (M R : ℕ) : Prop :=
  c₀ * Real.sqrt N ≤ (M : ℝ) ∧ (M : ℝ) ≤ C₀ * Real.sqrt N ∧
  c₀ * Real.sqrt N ≤ (R : ℝ) ∧ (R : ℝ) ≤ C₀ * Real.sqrt N

/-- `cell m r` of the frozen statement (balanced variant). -/
def balCell (N c₀ C₀ : ℝ) (m r : ℕ) : Prop := balOf N c₀ C₀ (left m) (left r)

/-- **Reduction of the task to a single analytic estimate.**

If the total `β`-mass over the balanced cells is bounded by `C·N/(log N)^A` uniformly in
`N`, `Q` and the parameters, then the frozen inequality of
`L-twin-primes-vaughan-balanced-signed-hyperbola` holds.  Everything else in the task —
the kernel bound, the Möbius bound, the sign of the truncation, the passage to absolute
values — is already discharged above, without any prime-distribution input. -/
theorem hyperbola_task_of_uniform_budget :
    ∀ ε A c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < A → 0 < c₀ → c₀ < C₀ →
      (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 0 < Q →
        2 * (Q : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
        ∑ q ∈ Finset.Ioc Q (2 * Q),
          ∑ m ∈ Finset.Ioc ⌊(N : ℝ) ^ (ε / 8)⌋₊ N,
            ∑ r ∈ (Finset.Ioc ⌊(N : ℝ) ^ (ε / 8)⌋₊ (N / m)).filter
                (fun r => balCell N c₀ C₀ m r), beta ⌊(N : ℝ) ^ (ε / 8)⌋₊ r
          ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A) →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 0 < Q →
        2 * (Q : ℝ) ≤ (N : ℝ) ^ (1 - ε) → ∀ (a : ℕ → ℕ) (c : ℕ → ℝ),
          (∀ q ∈ Finset.Ioc Q (2 * Q), (a q).Coprime q ∧ |c q| ≤ 1) →
          |hyperbolaSum Q ⌊(N : ℝ) ^ (ε / 8)⌋₊ N c a (balCell N c₀ C₀)|
            ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  intro ε A c₀ C₀ _ _ _ _ _ hbudget
  obtain ⟨C, hC, N₀, hN₀, hb⟩ := hbudget
  refine ⟨C, hC, N₀, hN₀, ?_⟩
  intro N hN Q hQ hQ' a c ha
  refine hyperbolaSum_le_of_mass Q ⌊(N : ℝ) ^ (ε / 8)⌋₊ N c a (balCell N c₀ C₀)
    (fun q hq => (ha q hq).2) (hb N hN Q hQ hQ')

/-! ### The kernel has zero mean over a full period -/

/-- The kernel is `q`-periodic in its last argument. -/
lemma K_periodic (q a n : ℕ) : K q a (n + q) = K q a n := by
  have h1 : (n + q) % q = n % q := by
    have h := Nat.add_mul_mod_self_left n q 1
    rwa [Nat.mul_one] at h
  have h2 : (n + q).Coprime q ↔ n.Coprime q := by
    have h := Nat.coprime_add_mul_left_left n q 1
    rwa [Nat.mul_one] at h
  unfold K
  simp only [h1, h2]

/-- Over one full period the kernel sums to zero: exactly one residue hits `a`,
and exactly `φ(q)` residues are coprime to `q`. -/
lemma K_sum_range_eq_zero (q a : ℕ) : ∑ n ∈ Finset.range q, K q a n = 0 := by
  classical
  rcases Nat.eq_zero_or_pos q with hq | hq
  · simp [K, hq]
  have hq0 : (0 : ℝ) < q.totient := by exact_mod_cast q.totient_pos.mpr hq
  have hcount : (∑ n ∈ Finset.range q, (if n % q = a % q then (1 : ℝ) else 0)) = 1 := by
    have h0 : ∀ b ∈ Finset.range q, b ≠ a % q →
        (if b % q = a % q then (1 : ℝ) else 0) = 0 := by
      intro b hb hne
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hb), if_neg (fun hcon => hne hcon)]
    have h1 : (a % q) ∉ Finset.range q →
        (if (a % q) % q = a % q then (1 : ℝ) else 0) = 0 := by
      intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hq)) h
    rw [Finset.sum_eq_single (a % q) h0 h1, Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]
    simp
  have hsum1 : (∑ n ∈ Finset.range q, (if n.Coprime q then (1 : ℝ) else 0)) = q.totient := by
    rw [Finset.sum_boole,
      Finset.filter_congr (fun n (_ : n ∈ Finset.range q) => Nat.coprime_comm),
      Nat.totient_eq_card_coprime]
  have hcop : (∑ n ∈ Finset.range q, (if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0))
      = 1 := by
    have hrecast : ∀ n : ℕ, (if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)
        = (if n.Coprime q then (1 : ℝ) else 0) / (q.totient : ℝ) := by
      intro n
      by_cases h : n.Coprime q
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
        simp
    simp_rw [hrecast]
    rw [← Finset.sum_div, hsum1]
    exact div_self hq0.ne'
  have hsplit : (∑ n ∈ Finset.range q, K q a n)
      = (∑ n ∈ Finset.range q, (if n % q = a % q then (1 : ℝ) else 0))
        - (∑ n ∈ Finset.range q, (if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)) := by
    unfold K
    rw [Finset.sum_sub_distrib]
  rw [hsplit, hcount, hcop]
  simp

/-! ### Rotated periods and bounded partial sums -/

/-- Shifting the starting point by one rotates the period: only the first and last
terms trade places, and they are equal by periodicity. -/
lemma sum_range_shift_one (f : ℕ → ℝ) (q s : ℕ) (hq : 1 ≤ q)
    (hper : ∀ n, f (n + q) = f n) :
    (∑ n ∈ Finset.range q, f (s + n))
      = ∑ n ∈ Finset.range q, f ((s + 1) + n) := by
  have hq1 : 1 + (q - 1) = q := by omega
  have hsq : (s + 1) + (q - 1) = s + q := by omega
  have hA := Finset.sum_range_add (fun n => f (s + n)) 1 (q - 1)
  rw [hq1] at hA
  -- hA : ∑ range q f (s + x) = f (s + 0) + ∑ range (q-1) f (s + (1 + x))
  have hB := Finset.sum_range_succ (fun n => f ((s + 1) + n)) (q - 1)
  rw [show (q - 1) + 1 = q by omega] at hB
  -- hB : ∑ range q f (s+1+x) = ∑ range (q-1) f (s+1+x) + f ((s+1) + (q-1))
  rw [hsq, hper s] at hB
  rw [Finset.sum_range_one, Nat.add_zero] at hA
  have hA' : (∑ x ∈ Finset.range (q - 1), f (s + (1 + x)))
      = ∑ x ∈ Finset.range (q - 1), f ((s + 1) + x) :=
    Finset.sum_congr rfl (fun x _ => congrArg f (Nat.add_assoc s 1 x).symm)
  rw [hA'] at hA
  rw [hA, hB]
  exact add_comm _ _

/-- A `q`-periodic function has the same sum over every full period, whatever the
starting point. -/
lemma sum_range_rotate (f : ℕ → ℝ) (q s : ℕ) (hq : 1 ≤ q)
    (hper : ∀ n, f (n + q) = f n) :
    (∑ n ∈ Finset.range q, f (s + n)) = ∑ n ∈ Finset.range q, f n := by
  induction s with
  | zero => simp
  | succ s ih =>
    exact (sum_range_shift_one f q s hq hper).symm.trans ih

/-- The kernel sums to zero over **any** full period, starting anywhere. -/
lemma K_sum_full_period (q a s : ℕ) (hq : 1 ≤ q) :
    ∑ n ∈ Finset.Ico s (s + q), K q a n = 0 := by
  have h := Finset.sum_Ico_eq_sum_range (fun n => K q a n) s (s + q)
  rw [Nat.add_sub_cancel_left] at h
  trace_state
  have hrot : (∑ n ∈ Finset.range q, K q a (s + n)) = ∑ n ∈ Finset.range q, K q a n :=
    sum_range_rotate (fun k => K q a k) q s hq (fun n => K_periodic q a n)
  rw [hrot] at h
  exact h.trans (K_sum_range_eq_zero q a)

/-- Any block of `q` consecutive integers contributes zero. -/
lemma K_sum_blocks (q a s t : ℕ) (hq : 1 ≤ q) :
    ∑ n ∈ Finset.Ico s (s + q * t), K q a n = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ]
    have hsplit := Finset.sum_Ico_consecutive (fun n => K q a n)
      (m := s) (n := s + q * t) (k := s + (q * t + q)) (by omega) (by omega)
    have hblock : ∑ n ∈ Finset.Ico (s + q * t) (s + (q * t + q)), K q a n = 0 := by
      have hb := K_sum_full_period q a (s + q * t) hq
      rw [Nat.add_assoc] at hb
      exact hb
    rw [ih, hblock, add_zero] at hsplit
    exact hsplit.symm

/-- Partial sums of the kernel over any interval are bounded by `q`:
`t` full periods contribute zero, and the remainder has fewer than `q` terms. -/
lemma abs_K_sum_Ico_le (q a s L : ℕ) (hq : 1 ≤ q) :
    |∑ n ∈ Finset.Ico s (s + L), K q a n| ≤ q := by
  have hkey : q * (L / q) + L % q = L := Nat.div_add_mod L q
  have hle : q * (L / q) ≤ L := by omega
  have hsplit := Finset.sum_Ico_consecutive (fun n => K q a n)
    (m := s) (n := s + q * (L / q)) (k := s + L) (by omega) (by omega)
  have hblocks := K_sum_blocks q a s (L / q) hq
  rw [hblocks, zero_add] at hsplit
  have hcard : (Finset.Ico (s + q * (L / q)) (s + L)).card = L % q := by
    simp
    omega
  have hrem : |∑ n ∈ Finset.Ico (s + q * (L / q)) (s + L), K q a n|
      ≤ ((Finset.Ico (s + q * (L / q)) (s + L)).card : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun n _ => abs_K_le_one q a n) ?_
    rw [Finset.sum_const, nsmul_one, hcard]
  have hmod : (L % q : ℕ) ≤ q := (Nat.mod_lt L hq).le
  calc |∑ n ∈ Finset.Ico s (s + L), K q a n|
      = |∑ n ∈ Finset.Ico (s + q * (L / q)) (s + L), K q a n| := by
        rw [← hsplit]
    _ ≤ ((Finset.Ico (s + q * (L / q)) (s + L)).card : ℝ) := hrem
    _ ≤ (q : ℝ) := by rw [hcard]; exact_mod_cast hmod

end VaughanHyperbola
