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

/-! ### Abel (partial) summation

The next reduction step towards the frozen statement: a weighted kernel sum is
controlled by the *partial sums* of the kernel and the *variation* of the weight.
Since `abs_K_sum_Ico_le` bounds every partial sum of `K` by `q`, any weight of
bounded variation yields an `O(q)` window bound.  This is the analytic engine that
will compress the `m`-direction cancellation of the Vaughan decomposition: the
window sums `Σ_{r ∈ cell(m,·)} β(r) K_q(a)(m r)` become `O(q · mass)` instead of
`O(Σ β)` once the weight has controlled variation. -/

/-- Discrete telescoping over `range L`. -/
lemma sum_range_sub_succ_telescope (F : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, (F i - F (i + 1)) = F 0 - F L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Discrete telescoping over an arbitrary interval `Ico s t` with `s ≤ t`. -/
lemma sum_Ico_sub_succ_telescope (F : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    ∑ n ∈ Finset.Ico s t, (F n - F (n + 1)) = F s - F t := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hte : (∑ k ∈ Finset.range (t - s), (F (s + k) - F (s + k + 1)))
      = ∑ k ∈ Finset.range (t - s),
        ((fun i => F (s + i)) k - (fun i => F (s + i)) (k + 1)) :=
    Finset.sum_congr rfl fun k _ => rfl
  rw [hte, sum_range_sub_succ_telescope]
  rw [Nat.add_zero]
  have ht : s + (t - s) = t := by omega
  rw [ht]

/-- A one-point interval sums to its single value. -/
lemma sum_Ico_single (f : ℕ → ℝ) (t : ℕ) :
    ∑ n ∈ Finset.Ico t (t + 1), f n = f t := by
  rw [Finset.sum_eq_single t]
  · intro b hb hne
    have hbeq : b = t := by
      have := Finset.mem_Ico.mp hb
      omega
    exact absurd hbeq hne
  · exact fun h => absurd (Finset.mem_Ico.mpr ⟨Nat.le_refl t, Nat.lt_succ_self t⟩) h

/-- Discrete Abel summation identity: the weights of `g` are shifted onto the
partial sums of `g`, times the differences of `f`. -/
lemma abel_identity (g f : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    ∑ n ∈ Finset.Ico s t, g n * f n
      = (∑ n ∈ Finset.Ico s t, g n) * f t
        - ∑ n ∈ Finset.Ico s t, (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n) := by
  induction t with
  | zero =>
    have h0 : s = 0 := by omega
    subst h0
    simp
  | succ t ih =>
    rcases le_or_gt s t with hst' | hge
    · have hL : (∑ n ∈ Finset.Ico s (t + 1), g n * f n)
        = (∑ n ∈ Finset.Ico s t, g n * f n) + g t * f t := by
        rw [← Finset.sum_Ico_consecutive (fun n => g n * f n)
          (m := s) (n := t) (k := t + 1) (by omega) (by omega)]
        simp only [sum_Ico_single]
      have hP : (∑ n ∈ Finset.Ico s (t + 1),
            (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n))
          = (∑ n ∈ Finset.Ico s t, (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n))
            + (∑ m ∈ Finset.Ico s (t + 1), g m) * (f (t + 1) - f t) := by
        rw [← Finset.sum_Ico_consecutive
          (fun n => (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n))
          (m := s) (n := t) (k := t + 1) (by omega) (by omega)]
        simp only [sum_Ico_single]
      have hG : (∑ n ∈ Finset.Ico s (t + 1), g n) = (∑ n ∈ Finset.Ico s t, g n) + g t := by
        rw [← Finset.sum_Ico_consecutive (fun n => g n)
          (m := s) (n := t) (k := t + 1) (by omega) (by omega)]
        simp only [sum_Ico_single]
      rw [hL, ih hst', hP, hG]
      ring
    · -- degenerate window `s = t + 1`: everything is empty
      have hseq : s = t + 1 := by omega
      subst hseq
      simp

/-- Abel bound: if every partial sum of `g` on the window is bounded by `B`, then
the weighted sum is at most `B` times (last weight + total variation of `f`). -/
lemma abel_bound (g f : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) (B : ℝ)
    (hB : ∀ k, s ≤ k → k ≤ t → |∑ m ∈ Finset.Ico s k, g m| ≤ B) :
    |∑ n ∈ Finset.Ico s t, g n * f n|
      ≤ B * (|f t| + ∑ n ∈ Finset.Ico s t, |f (n + 1) - f n|) := by
  have h1 : |(∑ n ∈ Finset.Ico s t, g n) * f t| ≤ B * |f t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB t hst (Nat.le_refl t)) (abs_nonneg _)
  have hmem : ∀ n ∈ Finset.Ico s t, s ≤ n + 1 ∧ n + 1 ≤ t := by
    intro n hn
    have := Finset.mem_Ico.mp hn
    omega
  have h2 : |∑ n ∈ Finset.Ico s t, (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n)|
      ≤ B * ∑ n ∈ Finset.Ico s t, |f (n + 1) - f n| := by
    calc |∑ n ∈ Finset.Ico s t, (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n)|
        ≤ ∑ n ∈ Finset.Ico s t, |(∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Ico s t, |∑ m ∈ Finset.Ico s (n + 1), g m| * |f (n + 1) - f n| :=
          Finset.sum_congr rfl fun n _ => abs_mul _ _
      _ ≤ ∑ n ∈ Finset.Ico s t, B * |f (n + 1) - f n| :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_right (hB _ (hmem n hn).1 (hmem n hn).2) (abs_nonneg _)
      _ = B * ∑ n ∈ Finset.Ico s t, |f (n + 1) - f n| :=
          (Finset.mul_sum _ _ _).symm
  calc |∑ n ∈ Finset.Ico s t, g n * f n|
      = |(∑ n ∈ Finset.Ico s t, g n) * f t
          - ∑ n ∈ Finset.Ico s t, (∑ m ∈ Finset.Ico s (n + 1), g m) * (f (n + 1) - f n)| := by
        rw [abel_identity g f s t hst]
    _ ≤ B * (|f t| + ∑ n ∈ Finset.Ico s t, |f (n + 1) - f n|) := by
        rw [abs_le]
        have hA := abs_le.mp h1
        have hS := abs_le.mp h2
        constructor
        · linarith
        · linarith

/-- Abel bound specialised to the Ramanujan kernel: every partial sum of `K` is
bounded by `q`, so a weighted window sum is `O(q · variation)`. -/
lemma abel_kernel_bound (q a : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) (s t : ℕ) (hst : s ≤ t) :
    |∑ n ∈ Finset.Ico s t, K q a n * f n|
      ≤ (q : ℝ) * (|f t| + ∑ n ∈ Finset.Ico s t, |f (n + 1) - f n|) := by
  refine abel_bound (K q a) f s t hst (q : ℝ) ?_
  intro k hk1 hk2
  have hks : k = s + (k - s) := by omega
  rw [hks]
  exact_mod_cast abs_K_sum_Ico_le q a s (k - s) hq

/-- Kernel against the weight `1/√(n+1)`: the Abel variation sum telescopes
exactly, leaving the clean window bound `q / √(s+1)`. -/
lemma abel_kernel_sqrt_bound (q a : ℕ) (hq : 1 ≤ q) (s t : ℕ) (hst : s ≤ t) :
    |∑ n ∈ Finset.Ico s t, K q a n / Real.sqrt ((n + 1 : ℕ) : ℝ)|
      ≤ (q : ℝ) / Real.sqrt ((s + 1 : ℕ) : ℝ) := by
  have hkey : |∑ n ∈ Finset.Ico s t, K q a n * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ))|
      ≤ (q : ℝ) * (|(1 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ)|
        + ∑ n ∈ Finset.Ico s t, |1 / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ)
            - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)|) :=
    abel_kernel_bound q a hq (fun n => (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) s t hst
  have hmono : ∀ n : ℕ, (1 : ℝ) / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ)
        ≤ 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    intro n
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (Nat.le_succ n)))
  have habs : ∀ n : ℕ, |(1 : ℝ) / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ)
        - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)|
      = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ) := by
    intro n
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (hmono n))
  have hft : |(1 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ)|
      = 1 / Real.sqrt ((t + 1 : ℕ) : ℝ) :=
    abs_of_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have htel : (∑ n ∈ Finset.Ico s t,
        (1 / Real.sqrt ((n + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ)))
      = 1 / Real.sqrt ((s + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((t + 1 : ℕ) : ℝ) :=
    sum_Ico_sub_succ_telescope (fun n => (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) s t hst
  have hvar : ∑ n ∈ Finset.Ico s t,
        |(1 : ℝ) / Real.sqrt ((n + 1 + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)|
      = 1 / Real.sqrt ((s + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((t + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun n (_ : n ∈ Finset.Ico s t) => habs n)]
    exact htel
  rw [hft, hvar] at hkey
  have hsum : (∑ n ∈ Finset.Ico s t, K q a n * (1 / Real.sqrt ((n + 1 : ℕ) : ℝ)))
      = ∑ n ∈ Finset.Ico s t, K q a n / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun n _ => mul_one_div _ _
  rw [hsum] at hkey
  rw [show ((q : ℝ) * (1 / Real.sqrt ((t + 1 : ℕ) : ℝ)
        + (1 / Real.sqrt ((s + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((t + 1 : ℕ) : ℝ)))
      = (q : ℝ) / Real.sqrt ((s + 1 : ℕ) : ℝ)) from by ring] at hkey
  exact hkey

/-! ### The kernel along arithmetic progressions

For the divisor expansion of `beta` we need the kernel evaluated on `m*d*j`.
Writing `g = gcd(m*d, q)` and `p = q/g`, the function `j ↦ K_q(a)(m*d*j)` is
`p`-periodic and its sum over any full period equals `𝟙[g ∣ a] − 𝟙[g = 1]`, hence
has absolute value ≤ 1.  Abel summation then bounds weighted progression sums
by `length/p + p` times the variation of the weight. -/

/-- Iterating the period: `K` is invariant under adding any multiple of `q`. -/
lemma K_periodic_mul (q a n k : ℕ) (hqk : q ∣ k) : K q a (n + k) = K q a n := by
  obtain ⟨c, hc⟩ := hqk
  have h : ∀ c : ℕ, K q a (n + q * c) = K q a n := by
    intro c
    induction c with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ c ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, K_periodic]
      exact ih
  rw [hc]
  exact h c

/-- The progression `j ↦ m*d*j` steps by `q/gcd(m*d,q)` in kernel-periods:
`K_q(a)(m*d*(j+p)) = K_q(a)(m*d*j)` where `p = q/gcd(m*d,q)`. -/
lemma K_progression_periodic (q a m d j : ℕ) (hq : 1 ≤ q) :
    K q a (m * d * (j + q / (m * d).gcd q)) = K q a (m * d * j) := by
  have hgd : (m * d).gcd q ∣ m * d := Nat.gcd_dvd_left _ _
  have hmd : (m * d).gcd q * (m * d / (m * d).gcd q) = m * d := Nat.mul_div_cancel' hgd
  have hqg : (m * d).gcd q * (q / (m * d).gcd q) = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h1 : m * d * (q / (m * d).gcd q) = (m * d / (m * d).gcd q) * q := by
    calc m * d * (q / (m * d).gcd q)
        = ((m * d).gcd q * (m * d / (m * d).gcd q)) * (q / (m * d).gcd q) := by
          rw [hmd]
      _ = (m * d / (m * d).gcd q) * ((m * d).gcd q * (q / (m * d).gcd q)) := by
          ring
      _ = (m * d / (m * d).gcd q) * q := by
          rw [hqg]
  have hstep : m * d * (j + q / (m * d).gcd q)
      = m * d * j + (m * d / (m * d).gcd q) * q := by
    rw [Nat.mul_add, h1]
  rw [hstep]
  exact K_periodic_mul q a (m * d * j) _ (Nat.dvd_mul_left _ _)

/-- Sum of the kernel over one full progression period `[0, q/g)` equals
`𝟙[g ∣ a] − 𝟙[g = 1]`, where `g = gcd(m*d, q)`. -/
lemma K_progression_period_sum (q a m d : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range (q / (m * d).gcd q), K q a (m * d * j)
      = (if (m * d).gcd q ∣ a then (1 : ℝ) else 0)
        - (if (m * d).gcd q = 1 then 1 else 0) := by
  have hg0 : 0 < (m * d).gcd q := by
    rcases Nat.eq_zero_or_pos ((m * d).gcd q) with h0 | h0
    · rw [Nat.gcd_eq_zero_iff] at h0
      omega
    · exact h0
  have hsplit : (∑ j ∈ Finset.range (q / (m * d).gcd q),
        (if (m * d * j).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0))
      = (∑ j ∈ Finset.range (q / (m * d).gcd q),
        (if (m * d * j).Coprime q then (1 : ℝ) else 0)) / (q.totient : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases hc : (m * d * j).Coprime q
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc, zero_div]
  have hA : (∑ j ∈ Finset.range (q / (m * d).gcd q),
      (if m * d * j % q = a % q then (1 : ℝ) else 0))
      = if (m * d).gcd q ∣ a then 1 else 0 := by
    by_cases hga : (m * d).gcd q ∣ a
    · rw [if_pos hga]
      have hgq : (m * d).gcd q ∣ q := Nat.gcd_dvd_right _ _
      have hq1 : (m * d).gcd q * (q / (m * d).gcd q) = q := Nat.mul_div_cancel' hgq
      have hq1pos : 0 < q / (m * d).gcd q :=
        Nat.div_pos (Nat.le_of_dvd hq hgq) hg0
      have hae : (m * d).gcd q * (a / (m * d).gcd q) = a := Nat.mul_div_cancel' hga
      have hgd : (m * d).gcd q ∣ m * d := Nat.gcd_dvd_left _ _
      have he : (m * d).gcd q * (m * d / (m * d).gcd q) = m * d :=
        Nat.mul_div_cancel' hgd
      have hcpe : (m * d / (m * d).gcd q).Coprime (q / (m * d).gcd q) := by
        have hdvd : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
            * (m * d).gcd q ∣ m * d := by
          have t1 : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
              ∣ m * d / (m * d).gcd q := Nat.gcd_dvd_left _ _
          have t2 := Nat.mul_dvd_mul_right t1 ((m * d).gcd q)
          have t3 : ((m * d) / (m * d).gcd q) * (m * d).gcd q = m * d := by
            rw [Nat.mul_comm ((m * d) / (m * d).gcd q) ((m * d).gcd q), he]
          rw [t3] at t2
          exact t2
        have hdvd2 : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
            * (m * d).gcd q ∣ q := by
          have t1 : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
              ∣ q / (m * d).gcd q := Nat.gcd_dvd_right _ _
          have t2 := Nat.mul_dvd_mul_right t1 ((m * d).gcd q)
          have t3 : (q / (m * d).gcd q) * (m * d).gcd q = q := by
            rw [Nat.mul_comm (q / (m * d).gcd q) ((m * d).gcd q), hq1]
          rw [t3] at t2
          exact t2
        have hcomb : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
            * (m * d).gcd q ∣ (m * d).gcd q :=
          Nat.dvd_gcd hdvd hdvd2
        have hantisymm : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)
            * (m * d).gcd q = (m * d).gcd q :=
          Nat.dvd_antisymm hcomb (Nat.dvd_mul_left _ _)
        have hgone : ((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q) = 1 := by
          refine Nat.mul_left_cancel hg0 ?_
          rw [Nat.mul_comm ((m * d).gcd q)
            (((m * d) / (m * d).gcd q).gcd (q / (m * d).gcd q)),
            hantisymm, Nat.mul_comm ((m * d).gcd q) 1, Nat.one_mul]
        exact hgone
      have hmulmod' : ∀ (Q x : ℕ), (m * d).gcd q ∣ Q →
          (m * d).gcd q * x % Q = (m * d).gcd q * (x % (Q / (m * d).gcd q)) := by
        intro Q x hQ
        conv_lhs => rw [← Nat.mul_div_cancel' hQ]
        rw [Nat.mul_mod_mul_left]
      have hmodj : ∀ j : ℕ, m * d * j % q
          = (m * d).gcd q * ((m * d / (m * d).gcd q * j) % (q / (m * d).gcd q)) := by
        intro j
        have he2 : (m * d).gcd q * (m * d / (m * d).gcd q * j) = m * d * j := by
          rw [← Nat.mul_assoc, he]
        conv_lhs => rw [← he2]
        rw [hmulmod' q (m * d / (m * d).gcd q * j) hgq]
      have hmoda : a % q
          = (m * d).gcd q * ((a / (m * d).gcd q) % (q / (m * d).gcd q)) := by
        conv_lhs => rw [← hae]
        rw [hmulmod' q (a / (m * d).gcd q) hgq]
      have hinj : ∀ j ∈ Finset.range (q / (m * d).gcd q),
          ∀ j' ∈ Finset.range (q / (m * d).gcd q),
          (m * d / (m * d).gcd q * j) % (q / (m * d).gcd q)
            = (m * d / (m * d).gcd q * j') % (q / (m * d).gcd q) → j = j' := by
        intro j hj j' hj' heq
        have hjlt : j < q / (m * d).gcd q := Finset.mem_range.mp hj
        have hj'lt : j' < q / (m * d).gcd q := Finset.mem_range.mp hj'
        have hdvd : ∀ k : ℕ,
            q / (m * d).gcd q ∣ m * d / (m * d).gcd q * k →
            q / (m * d).gcd q ∣ k := by
          intro k hk
          have hk' : q / (m * d).gcd q ∣ k * (m * d / (m * d).gcd q) := by
            rw [Nat.mul_comm k (m * d / (m * d).gcd q)]
            exact hk
          exact (Nat.Coprime.dvd_mul_right (Nat.Coprime.symm hcpe)).mp hk'
        rcases le_or_gt j' j with hle | hlt
        · have h1 : q / (m * d).gcd q ∣
              m * d / (m * d).gcd q * j - m * d / (m * d).gcd q * j' := by
            have hle2 : m * d / (m * d).gcd q * j' ≤ m * d / (m * d).gcd q * j :=
              Nat.mul_le_mul_left _ hle
            exact (Nat.modEq_iff_dvd' hle2).mp heq.symm
          rw [← Nat.mul_sub] at h1
          have h2 := hdvd _ h1
          rcases Nat.eq_zero_or_pos (j - j') with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd h0 h2) (by omega)
        · have h1 : q / (m * d).gcd q ∣
              m * d / (m * d).gcd q * j' - m * d / (m * d).gcd q * j := by
            have hle2 : m * d / (m * d).gcd q * j ≤ m * d / (m * d).gcd q * j' :=
              Nat.mul_le_mul_left _ hlt.le
            exact (Nat.modEq_iff_dvd' hle2).mp heq
          rw [← Nat.mul_sub] at h1
          have h2 := hdvd _ h1
          rcases Nat.eq_zero_or_pos (j' - j) with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd h0 h2) (by omega)
      have hcount : (∑ j ∈ Finset.range (q / (m * d).gcd q),
            (if m * d / (m * d).gcd q * j % (q / (m * d).gcd q)
                = a / (m * d).gcd q % (q / (m * d).gcd q) then (1 : ℝ) else 0)) = 1 := by
        have himg : (Finset.range (q / (m * d).gcd q)).image
              (fun j => m * d / (m * d).gcd q * j % (q / (m * d).gcd q))
            = Finset.range (q / (m * d).gcd q) := by
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (le_of_eq ?_)
          · obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hx
            rw [← hje]
            exact Finset.mem_range.mpr (Nat.mod_lt _ hq1pos)
          · rw [Finset.card_image_of_injOn
              (fun a' ha' b' hb' heq => hinj a' ha' b' hb' heq),
            Finset.card_range]
        rw [← Finset.sum_image
            (g := fun j => m * d / (m * d).gcd q * j % (q / (m * d).gcd q))
            (f := fun x => if x = a / (m * d).gcd q % (q / (m * d).gcd q)
              then (1 : ℝ) else 0)
            (fun x hx y hy hxy => hinj x hx y hy hxy),
          himg, Finset.sum_eq_single (a / (m * d).gcd q % (q / (m * d).gcd q))]
        · simp
        · intro x hx hne; rw [if_neg hne]
        · intro hcon
          exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hq1pos)) hcon
      have hterm : ∀ j ∈ Finset.range (q / (m * d).gcd q),
          (if m * d * j % q = a % q then (1 : ℝ) else 0)
            = (if m * d / (m * d).gcd q * j % (q / (m * d).gcd q)
                = a / (m * d).gcd q % (q / (m * d).gcd q) then (1 : ℝ) else 0) := by
        intro j _
        rw [hmodj j, hmoda]
        by_cases hcc : (m * d).gcd q * ((m * d / (m * d).gcd q * j) % (q / (m * d).gcd q))
            = (m * d).gcd q * ((a / (m * d).gcd q) % (q / (m * d).gcd q))
        · rw [if_pos hcc, if_pos ((Nat.mul_left_cancel_iff hg0).mp hcc)]
        · rw [if_neg hcc,
            if_neg (fun h => hcc ((Nat.mul_left_cancel_iff hg0).mpr h))]
      rw [Finset.sum_congr rfl hterm]
      exact hcount
    · rw [if_neg hga]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcontra : m * d * j % q ≠ a % q := by
        intro hcon
        apply hga
        have hgd : (m * d).gcd q ∣ m * d := Nat.gcd_dvd_left _ _
        have hm1 : a % (m * d).gcd q = (a % q) % (m * d).gcd q :=
          (Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)).symm
        have hm2 : m * d * j % (m * d).gcd q = 0 :=
          (Nat.dvd_iff_mod_eq_zero).mp (Nat.dvd_mul_right_of_dvd hgd j)
        have hm3 : m * d * j % q % (m * d).gcd q = m * d * j % (m * d).gcd q :=
          Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)
        rw [← hcon] at hm1
        rw [hm3, hm2] at hm1
        exact Nat.dvd_of_mod_eq_zero hm1
      rw [if_neg hcontra]
  have hB : (∑ j ∈ Finset.range (q / (m * d).gcd q),
      (if (m * d * j).Coprime q then (1 : ℝ) else 0)) / (q.totient : ℝ)
      = if (m * d).gcd q = 1 then 1 else 0 := by
    by_cases hg1 : (m * d).gcd q = 1
    · have hrw : q / (m * d).gcd q = q := by rw [hg1, Nat.div_one]
      rw [hrw]
      rw [if_pos hg1]
      have hme : ∀ j : ℕ, (m * d * j).Coprime q ↔ j.Coprime q := by
        intro j
        rw [Nat.coprime_mul_iff_left]
        exact ⟨fun h => h.2, fun h => ⟨hg1, h⟩⟩
      have hsumeq : (∑ j ∈ Finset.range q, (if (m * d * j).Coprime q then (1 : ℝ) else 0))
          = ∑ j ∈ Finset.range q, (if j.Coprime q then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hc : j.Coprime q
          · rw [if_pos ((hme j).mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc ((hme j).mp h)), if_neg hc]
      rw [hsumeq, Finset.sum_boole,
        Finset.filter_congr (fun n (_ : n ∈ Finset.range q) => Nat.coprime_comm),
        Nat.totient_eq_card_coprime]
      have hq0 : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast q.totient_pos.mpr hq
      exact div_self hq0.ne'
    · rw [if_neg hg1]
      have hnc : ∀ j : ℕ, ¬ ((m * d * j).Coprime q) := by
        intro j hc
        have hg2 : 1 < (m * d).gcd q := by omega
        have hd1 : (m * d).gcd q ∣ m * d * j :=
          Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) j
        have hd2 : (m * d).gcd q ∣ q := Nat.gcd_dvd_right _ _
        have h3 : (m * d).gcd q ∣ (m * d * j).gcd q := Nat.dvd_gcd hd1 hd2
        rw [Nat.coprime_iff_gcd_eq_one] at hc
        rw [hc] at h3
        have h4 : (m * d).gcd q ≤ 1 := Nat.le_of_dvd (by norm_num) h3
        omega
      rw [Finset.sum_eq_zero (fun j _ => by rw [if_neg (hnc j)]), zero_div]
  unfold K
  rw [Finset.sum_sub_distrib, hsplit, hA, hB]

/-- The kernel sum over any full progression period `[s, s+p)` equals the same
value `𝟙[g ∣ a] − 𝟙[g = 1]`, where `g = gcd(m*d, q)` and `p = q/g`. -/
lemma K_progression_full_period (q a m d s : ℕ) (hq : 1 ≤ q) :
    ∑ j ∈ Finset.Ico s (s + q / (m * d).gcd q), K q a (m * d * j)
      = (if (m * d).gcd q ∣ a then (1 : ℝ) else 0)
        - (if (m * d).gcd q = 1 then 1 else 0) := by
  have hg0 : 0 < (m * d).gcd q := by
    rcases Nat.eq_zero_or_pos ((m * d).gcd q) with h0 | h0
    · rw [Nat.gcd_eq_zero_iff] at h0
      omega
    · exact h0
  have hp1 : 1 ≤ q / (m * d).gcd q :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hg0
  have h1 := Finset.sum_Ico_eq_sum_range (fun j => K q a (m * d * j)) s
    (s + q / (m * d).gcd q)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := sum_range_rotate (fun j => K q a (m * d * j)) (q / (m * d).gcd q) s hp1
    (fun n => K_progression_periodic q a m d n hq)
  rw [h2] at h1
  exact h1.trans (K_progression_period_sum q a m d hq)

/-- The full-period progression sum has absolute value ≤ 1. -/
lemma abs_K_progression_period_sum_le_one (q a m d : ℕ) (hq : 1 ≤ q) :
    |(if (m * d).gcd q ∣ a then (1 : ℝ) else 0) - (if (m * d).gcd q = 1 then 1 else 0)|
      ≤ 1 := by
  split_ifs <;> simp

/-- A `p`-periodic `g` with `|g| ≤ 1` whose full-period sums equal a constant
`M`, `|M| ≤ 1`, has window sums bounded by `L/p + p`. -/
lemma abs_sum_periodic_Ico_le (g : ℕ → ℝ) (M : ℝ) (p s L : ℕ) (hp : 1 ≤ p)
    (hper : ∀ n, g (n + p) = g n)
    (hM : ∀ s, ∑ n ∈ Finset.Ico s (s + p), g n = M)
    (hM1 : |M| ≤ 1) (hg1 : ∀ n, |g n| ≤ 1) :
    |∑ n ∈ Finset.Ico s (s + L), g n| ≤ ((L / p + p : ℕ) : ℝ) := by
  have hkey : p * (L / p) + L % p = L := Nat.div_add_mod L p
  have hblocks : ∀ t : ℕ, ∑ n ∈ Finset.Ico s (s + p * t), g n = (t : ℝ) * M := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ]
      have hsp := Finset.sum_Ico_consecutive (fun n => g n)
        (m := s) (n := s + p * t) (k := s + (p * t + p)) (by omega) (by omega)
      have hlast : ∑ n ∈ Finset.Ico (s + p * t) (s + (p * t + p)), g n = M := by
        have h := hM (s + p * t)
        rw [Nat.add_assoc] at h
        exact h
      rw [← hsp, ih, hlast, Nat.cast_succ]
      ring
  have hsplit := Finset.sum_Ico_consecutive (fun n => g n)
    (m := s) (n := s + p * (L / p)) (k := s + L) (by omega) (by omega)
  rw [hblocks (L / p)] at hsplit
  have hrem : |∑ n ∈ Finset.Ico (s + p * (L / p)) (s + L), g n|
      ≤ ((Finset.Ico (s + p * (L / p)) (s + L)).card : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun n _ => hg1 n) ?_
    rw [Finset.sum_const, nsmul_one]
  have hcard : (Finset.Ico (s + p * (L / p)) (s + L)).card = L % p := by
    simp
    omega
  have hmod : L % p ≤ p := (Nat.mod_lt L hp).le
  have hnp : 0 ≤ ((L / p : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
  calc |∑ n ∈ Finset.Ico s (s + L), g n|
      = |((L / p : ℕ) : ℝ) * M + ∑ n ∈ Finset.Ico (s + p * (L / p)) (s + L), g n| := by
        rw [← hsplit]
    _ ≤ ((L / p : ℕ) : ℝ) * |M| + ((Finset.Ico (s + p * (L / p)) (s + L)).card : ℝ) := by
        rw [abs_le]
        have hMM := abs_le.mp (le_refl (abs M))
        have hXle : ((L / p : ℕ) : ℝ) * M ≤ ((L / p : ℕ) : ℝ) * |M| :=
          mul_le_mul_of_nonneg_left hMM.2 hnp
        have hXge : -((L / p : ℕ) : ℝ) * M ≤ ((L / p : ℕ) : ℝ) * |M| := by
          have t : -M ≤ |M| := by linarith
          have t2 : ((L / p : ℕ) : ℝ) * (-M) ≤ ((L / p : ℕ) : ℝ) * |M| :=
            mul_le_mul_of_nonneg_left t hnp
          linarith
        have hR := abs_le.mp hrem
        constructor
        · linarith
        · linarith
    _ ≤ ((L / p + p : ℕ) : ℝ) := by
        rw [hcard, Nat.cast_add]
        have h1 : ((L / p : ℕ) : ℝ) * |M| ≤ ((L / p : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hM1 hnp
        have h3 : ((L / p : ℕ) : ℝ) * 1 = ((L / p : ℕ) : ℝ) := by ring
        have h2 : ((L % p : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmod
        linarith

/-- Window sums of the kernel along a progression are bounded by `L/p + p`
where `p = q/gcd(m*d,q)`. -/
lemma abs_K_progression_sum_Ico_le (q a m d s L : ℕ) (hq : 1 ≤ q) :
    |∑ j ∈ Finset.Ico s (s + L), K q a (m * d * j)|
      ≤ ((L / (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) := by
  have hg0 : 0 < (m * d).gcd q := by
    rcases Nat.eq_zero_or_pos ((m * d).gcd q) with h0 | h0
    · rw [Nat.gcd_eq_zero_iff] at h0
      omega
    · exact h0
  have hp1 : 1 ≤ q / (m * d).gcd q :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hg0
  exact abs_sum_periodic_Ico_le (fun j => K q a (m * d * j))
    ((if (m * d).gcd q ∣ a then (1 : ℝ) else 0) - (if (m * d).gcd q = 1 then 1 else 0))
    (q / (m * d).gcd q) s L hp1
    (fun n => K_progression_periodic q a m d n hq)
    (fun s' => K_progression_full_period q a m d s' hq)
    (abs_K_progression_period_sum_le_one q a m d hq)
    (fun n => abs_K_le_one q a (m * d * n))

/-- Abel along a progression: weighted kernel sums along `m*d*j` are bounded by
`(L/p + p)`-times (last weight + variation of the weight). -/
lemma abel_kernel_progression_bound (q a m d : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ)
    (s t : ℕ) (hst : s ≤ t) :
    |∑ j ∈ Finset.Ico s t, K q a (m * d * j) * f j|
      ≤ (((t - s) / (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ)
        * (|f t| + ∑ j ∈ Finset.Ico s t, |f (j + 1) - f j|) := by
  refine abel_bound (fun j => K q a (m * d * j)) f s t hst
    (((t - s) / (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) ?_
  intro k hk1 hk2
  have hks : k = s + (k - s) := by omega
  rw [hks]
  refine le_trans (abs_K_progression_sum_Ico_le q a m d s (k - s) hq) ?_
  have hdiv : (k - s) / (q / (m * d).gcd q) ≤ (t - s) / (q / (m * d).gcd q) :=
    Nat.div_le_div_right (by omega)
  exact Nat.cast_le.mpr (by omega)

/-- Divisor expansion of a weighted beta sum: the divisor sum in `beta` is
swapped outside, leaving inner sums over multiples `d ∣ r` of the window. -/
lemma beta_weighted_divisor_swap (U : ℕ) (f : ℕ → ℝ) (s t : ℕ) (hs : 1 ≤ s) :
    ∑ r ∈ Finset.Ico s t, beta U r * f r
      = ∑ d ∈ Finset.Ico (U + 1) t, ArithmeticFunction.vonMangoldt d
          * ∑ j ∈ (Finset.Ico s t).filter (fun r => d ∣ r), f j := by
  have hdiv : ∀ r ∈ Finset.Ico s t,
      r.divisors.filter (fun d => U < d) = (Finset.Ico (U + 1) t).filter (fun d => d ∣ r) := by
    intro r hr
    refine Finset.ext fun d => ?_
    constructor
    · intro h
      obtain ⟨hd, hU⟩ := Finset.mem_filter.mp h
      obtain ⟨hdv, hrpos⟩ := Nat.mem_divisors.mp hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hdv⟩
      · omega
      · have hle : d ≤ r := Nat.le_of_dvd (by omega) hdv
        have hrlt : r < t := (Finset.mem_Ico.mp hr).2
        omega
    · intro h
      obtain ⟨hico, hdv⟩ := Finset.mem_filter.mp h
      obtain ⟨hU, hlt⟩ := Finset.mem_Ico.mp hico
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, by
        have hsle : s ≤ r := (Finset.mem_Ico.mp hr).1
        omega⟩, hU⟩
  rw [Finset.sum_congr rfl (fun r (hr : r ∈ Finset.Ico s t) => by
    rw [show beta U r = ∑ d ∈ r.divisors.filter (fun d => U < d),
      ArithmeticFunction.vonMangoldt d from rfl, Finset.sum_mul, hdiv r hr])]
  conv_lhs => simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have hperd : ∀ d ∈ Finset.Ico (U + 1) t,
      (∑ x ∈ Finset.Ico s t,
          (if d ∣ x then ArithmeticFunction.vonMangoldt d * f x else 0))
        = ArithmeticFunction.vonMangoldt d
            * ∑ j ∈ (Finset.Ico s t).filter (fun j => d ∣ j), f j := by
    intro d hd
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hperd]

/-! ### Putting the layers together: beta-weighted window bounds

The divisor expansion of `beta` meets the Abel engine: inside each divisor
class `d ∣ r` the kernel runs along the progression `m*d*j`, whose window sums
are bounded by `(L/p + p)` with `p = q/gcd(m*d, q)`. -/

/-- For `d ≥ 1`, `a ≤ d * ((a + d - 1) / d)` (ceil upper bound). -/
lemma le_mul_ceil_div (d a : ℕ) (hd : 1 ≤ d) :
    a ≤ d * ((a + d - 1) / d) := by
  have hle := (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)).mp
    (le_refl ((a + d - 1) / d))
  omega

/-- Parametrisation: the multiples of `d` in the window `[s, t)` are exactly
`d * j` with `j` in the ceil-division window `[⌈s/d⌉, ⌈t/d⌉)`. -/
lemma sum_filter_dvd_param (d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℝ) (s t : ℕ)
    (hst : s ≤ t) :
    ∑ r ∈ (Finset.Ico s t).filter (fun r => d ∣ r), f r
      = ∑ j ∈ Finset.Ico ((s + d - 1) / d) ((t + d - 1) / d), f (d * j) := by
  have hinj : ∀ a b : ℕ, d * a = d * b → a = b :=
    fun a b h => (Nat.mul_right_inj (by omega)).mp h
  have hW : (Finset.Ico s t).filter (fun r => d ∣ r)
      = (Finset.Ico ((s + d - 1) / d) ((t + d - 1) / d)).image (fun j => d * j) := by
    refine Finset.ext fun r => ?_
    constructor
    · intro h
      obtain ⟨hr, hdv⟩ := Finset.mem_filter.mp h
      have hrd : d * (r / d) = r := Nat.mul_div_cancel' hdv
      refine Finset.mem_image.mpr ⟨r / d, ?_, hrd⟩
      have hrs : s ≤ r := (Finset.mem_Ico.mp hr).1
      have hrt : r < t := (Finset.mem_Ico.mp hr).2
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)]
        omega
      · rw [Nat.lt_div_iff_mul_lt (by omega : 0 < d)]
        have hdm : (r / d) * d ≤ r := Nat.div_mul_le_self r d
        omega
    · intro h
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp h
      have hsl : (s + d - 1) / d ≤ j := (Finset.mem_Ico.mp hj).1
      have htl : j < (t + d - 1) / d := (Finset.mem_Ico.mp hj).2
      have hlo : s ≤ d * j := by
        have hsle : s ≤ d * ((s + d - 1) / d) := le_mul_ceil_div d s hd
        exact le_trans hsle (Nat.mul_le_mul_left d hsl)
      have hhi : d * j < t := by
        have hjle : j + 1 ≤ (t + d - 1) / d := by omega
        have h1 : d * j + d ≤ d * ((t + d - 1) / d) := by
          calc d * j + d = d * (j + 1) := by rw [Nat.mul_succ]
            _ ≤ d * ((t + d - 1) / d) := Nat.mul_le_mul_left d hjle
        have h2 : (t + d - 1) / d * d ≤ t + d - 1 := Nat.div_mul_le_self (t + d - 1) d
        have h3 : d * ((t + d - 1) / d) = (t + d - 1) / d * d := Nat.mul_comm _ _
        rw [h3] at h1
        omega
      rw [← hje]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, Nat.dvd_mul_right d j⟩
  rw [hW, Finset.sum_image (f := f) (g := fun j => d * j)
    (fun a _ b _ hab => hinj a b hab)]


/-- The kernel sum over the multiples of `d` inside a window, bounded by the
progression window estimate. -/
lemma beta_inner_kernel_bound (q a m d s t : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hst : s ≤ t) :
    |∑ j ∈ (Finset.Ico s t).filter (fun r => d ∣ r), K q a (m * j)|
      ≤ ((((t + d - 1) / d - (s + d - 1) / d) /
            (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) := by
  let sl := (s + d - 1) / d
  let tl := (t + d - 1) / d
  let L := tl - sl
  have hsl : sl ≤ tl := by dsimp [sl, tl]; exact Nat.div_le_div_right (by omega)
  have hlen : sl + L = tl := by dsimp [L]; exact Nat.add_sub_of_le hsl
  rw [sum_filter_dvd_param d hd (fun j => K q a (m * j)) s t hst]
  change |∑ j ∈ Finset.Ico sl tl, K q a (m * (d * j))| ≤ _
  have hconv :
      (∑ j ∈ Finset.Ico sl (sl + L), K q a (m * (d * j)))
      = ∑ j ∈ Finset.Ico sl (sl + L), K q a (m * d * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Nat.mul_assoc]
  calc
    |∑ j ∈ Finset.Ico sl tl, K q a (m * (d * j))|
        = |∑ j ∈ Finset.Ico sl (sl + L), K q a (m * (d * j))| := by rw [hlen]
    _ = |∑ j ∈ Finset.Ico sl (sl + L), K q a (m * d * j)| := by rw [hconv]
    _ ≤ (((L / (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ)) :=
      abs_K_progression_sum_Ico_le q a m d sl L hq
    _ = ((((t + d - 1) / d - (s + d - 1) / d) /
            (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) := by rfl


set_option maxHeartbeats 1500000 in
/-- Assembling the layers: the beta-weighted kernel window sum is bounded by an
explicit divisor-mass budget. This is the `O(Q · Σ_h B_h)`-shaped estimate the
brief needs, before the final Möbius cancellation in the `m` direction. -/
lemma beta_kernel_window_bound (q a m U s t : ℕ) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hU : 1 ≤ U) (hst : s ≤ t) :
    |∑ r ∈ Finset.Ico s t, beta U r * K q a (m * r)|
      ≤ ∑ d ∈ Finset.Ico (U + 1) t, ArithmeticFunction.vonMangoldt d *
          ((((t + d - 1) / d - (s + d - 1) / d) /
              (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) := by
  rw [beta_weighted_divisor_swap U (fun r => K q a (m * r)) s t hs]
  calc
    |∑ d ∈ Finset.Ico (U + 1) t, ArithmeticFunction.vonMangoldt d
          * ∑ j ∈ (Finset.Ico s t).filter (fun r => d ∣ r), K q a (m * j)|
        ≤ ∑ d ∈ Finset.Ico (U + 1) t,
            |ArithmeticFunction.vonMangoldt d
              * ∑ j ∈ (Finset.Ico s t).filter (fun r => d ∣ r), K q a (m * j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.Ico (U + 1) t, ArithmeticFunction.vonMangoldt d
          * |∑ j ∈ (Finset.Ico s t).filter (fun r => d ∣ r), K q a (m * j)| := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ d ∈ Finset.Ico (U + 1) t, ArithmeticFunction.vonMangoldt d *
          ((((t + d - 1) / d - (s + d - 1) / d) /
              (q / (m * d).gcd q) + q / (m * d).gcd q : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := by
        have : U + 1 ≤ d := (Finset.mem_Ico.mp hd).1
        omega
      exact mul_le_mul_of_nonneg_left
        (beta_inner_kernel_bound q a m d s t hq hd1 hst)
        ArithmeticFunction.vonMangoldt_nonneg


/-! ### Dyadic-block structure of the balanced cells

Purely structural: `left n` is the largest power of two `≤ n-1`, so `n-1 < 2·left n`.
Consequently a balanced cell `balOf N c₀ C₀ (left m) (left r)` pins both `m` and `r`
inside `[c₀√N, 2·C₀√N]` up to the `+1` from `left`. This is the elementary
scaffolding on which a Vaughan-style cancellation in the `m` direction would sit. -/

/-- For `n ≥ 2`, `n - 1 < 2 * left n` (the block ceiling). -/
lemma pred_lt_two_mul_left (n : ℕ) (hn : 2 ≤ n) : n - 1 < 2 * left n := by
  have hne : n - 1 ≠ 0 := by omega
  have hlt : Nat.log 2 (n - 1) < Nat.log 2 (n - 1) + 1 := by omega
  have hp := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) hne).mp hlt
  unfold left
  rw [Nat.pow_succ] at hp
  rwa [Nat.mul_comm] at hp

/-- `left n ≥ 1` always. -/
lemma one_le_left (n : ℕ) : 1 ≤ left n := Nat.succ_le_of_lt (left_pos n)

/-- If `c₀√N ≤ left m` then `c₀√N ≤ m` (from `left m ≤ m` for `m ≥ 1`). -/
lemma bal_lower_to_m (N c₀ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (h : c₀ * Real.sqrt N ≤ (left m : ℝ)) : c₀ * Real.sqrt N ≤ (m : ℝ) := by
  have hle : (left m : ℝ) ≤ (m : ℝ) := by exact_mod_cast left_le m hm
  exact le_trans h hle

/-- If `left m ≤ C₀√N` then `m ≤ 2 * C₀√N + 1` (from `m - 1 < 2 left m`). -/
lemma bal_upper_to_m (N C₀ : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hC₀ : 0 ≤ C₀) (h : (left m : ℝ) ≤ C₀ * Real.sqrt N) :
    (m : ℝ) ≤ 2 * C₀ * Real.sqrt N + 1 := by
  have hlt0 : m - 1 < 2 * left m := pred_lt_two_mul_left m hm
  have hle_nat : m ≤ 2 * left m := by omega
  have hleR : (m : ℝ) ≤ 2 * (left m : ℝ) := by exact_mod_cast hle_nat
  have hleC : (left m : ℝ) ≤ C₀ * Real.sqrt N := h
  nlinarith [Real.sqrt_nonneg N]


/-- If `left r ≤ C₀√N` then `r ≤ 2 C₀√N` (same as for `m`). -/
lemma bal_upper_to_r (N C₀ : ℝ) (r : ℕ) (hr : 2 ≤ r)
    (h : (left r : ℝ) ≤ C₀ * Real.sqrt N) :
    (r : ℝ) ≤ 2 * C₀ * Real.sqrt N := by
  have hlt0 : r - 1 < 2 * left r := pred_lt_two_mul_left r hr
  have hle_nat : r ≤ 2 * left r := by omega
  have hleR : (r : ℝ) ≤ 2 * (left r : ℝ) := by exact_mod_cast hle_nat
  nlinarith

/-- A balanced cell pins both coordinates: `c₀√N ≤ m, r ≤ 2 C₀√N`, provided
`m, r ≥ 2`. -/
lemma balCell_bounds (N c₀ C₀ : ℝ) (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : balCell N c₀ C₀ m r) :
    c₀ * Real.sqrt N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * C₀ * Real.sqrt N + 1 ∧
    c₀ * Real.sqrt N ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * C₀ * Real.sqrt N + 1 := by
  rcases h with ⟨hmlo, hmhi, hrlo, hrhi⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact bal_lower_to_m N c₀ m (by omega) hmlo
  · have hC₀ : 0 ≤ C₀ := by
      have hleft : (1 : ℝ) ≤ (left m : ℝ) := by exact_mod_cast one_le_left m
      have hsqrt : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
      nlinarith [le_trans hleft hmhi]
    exact bal_upper_to_m N C₀ m hm hC₀ hmhi
  · have hle : (left r : ℝ) ≤ (r : ℝ) := by exact_mod_cast left_le r (by omega)
    exact le_trans hrlo hle
  · exact le_trans (bal_upper_to_r N C₀ r hr hrhi) (by linarith)


/-! ### An unconditional elementary bound on the balanced β-mass

This is deliberately weaker than the research-level target `N / (log N)^A`: it is
`O(Q · N · log N)`, obtained with `β ≤ log` and dyadic counting only. Its purpose is
to isolate exactly the gap — a factor `log^{A+1}` of cancellation in the `m` direction
(Vaughan's hyperbolic identity) is still needed, and is NOT claimed here. -/

/-- Each `β_U(r) ≤ log N` when `r ≤ N` (and `2 ≤ r`). -/
lemma beta_le_log_of_le (U r N : ℕ) (hr2 : 2 ≤ r) (hrN : r ≤ N) :
    beta U r ≤ Real.log (N : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr2)
  exact le_trans (beta_le_log U r)
    (Real.log_le_log hrpos (by exact_mod_cast hrN))

/-- For `N ≥ 1`, `sqrt N ≤ N`. -/
lemma sqrt_le_self_nat (N : ℕ) : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
  have hNN_nat : N ≤ N * N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · exact Nat.le_mul_of_pos_right N hpos
  have hNN : (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hNN_nat
  have h : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * (N : ℝ)) :=
    Real.sqrt_le_sqrt hNN
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg N)] at h


/-- The balanced β-mass over one `m` is bounded by `(N/m) * log N`, because each
`β_U(r) ≤ log N` and there are at most `N/m + 1` values of `r ≤ N/m`. -/
lemma mass_per_m_bound (U N m : ℕ) (hN : 1 ≤ N) :
    (∑ r ∈ Finset.Ioc U (N / m), beta U r) ≤ ((N / m + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h_each : ∀ r ∈ Finset.Ioc U (N / m), beta U r ≤ Real.log (N : ℝ) := by
    intro r hr
    have hrN : r ≤ N := le_trans (Finset.mem_Ioc.mp hr).2 (Nat.div_le_self N m)
    rcases Nat.eq_zero_or_pos r with r0 | rpos
    · subst r
      simp [beta, hlog_nonneg]
    · have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast rpos
      have hrlog := beta_le_log U r
      have hrlogN : Real.log (r : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hrpos' (by exact_mod_cast hrN)
      exact le_trans hrlog hrlogN
  have h := Finset.sum_le_card_nsmul (Finset.Ioc U (N / m)) (fun r => beta U r)
    (Real.log (N : ℝ)) h_each
  have hcard_nat : (Finset.Ioc U (N / m)).card ≤ N / m + 1 := by simp; omega
  have hcard : ((Finset.Ioc U (N / m)).card : ℝ) ≤ ((N / m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  simp only [nsmul_eq_mul] at h
  calc
    ∑ r ∈ Finset.Ioc U (N / m), beta U r
        ≤ ((Finset.Ioc U (N / m)).card : ℝ) * Real.log (N : ℝ) := h
    _ ≤ ((N / m + 1 : ℕ) : ℝ) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcard hlog_nonneg


/-- **Elementary (unconditional) bound on the balanced β-mass.**

With `U = ⌊N^{ε/8}⌋₊` and dyadic counting only (no prime-distribution input), the
triple mass is at most `Q · (N+1) · (N/U + 1) · log N`. This is strictly weaker than the
research target `C·N/(log N)^A`; the missing `log^{A+1}` cancellation in `m` is exactly
what Vaughan's hyperbolic identity supplies and is NOT claimed here. -/
lemma elementary_mass_bound (U Q N : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hU : 1 ≤ U) :
    (∑ q ∈ Finset.Ioc Q (2 * Q),
      ∑ m ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc U (N / m), beta U r)
      ≤ ((Q : ℝ) * ((N - U + 1 : ℕ) : ℝ)) *
          (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hm_each : ∀ m ∈ Finset.Ioc U N,
      (∑ r ∈ Finset.Ioc U (N / m), beta U r) ≤ ((N / m + 1 : ℕ) : ℝ) * Real.log (N : ℝ) :=
    fun m _ => mass_per_m_bound U N m hN
  have hNdivU : ∀ m ∈ Finset.Ioc U N, N / m ≤ N / U := by
    intro m hm
    exact Nat.div_le_div_left (Finset.mem_Ioc.mp hm).1.le hU
  have hm_each' : ∀ m ∈ Finset.Ioc U N,
      (∑ r ∈ Finset.Ioc U (N / m), beta U r) ≤ ((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
    intro m hm
    refine le_trans (hm_each m hm) ?_
    have hdiv : ((N / m + 1 : ℕ) : ℝ) ≤ ((N / U + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (hNdivU m hm))
    exact mul_le_mul_of_nonneg_right hdiv hlog
  have hq_inner : ∀ q ∈ Finset.Ioc Q (2 * Q),
      (∑ m ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc U (N / m), beta U r)
        ≤ ((N - U + 1 : ℕ) : ℝ) * (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
    intro q _
    have h := Finset.sum_le_card_nsmul (Finset.Ioc U N)
      (fun m => ∑ r ∈ Finset.Ioc U (N / m), beta U r)
      (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) hm_each'
    have hcard : ((Finset.Ioc U N).card : ℝ) ≤ ((N - U + 1 : ℕ) : ℝ) := by
      have : (Finset.Ioc U N).card = N - U := by simp
      rw [this]
      exact_mod_cast (Nat.le_succ (N - U))
    simp only [nsmul_eq_mul] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hlog))
  have hout := Finset.sum_le_card_nsmul (Finset.Ioc Q (2 * Q))
    (fun q => ∑ m ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc U (N / m), beta U r)
    (((N - U + 1 : ℕ) : ℝ) * (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ))) hq_inner
  have hcardQ : ((Finset.Ioc Q (2 * Q)).card : ℝ) ≤ (Q : ℝ) := by
    have hnat : (Finset.Ioc Q (2 * Q)).card ≤ Q := by
      simp
      omega
    exact_mod_cast hnat
  simp only [nsmul_eq_mul] at hout
  calc
    (∑ q ∈ Finset.Ioc Q (2 * Q), ∑ m ∈ Finset.Ioc U N, ∑ r ∈ Finset.Ioc U (N / m), beta U r)
        ≤ ((Finset.Ioc Q (2 * Q)).card : ℝ) *
            (((N - U + 1 : ℕ) : ℝ) * (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ))) := hout
    _ ≤ (Q : ℝ) * (((N - U + 1 : ℕ) : ℝ) * (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hcardQ (mul_nonneg (by positivity) (mul_nonneg (by positivity) hlog))
    _ = ((Q : ℝ) * ((N - U + 1 : ℕ) : ℝ)) *
          (((N / U + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) := by ring



/-! ### Layer 7: the exact Möbius–beta convolution completion

`beta V` is the divisor-truncated von Mangoldt sum `ζ * Λ_{>V}`.  Hence its
Dirichlet convolution with `μ` collapses exactly to the truncated von Mangoldt
function: `μ * beta V = Λ_{>V}`.  Pointwise this says

  `Σ_{m | n} μ(m) · beta V (n / m) = if V < n then Λ n else 0`.

This is the analytic heart of the hyperbola completion: the signed `μ(m)β(r)`
weights, when completed over all divisors of `n = mr`, leave precisely the von
Mangoldt function.  It is proved with **no prime-distribution input** — only the
standard identity `μ * ζ = 1` in Mathlib.
-/

/-- The truncated von Mangoldt function `Λ_{>V}(n) = Λ n` if `V < n`, else `0`,
    packaged as an arithmetic function. -/
noncomputable def lamTrunc (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

/-- `beta V` packaged as an arithmetic function (the `f 0 = 0` field holds since
    `0.divisors = ∅`). -/
noncomputable def betaAF (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => beta V r, by simp [beta]⟩

/-- `beta V = Λ_{>V} * ζ` as arithmetic functions: the divisor-truncated von
    Mangoldt sum is the zeta-convolution of the truncated von Mangoldt function. -/
lemma betaAF_eq_lamTrunc_mul_zeta (V : ℕ) : betaAF V = (lamTrunc V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  ext r
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  change (∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d) =
         ∑ i ∈ r.divisors, (if V < i then ArithmeticFunction.vonMangoldt i else 0)
  rw [Finset.sum_filter]

/-- **Möbius–beta convolution completion**: `μ * beta V = Λ_{>V}`. -/
lemma mu_mul_betaAF (V : ℕ) : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (betaAF V)) = lamTrunc V := by
  rw [betaAF_eq_lamTrunc_mul_zeta V]
  calc
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (lamTrunc V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamTrunc V) := by
          rw [mul_comm (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (lamTrunc V)]
    _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * lamTrunc V := by rw [mul_assoc]
    _ = lamTrunc V := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]

/-- Pointwise completion identity: the full `μ`–`beta` convolution over the
    divisors of `n` is exactly the truncated von Mangoldt function. -/
lemma completion_pointwise (V n : ℕ) :
    (∑ m ∈ n.divisors, (ArithmeticFunction.moebius m : ℝ) * beta V (n / m)) =
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (mu_mul_betaAF V)
  rw [ArithmeticFunction.mul_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (fun i j => ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) i) * betaAF V j)] at h
  simpa [lamTrunc, betaAF] using h


/-! ### Layer 8: the Vaughan Type-I/II split of `beta`

The completion identity of Layer 7 is the analytic heart, but its remaining
Λ-sum is governed by prime distribution in arithmetic progressions (Siegel–
Walfisz / Bombieri–Vinogradov / Elliott–Halberstam), which Mathlib does **not**
provide at the strength `2Q ≤ N^(1−ε)`.  This layer records the standard
Vaughan decomposition of the weight itself:

  `β_V(r) = log r − Σ_{d | r, d ≤ V} Λ(d)`,

i.e. a "log" main part plus a divisor sum over **small** divisors `d ≤ V`.
This is the Type-I/II split that Vaughan's identity exploits; with `V = U =
N^(ε/8)` the small-divisor part is a short-range convolution.
-/

/-- Small-divisor part of the Vaughan split: `Σ_{d | r, d ≤ V} Λ(d)`. -/
noncomputable def betaSmall (V r : ℕ) : ℝ :=
  ∑ d ∈ r.divisors.filter (fun d => d ≤ V), ArithmeticFunction.vonMangoldt d

/-- **Vaughan split**: `β_V(r) = log r − betaSmall V r`. -/
lemma beta_eq_log_sub_betaSmall (V r : ℕ) :
    beta V r = Real.log (r : ℝ) - betaSmall V r := by
  unfold beta betaSmall
  rw [← ArithmeticFunction.vonMangoldt_sum (n := r)]
  have hpart := Finset.sum_filter_add_sum_filter_not r.divisors (fun d => d ≤ V)
    (fun d => ArithmeticFunction.vonMangoldt d)
  have hnot : r.divisors.filter (fun d => ¬ d ≤ V) = r.divisors.filter (fun d => V < d) := by
    ext d; simp [not_le]
  rw [hnot] at hpart
  linarith

/-- The small-divisor part is nonnegative. -/
lemma betaSmall_nonneg (V r : ℕ) : 0 ≤ betaSmall V r := by
  unfold betaSmall
  exact Finset.sum_nonneg (fun d _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- `betaSmall` is bounded above by `log r`, hence by the full `beta V r`
    plus that bound.  Consequence: `beta V r + betaSmall V r = log r`. -/
lemma beta_add_betaSmall (V r : ℕ) : beta V r + betaSmall V r = Real.log (r : ℝ) := by
  rw [beta_eq_log_sub_betaSmall V r]
  ring

/-- Trivial bound on the small-divisor part: it is at most `log r`
    (all terms nonnegative and the full divisor sum is `log r`). -/
lemma betaSmall_le_log (V r : ℕ) : betaSmall V r ≤ Real.log (r : ℝ) := by
  have hsum := ArithmeticFunction.vonMangoldt_sum (n := r)
  unfold betaSmall
  -- small-divisor sum ≤ full divisor sum (nonnegative terms, subset)
  have hsub : r.divisors.filter (fun d => d ≤ V) ⊆ r.divisors := by
    intro d hd; exact (Finset.mem_filter.mp hd).1
  have hle : (∑ d ∈ r.divisors.filter (fun d => d ≤ V), ArithmeticFunction.vonMangoldt d) ≤
      ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro d hd₁ hd₂
      exact ArithmeticFunction.vonMangoldt_nonneg)
  rw [hsum] at hle
  exact hle



/-! ### Layer 9: complementary completion and hyperbola boundary cancellation -/

/-- betaSmall packaged as an arithmetic function. -/
noncomputable def betaSmallAF (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => betaSmall V r, by simp [betaSmall]⟩

/-- The complementary truncation Λ_{≤V}(n) = Λ n if n ≤ V else 0. -/
noncomputable def lamTruncLe (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

lemma betaSmallAF_eq_log_sub_betaAF (V : ℕ) :
    betaSmallAF V = ArithmeticFunction.log - betaAF V := by
  ext n
  change betaSmall V n = Real.log (n : ℝ) - beta V n
  have h := beta_add_betaSmall V n
  linarith

lemma mu_mul_betaSmallAF (V : ℕ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * betaSmallAF V = lamTruncLe V := by
  rw [betaSmallAF_eq_log_sub_betaAF V]
  rw [mul_sub]
  rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
  rw [mu_mul_betaAF V]
  ext n
  change ArithmeticFunction.vonMangoldt n -
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0)
  by_cases h : n ≤ V
  · simp [h, not_lt.mpr h]
  · have hv : V < n := Nat.lt_of_not_ge h
    simp [h, hv]

lemma completion_pointwise_small (V n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * betaSmall V (n / d)) =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (mu_mul_betaSmallAF V)
  rw [ArithmeticFunction.mul_apply] at h
  rw [Nat.sum_divisorsAntidiagonal (fun i j =>
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) i) * betaSmallAF V j)] at h
  simpa [lamTruncLe, betaSmallAF] using h

lemma mu_betaSmall_hyperbola_vanish (U V m r : ℕ)
    (hVU : V ≤ U * U) (hm : U < m) (hr : U < r) :
    (∑ d ∈ (m * r).divisors,
        (ArithmeticFunction.moebius d : ℝ) * betaSmall V ((m * r) / d)) = 0 := by
  rw [completion_pointwise_small V (m * r)]
  have hrpos : 0 < r := lt_of_le_of_lt (Nat.zero_le U) hr
  have hmul : U * U < m * r := by
    calc
      U * U ≤ U * r := Nat.mul_le_mul_left U (Nat.le_of_lt hr)
      _ < m * r := Nat.mul_lt_mul_of_pos_right hm hrpos
  have hgt : V < m * r := lt_of_le_of_lt hVU hmul
  simp [hgt]



/-! ### Layer 10: Elliott–Halberstam as an explicit hypothesis implies the frozen task

We introduce the Elliott–Halberstam conjecture as an **explicit proposition parameter**,
not an axiom: every theorem below is of the form `EH → frozen statement`, hence remains
in the axiomatics `[propext, choice, Quot.sound]`.

The hypothesis is the hyperbolic-weight EH bound: for the single-modulus count
`T(q,a) = Σ_m μ(m) Σ_{r∈cell(m)} β_U(r) K_q(a)(mr)`, the *sum of absolute values*
`Σ_q |T(q,a_q)|` is `O(N/log^A N)`. This is strictly stronger than the frozen statement,
whose left side is `|Σ_q c_q T(q,a_q)|` with `|c_q| ≤ 1`; the triangle inequality gives
`|Σ_q c_q T(q,a_q)| ≤ Σ_q |T(q,a_q)|`.
-/

/-- The single-modulus weighted count `T(q,a)` of the frozen statement. -/
noncomputable def T (U N q a : ℕ) (cell : ℕ → ℕ → Prop) : ℝ :=
  ∑ m ∈ Finset.Ioc U N, ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
    ∑ r ∈ (Finset.Ioc U (N / m)).filter (fun r => cell m r),
      beta U r * K q a (m * r)

/-- `hyperbolaSum` unfolds as the `c`-weighted sum of `T(q,a(q))`. -/
lemma hyperbolaSum_eq_sum_T (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ)
    (cell : ℕ → ℕ → Prop) :
    hyperbolaSum Q U N c a cell =
      ∑ q ∈ Finset.Ioc Q (2 * Q), c q * T U N q (a q) cell := by
  rfl

/-- **Elliott–Halberstam hypothesis** for the hyperbolic Vaughan weight, in the
    "independent residue class" form: `Σ_q |T(q,a_q)| ≤ C·N/(log N)^A`. -/
def EHHyperbola : Prop :=
  ∀ ε A c₀ C₀ : ℝ, 0 < ε → ε < 1 → 0 < A → 0 < c₀ → c₀ < C₀ →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 0 < Q →
    2 * (Q : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
    ∀ a : ℕ → ℕ, (∀ q ∈ Finset.Ioc Q (2 * Q), (a q).Coprime q) →
      (∑ q ∈ Finset.Ioc Q (2 * Q),
        |T ⌊(N : ℝ) ^ (ε / 8)⌋₊ N q (a q) (balCell N c₀ C₀)|)
        ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

/-- Triangle inequality: the frozen signed sum is at most the EH sum. -/
lemma hyperbolaSum_le_EHsum (Q U N : ℕ) (c : ℕ → ℝ) (a : ℕ → ℕ)
    (cell : ℕ → ℕ → Prop) (hc : ∀ q ∈ Finset.Ioc Q (2 * Q), |c q| ≤ 1) :
    |hyperbolaSum Q U N c a cell| ≤
      ∑ q ∈ Finset.Ioc Q (2 * Q), |T U N q (a q) cell| := by
  rw [hyperbolaSum_eq_sum_T]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [abs_mul]
  simpa using (mul_le_mul_of_nonneg_right (hc q hq) (abs_nonneg (T U N q (a q) cell)))

/-- **EH implies the frozen task.** -/
theorem eh_implies_frozen (hEH : EHHyperbola) :
let K := fun (q a n : ℕ) => (if n%q=a%q then (1 : ℝ) else 0) -
      (if n.Coprime q then (1 : ℝ)/(q.totient : ℝ) else 0)
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
    ∀ ε A c₀ C₀ : ℝ, 0<ε → ε<1 → 0<A → 0<c₀ → c₀<C₀ →
      ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 4≤N₀ ∧ ∀ N≥N₀, ∀ Q : ℕ, 0<Q →
      2*(Q : ℝ)≤(N : ℝ)^(1-ε) → ∀ (a : ℕ → ℕ) (c : ℕ → ℝ), (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q ∧ |c q| ≤ 1) →
      let U := ⌊(N : ℝ)^(ε/8)⌋₊
      let left := fun n : ℕ => 2^(Nat.log 2 (n-1))
      let bal := fun (M R : ℕ) => c₀*Real.sqrt N ≤ (M : ℝ) ∧ (M : ℝ) ≤ C₀*Real.sqrt N ∧
        c₀*Real.sqrt N ≤ (R : ℝ) ∧ (R : ℝ) ≤ C₀*Real.sqrt N
      let cell := fun m r : ℕ => let M := left m; let R := left r; bal M R
      |∑ q ∈ Finset.Ioc Q (2*Q), c q * ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
        ∑ r ∈ (Finset.Ioc U (N/m)).filter (fun r => cell m r), β U r*K q (a q) (m*r)| ≤
        C*(N : ℝ)/(Real.log (N : ℝ))^A := by
  intro Kloc βloc ε A c₀ C₀ hε hε₁ hA hc₀ hc₀C₀
  obtain ⟨C, hC, N₀, hN₀, hEH⟩ := hEH ε A c₀ C₀ hε hε₁ hA hc₀ hc₀C₀
  refine ⟨C, hC, N₀, hN₀, ?_⟩
  intro N hN Q hQ hQ' a c ha
  have htri := hyperbolaSum_le_EHsum Q ⌊(N : ℝ) ^ (ε / 8)⌋₊ N c a
    (balCell N c₀ C₀) (fun q hq => (ha q hq).2)
  have hEH' := hEH N hN Q hQ hQ' a (fun q hq => (ha q hq).1)
  simpa [hyperbolaSum, T, beta, VaughanHyperbola.K, Kloc, βloc, balCell, balOf, left]
    using (le_trans htri hEH')

end VaughanHyperbola

