/-
# Perron truncation: the arithmetic layer of
  `L-twin-primes-vaughan-perron-weighted-rectangle-error`

The frozen statement asks for a constant `C > 0` such that, uniformly in
`N M R T` and coefficients `a`, the truncated Perron integral

  `(1/(2π)) ∫_(-T)^T Σ_b a_b · X^s / s  dt`,  `s = σ + i t`,  `σ = 1/log N`, `X = N + 1/2`

approximates the restricted sum `Σ_{b₁b₂ ≤ N} a_b` up to `C·N/T·Σ‖a_b‖`.

This file isolates everything that is *not* complex analysis:

* `X/(b₁b₂) > 1` exactly when `b₁b₂ ≤ N`  (`one_lt_X_div_iff`);
* the distance `|log (X/b)|` is at least `1/(2N+2)` on both sides
  (`log_lower_of_le`, `log_upper_of_le`);
* `σ = 1/log N ≥ 1/(2N+2)`, hence `min σ |log Y| ≥ 1/(2N+2)`
  (`sigma_lower`, `min_sigma_log_lower`);
* the **reduction**: if each single kernel is within `C₀·N/T` of its
  indicator, then the weighted sum is within `C₀·N/T·Σ‖a_b‖`
  (`rectangle_error_of_pointwise`).

The remaining analytic input (the Perron truncation estimate itself) enters as
the explicit hypothesis `hker`; it is the only missing piece.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace PerronWindow

/-- `X = N + 1/2`, the shifted abscissa of the frozen statement. -/
noncomputable def X (N : ℕ) : ℝ := (N : ℝ) + 1 / 2

/-- `σ = 1 / log N`. -/
noncomputable def sigma (N : ℕ) : ℝ := 1 / Real.log (N : ℝ)

lemma X_pos (N : ℕ) : 0 < X N := by
  unfold X
  positivity

lemma sigma_pos {N : ℕ} (hN : 3 ≤ N) : 0 < sigma N := by
  unfold sigma
  have : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  positivity

/-- `log (1 + t) ≥ t/(1 + t)` for `t > 0`. -/
lemma log_one_add_ge {t : ℝ} (ht : 0 < t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have hpos : (0 : ℝ) < 1 + t := by linarith
  have hne : (1 + t) ≠ 0 := ne_of_gt hpos
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 + t) by positivity)
  have h1 : Real.log (1 / (1 + t)) = -Real.log (1 + t) := by
    rw [Real.log_div one_ne_zero hne, Real.log_one]
    ring
  have h2 : 1 / (1 + t) - 1 = -(t / (1 + t)) := by
    field_simp
    ring
  rw [h1, h2] at h
  linarith [h]

/-! ### The indicator is the sign of `log (X / b)` -/

/-- For a positive `b`, `X / b > 1` holds exactly when `b ≤ N`.

Since `X = N + 1/2`, the threshold sits strictly between the integers `N` and
`N + 1`, so no rounding is lost. -/
theorem one_lt_X_div_iff {N b : ℕ} (hb : 0 < b) :
    1 < X N / (b : ℝ) ↔ b ≤ N := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [X, lt_div_iff₀ hbR]
  constructor
  · intro h
    have hb_lt : (b : ℝ) < (N : ℝ) + 1 := by linarith
    have : b < N + 1 := by exact_mod_cast hb_lt
    omega
  · intro h
    have hle : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    linarith

/-- On the `b ≤ N` side the logarithm is bounded below by `1/(2N+2)`. -/
theorem log_lower_of_le {N b : ℕ} (hb : 0 < b) (h : b ≤ N) :
    1 / (2 * (N : ℝ) + 2) ≤ Real.log (X N / (b : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hNpos : 0 < N := lt_of_lt_of_le hb h
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hY : 1 + 1 / (2 * (N : ℝ)) ≤ X N / (b : ℝ) := by
    rw [X, le_div_iff₀ hbR]
    have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    calc (1 + 1 / (2 * (N : ℝ))) * (b : ℝ)
        ≤ (1 + 1 / (2 * (N : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hbN (by positivity)
      _ = (N : ℝ) + 1 / 2 := by
          field_simp
          try ring
  have hstep : Real.log (1 + 1 / (2 * (N : ℝ))) ≤ Real.log (X N / (b : ℝ)) :=
    Real.log_le_log (by positivity) hY
  have hge : 1 / (2 * (N : ℝ) + 1) ≤ Real.log (1 + 1 / (2 * (N : ℝ))) := by
    have ht : 0 < 1 / (2 * (N : ℝ)) := by positivity
    have h := log_one_add_ge ht
    have heq : (1 / (2 * (N : ℝ))) / (1 + 1 / (2 * (N : ℝ)))
        = 1 / (2 * (N : ℝ) + 1) := by
      field_simp
      try ring
    linarith [h, heq]
  have hcmp : 1 / (2 * (N : ℝ) + 2) ≤ 1 / (2 * (N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- On the `N < b` side the logarithm is at most `-1/(2N+2)`. -/
theorem log_upper_of_le {N b : ℕ} (hb : 0 < b) (h : N + 1 ≤ b) :
    Real.log (X N / (b : ℝ)) ≤ -(1 / (2 * (N : ℝ) + 2)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hge : ((N : ℝ) + 1) ≤ (b : ℝ) := by
    have h' : ((N + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    simpa using h'
  have hYpos : 0 < X N / (b : ℝ) := by
    unfold X
    positivity
  have hden : (0 : ℝ) < 2 * (N : ℝ) + 2 := by positivity
  have hnonneg : 0 ≤ 1 - 1 / (2 * (N : ℝ) + 2) := by
    have : 1 / (2 * (N : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    linarith
  have hkey : (1 - 1 / (2 * (N : ℝ) + 2)) * ((N : ℝ) + 1) = (N : ℝ) + 1 / 2 := by
    field_simp
    ring
  have hY : X N / (b : ℝ) ≤ 1 - 1 / (2 * (N : ℝ) + 2) := by
    rw [X, div_le_iff₀ hbR]
    calc (N : ℝ) + 1 / 2
        = (1 - 1 / (2 * (N : ℝ) + 2)) * ((N : ℝ) + 1) := hkey.symm
      _ ≤ (1 - 1 / (2 * (N : ℝ) + 2)) * (b : ℝ) :=
          mul_le_mul_of_nonneg_left hge hnonneg
  have hpos : 0 < 1 - 1 / (2 * (N : ℝ) + 2) := by
    have hden : (0 : ℝ) < 2 * (N : ℝ) + 2 := by positivity
    rw [sub_pos, div_lt_one hden]
    linarith
  have hlog : Real.log (1 - 1 / (2 * (N : ℝ) + 2)) ≤ -(1 / (2 * (N : ℝ) + 2)) := by
    have h := Real.log_le_sub_one_of_pos hpos
    have hsub : 1 - 1 / (2 * (N : ℝ) + 2) - 1 = -(1 / (2 * (N : ℝ) + 2)) := by ring
    linarith [h, hsub]
  exact le_trans (Real.log_le_log hYpos hY) hlog

/-- `σ = 1/log N` is itself at least `1/(2N+2)` for `N ≥ 3`. -/
theorem sigma_lower {N : ℕ} (hN : 3 ≤ N) : 1 / (2 * (N : ℝ) + 2) ≤ sigma N := by
  unfold sigma
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  apply one_div_le_one_div_of_le hlogpos
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) by linarith)
  linarith

/-- Both `σ` and `|log (X/b)|` dominate `1/(2N+2)`: the Perron error scale. -/
theorem min_sigma_log_lower {N b : ℕ} (hN : 3 ≤ N) (hb : 0 < b) :
    1 / (2 * (N : ℝ) + 2) ≤ min (sigma N) |Real.log (X N / (b : ℝ))| := by
  have hbase : (0 : ℝ) < 1 / (2 * (N : ℝ) + 2) := by positivity
  by_cases h : b ≤ N
  · have hlt : 1 < X N / (b : ℝ) := (one_lt_X_div_iff (N := N) hb).mpr h
    have hlogpos : 0 < Real.log (X N / (b : ℝ)) := Real.log_pos hlt
    refine le_min (sigma_lower hN) ?_
    rw [abs_of_pos hlogpos]
    exact log_lower_of_le hb h
  · have hb1 : N + 1 ≤ b := by omega
    have hupper := log_upper_of_le (N := N) hb hb1
    have hlognonpos : Real.log (X N / (b : ℝ)) ≤ 0 := by linarith
    refine le_min (sigma_lower hN) ?_
    rw [abs_of_nonpos hlognonpos]
    linarith [hupper]

/-! ### From pointwise kernel control to the weighted rectangle bound -/

/-- The restricted sum is the full sum against the indicator, term by term. -/
theorem sum_filter_eq_sum_indicator {B : Finset (ℕ × ℕ)} {a : ℕ → ℕ → ℂ} {N : ℕ} :
    (∑ b ∈ B.filter (fun b => b.1 * b.2 ≤ N), a b.1 b.2)
      = ∑ b ∈ B, a b.1 b.2 * (if b.1 * b.2 ≤ N then (1 : ℂ) else 0) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro b _
  by_cases h : b.1 * b.2 ≤ N <;> simp [h]

/-- **Reduction.** If every single kernel approximates its indicator up to
`C₀·N/T`, then the whole weighted rectangle sum does too, with the same
constant and the weight `Σ‖a_b‖`. -/
theorem rectangle_error_of_pointwise {B : Finset (ℕ × ℕ)} {a : ℕ → ℕ → ℂ}
    {ind ker : ℕ × ℕ → ℂ} {C₀ : ℝ} {N T : ℝ}
    (hker : ∀ b ∈ B, ‖ind b - ker b‖ ≤ C₀ * N / T) :
    ‖(∑ b ∈ B, a b.1 b.2 * ind b) - (∑ b ∈ B, a b.1 b.2 * ker b)‖
      ≤ (C₀ * N / T) * (∑ b ∈ B, ‖a b.1 b.2‖) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ b ∈ B, ‖a b.1 b.2 * ind b - a b.1 b.2 * ker b‖
      ≤ ‖a b.1 b.2‖ * (C₀ * N / T) := by
    intro b hb
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hker b hb) (norm_nonneg _)
  calc ‖∑ b ∈ B, (a b.1 b.2 * ind b - a b.1 b.2 * ker b)‖
      ≤ ∑ b ∈ B, ‖a b.1 b.2 * ind b - a b.1 b.2 * ker b‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ B, ‖a b.1 b.2‖ * (C₀ * N / T) := Finset.sum_le_sum hterm
    _ = (C₀ * N / T) * (∑ b ∈ B, ‖a b.1 b.2‖) := by
        rw [mul_comm (C₀ * N / T) (∑ b ∈ B, ‖a b.1 b.2‖), ← Finset.sum_mul]

end PerronWindow
