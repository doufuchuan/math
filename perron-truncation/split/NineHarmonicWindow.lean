import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Central-window decomposition for the Li–Liu mass

Structural first step for `L-goldbach-alpoge-li-liu-nine-harmonic-zero-mode`:
the central window `3N ≤ 8m ≤ 5N` is cut out of the full range `1 ≤ m < N`,
so the windowed mass equals the full mass minus the two flanks.

This file contains only the Finset bookkeeping; it makes no analytic claim.
-/

open Finset

namespace NineHarmonic

variable {N : ℕ}

/-- The two-sided flank decomposition: the full sum over `1 ≤ m < N` splits into
the left flank `8m < 3N`, the central window `3N ≤ 8m ≤ 5N`, and the right flank
`5N < 8m`. -/
theorem sum_eq_left_add_window_add_right (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (N - 1), f m)
      = (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => 8 * m < 3 * N), f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter
          (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N), f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => 5 * N < 8 * m), f m) := by
  classical
  -- Split off the left flank.
  have h1 : (∑ m ∈ Finset.Icc 1 (N - 1), f m)
      = (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => 8 * m < 3 * N), f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N)), f m) :=
    (Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 (N - 1))
      (p := fun m => 8 * m < 3 * N) (f := f)).symm
  -- Split the complement by the right threshold.
  have h2 : (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N)), f m)
      = (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N) ∧ 8 * m ≤ 5 * N),
          f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N) ∧ ¬ (8 * m ≤ 5 * N)),
          f m) := by
    have := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N)))
      (p := fun m => 8 * m ≤ 5 * N) (f := f)).symm
    simpa only [Finset.filter_filter] using this
  -- Identify the two complementary filters with the window and the right flank.
  have hB : (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N) ∧ 8 * m ≤ 5 * N)
      = (Finset.Icc 1 (N - 1)).filter (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N) := by
    apply Finset.filter_congr
    intro m _
    omega
  have hC : (Finset.Icc 1 (N - 1)).filter (fun m => ¬ (8 * m < 3 * N) ∧ ¬ (8 * m ≤ 5 * N))
      = (Finset.Icc 1 (N - 1)).filter (fun m => 5 * N < 8 * m) := by
    apply Finset.filter_congr
    intro m _
    omega
  rw [h1, h2, hB, hC]
  ring


/-- The subdivision identity for an arbitrary base finset. -/
theorem sum_eq_left_add_window_add_right_of (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s, f m)
      = (∑ m ∈ s.filter (fun m => 8 * m < 3 * N), f m)
      + (∑ m ∈ s.filter (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N), f m)
      + (∑ m ∈ s.filter (fun m => 5 * N < 8 * m), f m) := by
  classical
  have h1 : (∑ m ∈ s, f m)
      = (∑ m ∈ s.filter (fun m => 8 * m < 3 * N), f m)
      + (∑ m ∈ s.filter (fun m => ¬ (8 * m < 3 * N)), f m) :=
    (Finset.sum_filter_add_sum_filter_not (s := s)
      (p := fun m => 8 * m < 3 * N) (f := f)).symm
  have h2 : (∑ m ∈ s.filter (fun m => ¬ (8 * m < 3 * N)), f m)
      = (∑ m ∈ s.filter (fun m => ¬ (8 * m < 3 * N) ∧ 8 * m ≤ 5 * N), f m)
      + (∑ m ∈ s.filter (fun m => ¬ (8 * m < 3 * N) ∧ ¬ (8 * m ≤ 5 * N)), f m) := by
    have := (Finset.sum_filter_add_sum_filter_not
      (s := s.filter (fun m => ¬ (8 * m < 3 * N)))
      (p := fun m => 8 * m ≤ 5 * N) (f := f)).symm
    simpa only [Finset.filter_filter] using this
  have hB : s.filter (fun m => ¬ (8 * m < 3 * N) ∧ 8 * m ≤ 5 * N)
      = s.filter (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N) := by
    apply Finset.filter_congr
    intro m _
    omega
  have hC : s.filter (fun m => ¬ (8 * m < 3 * N) ∧ ¬ (8 * m ≤ 5 * N))
      = s.filter (fun m => 5 * N < 8 * m) := by
    apply Finset.filter_congr
    intro m _
    omega
  rw [h1, h2, hB, hC]
  ring

/-- The same subdivision for the natural base set `1 ≤ m < N`. -/
theorem sum_eq_left_add_window_add_right' (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (N - 1), f m)
      = (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => 8 * m < 3 * N), f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter
          (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N), f m)
      + (∑ m ∈ (Finset.Icc 1 (N - 1)).filter (fun m => 5 * N < 8 * m), f m) :=
  sum_eq_left_add_window_add_right_of (Finset.Icc 1 (N - 1)) f

/-- The windowed mass never exceeds the total mass, for a nonnegative summand. -/
theorem window_le_total_of_nonneg (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ m ∈ s.filter (fun m => 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N), f m)
      ≤ ∑ m ∈ s, f m := by
  classical
  have h := sum_eq_left_add_window_add_right_of (N := N) s f
  have hleft : 0 ≤ ∑ m ∈ s.filter (fun m => 8 * m < 3 * N), f m :=
    Finset.sum_nonneg fun m _ => hf m
  have hright : 0 ≤ ∑ m ∈ s.filter (fun m => 5 * N < 8 * m), f m :=
    Finset.sum_nonneg fun m _ => hf m
  linarith


/-- The subdivision in the exact shape used by the frozen statement: base set
`1 ≤ m < N` with the coprimality condition `m.Coprime N` kept in every part. -/
theorem coprime_window_split (f : ℕ → ℝ) :
    (∑ m ∈ (Finset.Ico 1 N).filter (fun m => m.Coprime N), f m)
      = (∑ m ∈ (Finset.Ico 1 N).filter
          (fun m => m.Coprime N ∧ 8 * m < 3 * N), f m)
      + (∑ m ∈ (Finset.Ico 1 N).filter
          (fun m => m.Coprime N ∧ 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N), f m)
      + (∑ m ∈ (Finset.Ico 1 N).filter
          (fun m => m.Coprime N ∧ 5 * N < 8 * m), f m) := by
  classical
  have h := sum_eq_left_add_window_add_right_of
    (N := N) ((Finset.Ico 1 N).filter (fun m => m.Coprime N)) f
  simpa only [Finset.filter_filter] using h


/-! ### The mass of the frozen statement, split into total and flanks -/

/-- The weighted mass on a finset of `m`, normalised by `1/N`. -/
noncomputable def wmass (N : ℕ) (s : Finset ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ m ∈ s, (ArithmeticFunction.vonMangoldt m : ℝ) *
      (ArithmeticFunction.vonMangoldt (N - m) : ℝ)

/-- The central mass of the frozen statement. -/
noncomputable def mass (N : ℕ) : ℝ :=
  wmass N ((Finset.Ico 1 N).filter
    (fun m => m.Coprime N ∧ 3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N))

/-- The total coprime mass over the whole range. -/
noncomputable def total (N : ℕ) : ℝ :=
  wmass N ((Finset.Ico 1 N).filter (fun m => m.Coprime N))

/-- The left flank `8m < 3N`. -/
noncomputable def leftFlank (N : ℕ) : ℝ :=
  wmass N ((Finset.Ico 1 N).filter (fun m => m.Coprime N ∧ 8 * m < 3 * N))

/-- The right flank `5N < 8m`. -/
noncomputable def rightFlank (N : ℕ) : ℝ :=
  wmass N ((Finset.Ico 1 N).filter (fun m => m.Coprime N ∧ 5 * N < 8 * m))

/-- The central mass is the total mass minus the two flanks. -/
theorem mass_eq_total_sub_flanks (N : ℕ) :
    mass N = total N - leftFlank N - rightFlank N := by
  classical
  unfold mass total leftFlank rightFlank wmass
  rw [coprime_window_split (N := N)
    (fun m => (ArithmeticFunction.vonMangoldt m : ℝ) *
      (ArithmeticFunction.vonMangoldt (N - m) : ℝ))]
  ring

/-- **Reduction of the frozen lower bound.** `mass ≥ 1/4` holds exactly when the
total coprime mass exceeds the two flanks by at least `1/4`. -/
theorem mass_ge_quarter_iff (N : ℕ) :
    (1 / 4 : ℝ) ≤ mass N ↔ 1 / 4 + leftFlank N + rightFlank N ≤ total N := by
  rw [mass_eq_total_sub_flanks]
  constructor <;> intro h <;> linarith

end NineHarmonic
