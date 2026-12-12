import Mathlib

/-!
# Conditional reduction chain for
# `L-goldbach-alpoge-li-liu-fixed-smooth-odd-moment-floor`

The frozen desk task asks, under `localGRH N`, for

    P ≤ D - 1/32

where `P` is the odd Dirichlet character second moment and `D` the
prime-side diagonal.  The desk decomposes this into a tree of independently
claimable tasks.  This file formalises the **budget identities** of that tree
as pure real arithmetic, independently of the analytic definitions:

  * every decomposition/synthesis step is a proved theorem below,
  * the open leaves are explicit hypotheses, never assumed facts,
  * the file contains no gaps, placeholders or unverified declarations.

Hence "all open leaves => frozen statement" is a Lean-checked theorem, and the
remaining work is located precisely: it is entirely inside the open leaves.

Status legend (desk, 2026-12-12):
  PROVED  - already verified, reusable
  OPEN    - research-level, no complete public proof
  CLOSED  - withdrawn by the desk pending numerical verification

Companion document: `math-repo/li-liu-odd-moment/REDUCTION_TREE.md`
-/

namespace GoldbachReductionChain

/-! ## Core algebra: completing the square -/

/-- The desk's pointwise budget: `a·r + a²/2 ≥ −r²/2`.
    Used for `aχ` (centre multiplicity times the Mellin constant) and
    `rχ = Re Qχ` in `fixed-smooth-negative-prime-tail`. -/
theorem completing_square_budget (a r : ℝ) : -(r ^ 2) / 2 ≤ a * r + a ^ 2 / 2 := by
  nlinarith [sq_nonneg (a + r)]

/-- If the negative response is confined to `r ≥ −1/8`, its square is at most
    `1/64`; this is the per-character loss bound quoted in the desk brief. -/
theorem sq_le_of_confined_response {r : ℝ} (hlo : -(1 / 8 : ℝ) ≤ r) (hhi : r ≤ 0) :
    r ^ 2 ≤ 1 / 64 := by
  nlinarith [sq_nonneg (r + 1 / 8), sq_nonneg r]

/-- A nonpositive `r` bounded below by `−1/8` has `−r²/2 ≥ −1/128`. -/
theorem half_sq_loss {r : ℝ} (hlo : -(1 / 8 : ℝ) ≤ r) (hhi : r ≤ 0) :
    -(1 / 128 : ℝ) ≤ -(r ^ 2) / 2 := by
  have h := sq_le_of_confined_response hlo hhi
  linarith

/-! ## Zero side: near/far pairs -> height cutoff -> noncentral -> full moment -/

/-- `smooth-cutoff-near-zero-pairs` (CLOSED, 327) + `smooth-cutoff-far-zero-pairs`
    (CLOSED, 249) synthesize `fixed-smooth-height-cutoff-gap` (OPEN, 380):
    `D − 3/16 + 1/32 = D − 5/32`. -/
theorem height_cutoff_of_pair_budgets
    {Clow near far D : ℝ}
    (hClow : Clow = near + far)
    (hnear : near ≤ D - 3 / 16)
    (hfar : far ≤ 1 / 32) :
    Clow ≤ D - 5 / 32 := by
  linarith

/-- `height-cutoff-gap` (OPEN) + `high-zero-tail` (PROVED, 10) synthesize
    `noncentral-gap` (OPEN, 397): `D − 5/32 + 1/32 = D − 1/8`. -/
theorem noncentral_of_budgets
    {Cstar Clow difference D : ℝ}
    (hCstar : Cstar = Clow + difference)
    (hlow : Clow ≤ D - 5 / 32)
    (hhigh : difference ≤ 1 / 32) :
    Cstar ≤ D - 1 / 8 := by
  linarith

/-- `noncentral-gap` (OPEN, 397) + `central-correction` (OPEN, 397) synthesize
    `zero-moment-gap` (OPEN, 400): `D − 1/8 + 1/16 = D − 1/16`. -/
theorem zero_moment_of_budgets
    {C Cstar correction D : ℝ}
    (hC : C = Cstar + correction)
    (hnc : Cstar ≤ D - 1 / 8)
    (hcc : correction ≤ 1 / 16) :
    C ≤ D - 1 / 16 := by
  linarith

/-- `prime-zero-transfer` (PROVED, 12: `|C − P| ≤ 1/32`) +
    `zero-moment-gap` (OPEN, 400) synthesize the frozen bound. -/
theorem frozen_of_budgets
    {P C D : ℝ}
    (htransfer : |C - P| ≤ 1 / 32)
    (hgap : C ≤ D - 1 / 16) :
    P ≤ D - 1 / 32 := by
  have h := abs_le.mp htransfer
  linarith

/-! ## Prime side: real/nonreal tails -> negative prime tail -> rank budgets -/

/-- `smooth-real-negative-prime-tail` (PROVED, 194: `1/512`) +
    `smooth-nonreal-negative-prime-tail` (OPEN, 340: `15/512`) synthesize
    `negative-prime-tail` (OPEN, 389): `1/512 + 15/512 = 1/32`. -/
theorem negative_prime_tail_of_budgets
    {T Tr Tn : ℝ}
    (hT : T = Tr + Tn)
    (hr : Tr ≤ 1 / 512)
    (hn : Tn ≤ 15 / 512) :
    T ≤ 1 / 32 := by
  linarith

/-- The brief's assembly of `large-conductor-rank` (OPEN, 393: `−1/32 ≤ F`):
    the confined-response loss `1/64` plus half the tail `T/2` with `T ≤ 1/32`
    gives exactly `1/64 + 1/64 = 1/32`. -/
theorem large_conductor_rank_of_tail
    {F T : ℝ}
    (hT : T ≤ 1 / 32)
    (hbudget : -(1 / 64 : ℝ) - T / 2 ≤ F) :
    -(1 / 32 : ℝ) ≤ F := by
  linarith

/-- `rank-prime-bound` (OPEN, 395) is the completing-square average
    `M ≥ −R/2 − 1/32`; the small-conductor part is supplied by
    `small-odd-center-nonvanishing` (PROVED, 13).  Here `F` is the
    large-conductor budget and `R` the mean square of `aχ`. -/
theorem rank_bound_of_large_conductor
    {M R F : ℝ}
    (hF : -(1 / 32 : ℝ) ≤ F)
    (hM : -(R / 2) + F ≤ M) :
    -(R / 2) - 1 / 32 ≤ M := by
  linarith

/-! ## Master chain -/

/-- **All zero-side open leaves imply the frozen statement.**

    This is the complete zero-side reduction: `near`/`far` pair budgets,
    the height cutoff gap, the high-zero tail (proved), the central correction
    and the prime-to-zero transfer (proved) assemble to `P ≤ D − 1/32`.
    No open leaf is assumed as a fact: each enters as an explicit hypothesis. -/
theorem reduction_chain
    {P C D Cstar Clow correction difference near far : ℝ}
    (hClow : Clow = near + far)
    (hCstar : Cstar = Clow + difference)
    (hC : C = Cstar + correction)
    (hnear : near ≤ D - 3 / 16)
    (hfar : far ≤ 1 / 32)
    (hhigh : difference ≤ 1 / 32)
    (hcc : correction ≤ 1 / 16)
    (htransfer : |C - P| ≤ 1 / 32) :
    P ≤ D - 1 / 32 := by
  have h1 : Clow ≤ D - 5 / 32 := height_cutoff_of_pair_budgets hClow hnear hfar
  have h2 : Cstar ≤ D - 1 / 8 := noncentral_of_budgets hCstar h1 hhigh
  have h3 : C ≤ D - 1 / 16 := zero_moment_of_budgets hC h2 hcc
  exact frozen_of_budgets htransfer h3

/-- Sanity check: the frozen bound is strictly stronger than the
    unconditional Parseval consequence `P ≤ D` proved in
    `OddMomentFloorPartial.lean`. -/
theorem frozen_implies_parseval {P D : ℝ} (h : P ≤ D - 1 / 32) : P ≤ D := by
  linarith

end GoldbachReductionChain
