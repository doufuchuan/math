/-
# Perron truncation: arithmetic layer + complex-analytic layer, merged

Merges `PerronWindow.lean` (the arithmetic reduction: which `b` lie below `N`,
`log`-bounds, and the passage from pointwise to weighted-sum bounds) with
`PerronContour.lean` (the contour integral: `pG` entire, the winding number
`2πi`, and the truncation error `O(1/T)`).
-/
/-
# Perron truncation, stage ①: the rectangle contour identity

The kernel of the frozen statement is `s ↦ exp (s · log Y) / s` with `s = σ + i t`.
It has a single pole at the origin, so Cauchy's theorem is applied on a rectangle
that stays strictly to the right of the pole, and the pole is recovered later by
letting the left edge `ε` tend to `0`.

This file delivers

* `pK`               : the kernel `z ↦ exp (z·a)/z` (`a = log Y`);
* `contour_boundary_zero` : the boundary integral of `pK` over `[ε,σ] × [-T,T]`
  vanishes (`ε > 0`), i.e. Cauchy–Goursat for this rectangle;
* `contour_vertical_rearrange` : the usable form
  `∫_{σ} pK = ∫_{ε} pK + i·(bottom − top)`.
-/
import Mathlib

set_option maxHeartbeats 8000000

noncomputable section

open scoped BigOperators Topology
open Filter

/-- The Perron kernel `z ↦ exp (z · a) / z`, with `a = log Y` real. -/
noncomputable def pK (a : ℝ) (z : ℂ) : ℂ := Complex.exp (z * (a : ℂ)) / z

/-- The kernel is continuous on any rectangle whose real part stays positive. -/
theorem pK_continuousOn (a : ℝ) {ε σ T : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    ContinuousOn (pK a) (Set.uIcc ε σ ×ℂ Set.uIcc (-T) T) := by
  unfold pK
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro w hw
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hεσ, Set.mem_Icc] at hw
    have hre : ε ≤ w.re := hw.1.1
    have hpos : 0 < w.re := lt_of_lt_of_le hε hre
    intro h0
    rw [h0] at hpos
    simp at hpos

/-- The kernel is holomorphic on the punctured plane. -/
theorem pK_differentiableAt (a : ℝ) {x : ℂ} (hx : x ≠ 0) :
    DifferentiableAt ℂ (pK a) x := by
  unfold pK
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hx

/-- **Cauchy–Goursat on the rectangle `[ε,σ] × [-T,T]`** (`0 < ε ≤ σ`).

Writing `P` for the lower horizontal edge, `Q` for the upper one, and
`R_ε`, `R_σ` for the two vertical edges, the conclusion reads
`(P - Q) + i·R_σ - i·R_ε = 0`. -/
theorem contour_boundary_zero (a : ℝ) {ε σ T : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    ((∫ x : ℝ in ε..σ, pK a (↑x + ↑(-T) * Complex.I))
        - ∫ x : ℝ in ε..σ, pK a (↑x + ↑T * Complex.I))
      + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
      - Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑ε + ↑y * Complex.I)) = 0 := by
  have hcont : ContinuousOn (pK a)
      (Set.uIcc (⟨ε, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re
        ×ℂ Set.uIcc (⟨ε, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im) :=
    pK_continuousOn a hε hεσ
  have hdiff : ∀ x ∈ Set.Ioo (min (⟨ε, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re)
        (max (⟨ε, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re)
        ×ℂ Set.Ioo (min (⟨ε, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im)
          (max (⟨ε, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (pK a) x := by
    intro x hx
    simp only [Set.mem_diff, Set.mem_empty_iff_false, not_false_eq_true, and_true] at hx
    have hx1 : x.re ∈ Set.Ioo (min ε σ) (max ε σ) := hx.1
    rw [min_eq_left hεσ, max_eq_right hεσ, Set.mem_Ioo] at hx1
    have hre : ε < x.re := hx1.1
    refine pK_differentiableAt a ?_
    intro h0
    rw [h0] at hre
    simp only [Complex.zero_re] at hre
    linarith
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (pK a) ⟨ε, -T⟩ ⟨σ, T⟩ ∅ Set.countable_empty hcont hdiff
  simpa [smul_eq_mul] using h

/-- The rearrangement of the contour identity into the form used downstream:
`∫_{σ} pK = ∫_{ε} pK + i·(bottom − top)`. -/
theorem contour_vertical_rearrange (a : ℝ) {ε σ T : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
      = (∫ y : ℝ in (-T)..T, pK a (↑ε + ↑y * Complex.I))
        + Complex.I * ((∫ x : ℝ in ε..σ, pK a (↑x + ↑(-T) * Complex.I))
            - ∫ x : ℝ in ε..σ, pK a (↑x + ↑T * Complex.I)) := by
  have h := contour_boundary_zero (a := a) (ε := ε) (σ := σ) (T := T) hε hεσ
  set P : ℂ := ∫ x : ℝ in ε..σ, pK a (↑x + ↑(-T) * Complex.I) with hP
  set Q : ℂ := ∫ x : ℝ in ε..σ, pK a (↑x + ↑T * Complex.I) with hQ
  set Rε : ℂ := ∫ y : ℝ in (-T)..T, pK a (↑ε + ↑y * Complex.I) with hRε
  set Rσ : ℂ := ∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I) with hRσ
  have key : Complex.I * (Rσ - Rε) = -(P - Q) := by
    have h1 : Complex.I * Rσ - Complex.I * Rε = -(P - Q) := by
      linear_combination h
    rwa [← mul_sub] at h1
  have h3 : Complex.I * (Complex.I * (Rσ - Rε)) = Complex.I * -(P - Q) := by rw [key]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at h3
  have h4 : Rσ - Rε = Complex.I * (P - Q) := by
    rw [mul_neg] at h3
    linear_combination -h3
  linear_combination h4

/-! ### Stage ③: the horizontal edges are `O((exp(εa)+exp(σa))/T)` -/

/-- The pointwise norm of the kernel: `‖exp(z·a)/z‖ = exp(Re z · a) / ‖z‖`. -/
theorem norm_pK (a : ℝ) (z : ℂ) : ‖pK a z‖ = Real.exp (z.re * a) / ‖z‖ := by
  unfold pK
  rw [norm_div, Complex.norm_exp]
  have h : (z * (a : ℂ)).re = z.re * a := by simp
  rw [h]

/-- Pointwise bound on a horizontal edge, for `ε < x ≤ σ` and `s ≠ 0`.

Both endpoint exponentials are kept because `a = log Y` may have either sign. -/
theorem pK_edge_pointwise (a : ℝ) {ε σ x s : ℝ} (hx1 : ε < x) (hx2 : x ≤ σ)
    (hs : s ≠ 0) :
    ‖pK a (↑x + ↑s * Complex.I)‖
      ≤ (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by
  have hxre : (↑x + ↑s * Complex.I : ℂ).re = x := by simp
  have hzim : (↑x + ↑s * Complex.I : ℂ).im = s := by simp
  have hzs : |s| ≤ ‖(↑x + ↑s * Complex.I : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm (↑x + ↑s * Complex.I)
    rwa [hzim] at h1
  have has : (0 : ℝ) < |s| := abs_pos.mpr hs
  have hzpos : (0 : ℝ) < ‖(↑x + ↑s * Complex.I : ℂ)‖ := lt_of_lt_of_le has hzs
  have hnum : Real.exp (x * a) ≤ Real.exp (ε * a) + Real.exp (σ * a) := by
    by_cases ha : 0 ≤ a
    · have h1 : x * a ≤ σ * a := by nlinarith
      have h2 : Real.exp (x * a) ≤ Real.exp (σ * a) := Real.exp_le_exp.mpr h1
      linarith [Real.exp_pos (ε * a)]
    · have h1 : x * a ≤ ε * a := by nlinarith
      have h2 : Real.exp (x * a) ≤ Real.exp (ε * a) := Real.exp_le_exp.mpr h1
      linarith [Real.exp_pos (σ * a)]
  rw [norm_pK, hxre]
  have hrec : (1 : ℝ) / ‖(↑x + ↑s * Complex.I : ℂ)‖ ≤ 1 / |s| :=
    one_div_le_one_div_of_le has hzs
  have hC : (0 : ℝ) ≤ Real.exp (ε * a) + Real.exp (σ * a) := by positivity
  calc Real.exp (x * a) / ‖(↑x + ↑s * Complex.I : ℂ)‖
      = Real.exp (x * a) * (1 / ‖(↑x + ↑s * Complex.I : ℂ)‖) := by ring
    _ ≤ (Real.exp (ε * a) + Real.exp (σ * a)) * (1 / |s|) :=
        mul_le_mul hnum hrec (by positivity) hC
    _ = (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by ring

/-- A horizontal edge of the rectangle is bounded by `(σ-ε)·(exp(εa)+exp(σa))/|s|`. -/
theorem horizontal_edge_bound (a : ℝ) {ε σ s : ℝ} (hs : s ≠ 0) (hεσ : ε ≤ σ) :
    ‖∫ x : ℝ in ε..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ (σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by
  have hpoint : ∀ x ∈ Set.uIoc ε σ,
      ‖pK a (↑x + ↑s * Complex.I)‖
        ≤ (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by
    intro x hx
    rw [Set.uIoc_of_le hεσ, Set.mem_Ioc] at hx
    exact pK_edge_pointwise (a := a) hx.1 hx.2 hs
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := σ)
    (C := (Real.exp (ε * a) + Real.exp (σ * a)) / |s|) hpoint
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ - ε)] at h
  calc ‖∫ x : ℝ in ε..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ ((Real.exp (ε * a) + Real.exp (σ * a)) / |s|) * (σ - ε) := h
    _ = (σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by ring

/-- The two horizontal edges together are `O((σ-ε)·(exp(εa)+exp(σa))/|s|)`. -/
theorem horizontal_edges_bound (a : ℝ) {ε σ s : ℝ} (hs : s ≠ 0) (hεσ : ε ≤ σ) :
    ‖(∫ x : ℝ in ε..σ, pK a (↑x + ↑(-s) * Complex.I))
        - ∫ x : ℝ in ε..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ 2 * ((σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s|) := by
  have h1 := horizontal_edge_bound (a := a) (ε := ε) (σ := σ) (s := -s)
    (neg_ne_zero.mpr hs) hεσ
  have h2 := horizontal_edge_bound (a := a) (ε := ε) (σ := σ) (s := s) hs hεσ
  rw [abs_neg] at h1
  calc ‖(∫ x : ℝ in ε..σ, pK a (↑x + ↑(-s) * Complex.I))
        - ∫ x : ℝ in ε..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ ‖∫ x : ℝ in ε..σ, pK a (↑x + ↑(-s) * Complex.I)‖
        + ‖∫ x : ℝ in ε..σ, pK a (↑x + ↑s * Complex.I)‖ := norm_sub_le _ _
    _ ≤ (σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s|
        + (σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s| := by linarith
    _ = 2 * ((σ - ε) * (Real.exp (ε * a) + Real.exp (σ * a)) / |s|) := by ring

/-! ### Stage ②-a: the half-residue brick

As the left edge `ε` of the rectangle shrinks to the pole, the small arc around the
origin contributes `∫_{-δ}^{δ} dy/(ε+iy) = 2·arctan(δ/ε) → π`.  This is the `π`
that, together with the Dirichlet integral `2∫_0^T sin(ay)/y → π`, produces the
`2π` of Perron's formula. -/

/-- `2·arctan(δ/ε) → π` as `ε → 0⁺`, for fixed `δ > 0`. -/
theorem tendsto_two_arctan_div (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => 2 * Real.arctan (δ / ε)) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
  have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun ε : ℝ => δ * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hδ
  have hdiv : Tendsto (fun ε : ℝ => δ / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using hmul
  have harct : Tendsto (fun ε : ℝ => Real.arctan (δ / ε)) (𝓝[>] (0 : ℝ))
      (𝓝[<] (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.comp hdiv
  have harct' : Tendsto (fun ε : ℝ => Real.arctan (δ / ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi / 2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin harct
  have h2 : Tendsto (fun ε : ℝ => 2 * Real.arctan (δ / ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (Real.pi / 2))) :=
    harct'.const_mul 2
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi] at h2
  exact h2

/-! ### The arctan brick used by the winding-number computation -/

/-- `∫ dy/(u²+y²) = (arctan(b/u) − arctan(a/u))/u` for `u > 0`.

This is the single line integral that produces the `2πi` winding number of the
rectangle around the pole: with `a = -T`, `b = T` it gives
`∫ dy/(x²+y²) = (2/x)·arctan(T/x)`. -/
theorem integral_one_div_sq_add_sq (u : ℝ) (hu : 0 < u) (a b : ℝ) :
    ∫ y : ℝ in a..b, 1 / (u ^ 2 + y ^ 2)
      = (Real.arctan (b / u) - Real.arctan (a / u)) / u := by
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => Real.arctan (y / u)) (u / (u ^ 2 + y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => y / u) (1 / u) y := by
      simpa using (hasDerivAt_id y).div_const u
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan (y / u))
        ((1 / (1 + (y / u) ^ 2)) * (1 / u)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (y / u)).comp y h1
    convert h2 using 1
    field_simp
    try ring
  have hcont : ContinuousOn (fun y : ℝ => u / (u ^ 2 + y ^ 2)) (Set.uIcc a b) := by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have hpos : (0 : ℝ) < u ^ 2 + y ^ 2 := by positivity
    fun_prop (disch := positivity)
  have hint : IntervalIntegrable (fun y : ℝ => u / (u ^ 2 + y ^ 2)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hconst : ∫ y : ℝ in a..b, u / (u ^ 2 + y ^ 2)
      = u * ∫ y : ℝ in a..b, 1 / (u ^ 2 + y ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    field_simp
  rw [hconst] at hFTC
  rw [eq_div_iff (ne_of_gt hu)]
  linear_combination hFTC

/-! ### Stage ②': crossing the pole with an entire function

Instead of shrinking a rectangle towards the pole (which forces one to build the
Dirichlet integral `∫ sin(ax)/x = π/2`, absent from Mathlib), we let the pole sit
*inside* the rectangle and replace the singular kernel by the **entire** function

  `pG a z = dslope (fun w => exp (w·a)) 0 z`

which equals `(exp(z·a) − 1)/z` off the origin and `a` at the origin.  Then
`∮ exp(za)/z = ∮ pG + ∮ 1/z = 0 + 2πi`, so the `2π` of Perron's formula is the
plain winding number of the rectangle around the origin — no Dirichlet integral.
-/

/-- `(exp(z·a) − 1)/z`, extended to the origin by its derivative `a`. -/
noncomputable def pG (a : ℝ) : ℂ → ℂ := dslope (fun w : ℂ => Complex.exp (w * (a : ℂ))) 0

/-- `pG a` is entire. -/
theorem pG_differentiable (a : ℝ) : Differentiable ℂ (pG a) := by
  rw [← differentiableOn_univ]
  rw [pG, Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ)) univ_mem]
  intro w _
  fun_prop

/-- Off the origin the entire function is the divided difference. -/
theorem pG_apply_ne (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    pG a z = (Complex.exp (z * (a : ℂ)) - 1) / z := by
  rw [pG, dslope_of_ne _ hz]
  simp [slope, div_eq_inv_mul]

/-- **The pole decomposition**: for `z ≠ 0`, `exp(za)/z = pG a z + 1/z`. -/
theorem exp_div_eq_pG_add (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (z * (a : ℂ)) / z = pG a z + 1 / z := by
  rw [pG_apply_ne a hz]
  field_simp
  ring

/-- **Cauchy–Goursat for `pG` on a rectangle containing the origin.**
The boundary integral vanishes because `pG a` is entire. -/
theorem contour_pG_zero (a : ℝ) (σ₁ σ T : ℝ) :
    ((∫ x : ℝ in (-σ₁)..σ, pG a (↑x + ↑(-T) * Complex.I))
        - ∫ x : ℝ in (-σ₁)..σ, pG a (↑x + ↑T * Complex.I))
      + Complex.I * (∫ y : ℝ in (-T)..T, pG a (↑σ + ↑y * Complex.I))
      - Complex.I * (∫ y : ℝ in (-T)..T, pG a (↑(-σ₁) + ↑y * Complex.I)) = 0 := by
  have hcont : ContinuousOn (pG a)
      (Set.uIcc (⟨-σ₁, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re
        ×ℂ Set.uIcc (⟨-σ₁, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im) := by
    intro z _
    exact (pG_differentiable a z).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (min (⟨-σ₁, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re)
        (max (⟨-σ₁, -T⟩ : ℂ).re (⟨σ, T⟩ : ℂ).re)
        ×ℂ Set.Ioo (min (⟨-σ₁, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im)
          (max (⟨-σ₁, -T⟩ : ℂ).im (⟨σ, T⟩ : ℂ).im) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (pG a) x := by
    intro x _
    exact pG_differentiable a x
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (pG a) ⟨-σ₁, -T⟩ ⟨σ, T⟩ ∅ Set.countable_empty hcont hdiff
  simpa [smul_eq_mul] using h


/-- The arctan brick for a nonzero denominator (either sign). -/
theorem integral_one_div_sq_add_sq' (u : ℝ) (hu : u ≠ 0) (a b : ℝ) :
    ∫ y : ℝ in a..b, 1 / (u ^ 2 + y ^ 2)
      = (Real.arctan (b / u) - Real.arctan (a / u)) / u := by
  rcases lt_or_gt_of_ne hu.symm with hpos | hneg
  · exact integral_one_div_sq_add_sq u hpos a b
  · have hv : 0 < -u := by linarith
    have h1 := integral_one_div_sq_add_sq (-u) hv a b
    rw [show (-u) ^ 2 = u ^ 2 by ring] at h1
    rw [h1]
    have hb : b / (-u) = -(b / u) := by rw [div_neg]
    have ha : a / (-u) = -(a / u) := by rw [div_neg]
    rw [hb, ha, Real.arctan_neg, Real.arctan_neg]
    field_simp
    ring

/-! ### Stage ②'': the winding number `∮ dz/z = 2πi` -/

/-- An odd real function integrates to zero over a symmetric interval. -/
theorem integral_odd_eq_zero (f : ℝ → ℝ) (hf : ∀ y, f (-y) = -f y) (T : ℝ) :
    ∫ y : ℝ in (-T)..T, f y = 0 := by
  have h1 : (∫ y : ℝ in (-T)..T, f (-y)) = ∫ y : ℝ in (-T)..T, f y := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have h2 : (∫ y : ℝ in (-T)..T, f (-y)) = -(∫ y : ℝ in (-T)..T, f y) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    exact hf y
  linarith

/-- Pointwise real/imaginary decomposition of `1/(σ+iy)`. -/
theorem inv_line_apply (σ : ℝ) (y : ℝ) :
    ((σ : ℂ) + ↑y * Complex.I)⁻¹
      = ((σ / (σ ^ 2 + y ^ 2) : ℝ) : ℂ)
        + Complex.I * ((-y / (σ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  have hnsq : Complex.normSq ((σ : ℂ) + ↑y * Complex.I) = σ ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hcast : ((σ : ℂ) ^ 2 + (↑y : ℂ) ^ 2) = ((σ ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [inv_eq_one_div, Complex.ext_iff]
  constructor
  · rw [Complex.div_re, hnsq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.one_im, hcast]
    ring
  · rw [Complex.div_im, hnsq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.one_im, hcast]
    ring

/-- **The vertical line integral**: `∫_{-T}^{T} dy/(σ+iy) = 2·arctan(T/σ)`. -/
theorem integral_inv_vertical (σ T : ℝ) (hσ : σ ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((σ : ℂ) + ↑y * Complex.I)⁻¹
      = ↑(2 * Real.arctan (T / σ)) := by
  have hEq : ∀ y : ℝ, ((σ : ℂ) + ↑y * Complex.I)⁻¹
      = ((σ / (σ ^ 2 + y ^ 2) : ℝ) : ℂ)
        + Complex.I * ((-y / (σ ^ 2 + y ^ 2) : ℝ) : ℂ) := inv_line_apply σ
  have hcont1 : ContinuousOn (fun y : ℝ => ((σ / (σ ^ 2 + y ^ 2) : ℝ) : ℂ))
      (Set.uIcc (-T) T) := by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have hpos : (0 : ℝ) < σ ^ 2 + y ^ 2 := by positivity
    fun_prop (disch := positivity)
  have hcont2 : ContinuousOn
      (fun y : ℝ => Complex.I * ((-y / (σ ^ 2 + y ^ 2) : ℝ) : ℂ)) (Set.uIcc (-T) T) := by
    intro y _
    apply ContinuousAt.continuousWithinAt
    have hpos : (0 : ℝ) < σ ^ 2 + y ^ 2 := by positivity
    fun_prop (disch := positivity)
  simp only [hEq]
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_ofReal]
  -- the odd part vanishes
  have hodd : (∫ y : ℝ in (-T)..T, -y / (σ ^ 2 + y ^ 2)) = 0 := by
    apply integral_odd_eq_zero
    intro y
    have hden : σ ^ 2 + (-y) ^ 2 = σ ^ 2 + y ^ 2 := by ring
    rw [hden]
    ring
  rw [hodd]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  -- the even part is the arctan brick
  have hconst : (∫ y : ℝ in (-T)..T, σ / (σ ^ 2 + y ^ 2))
      = σ * ∫ y : ℝ in (-T)..T, 1 / (σ ^ 2 + y ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    field_simp
  rw [hconst, integral_one_div_sq_add_sq' σ hσ (-T) T]
  have hreal : σ * ((Real.arctan (T / σ) - Real.arctan (-T / σ)) / σ)
      = 2 * Real.arctan (T / σ) := by
    rw [show (-T) / σ = -(T / σ) by ring, Real.arctan_neg]
    field_simp
    ring
  rw [hreal]

/-- Pointwise: `1/(x−iT) − 1/(x+iT) = 2iT/(x²+T²)`, derived from `inv_line_apply`. -/
theorem inv_line_horizontal_diff (x T : ℝ) (hT : T ≠ 0) :
    ((x : ℂ) - ↑T * Complex.I)⁻¹ - ((x : ℂ) + ↑T * Complex.I)⁻¹
      = 2 * Complex.I * (↑T : ℂ) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
  have hsq : x ^ 2 + (-T) ^ 2 = x ^ 2 + T ^ 2 := by ring
  have h1 : ((x : ℂ) + ↑T * Complex.I)⁻¹
      = ((x / (x ^ 2 + T ^ 2) : ℝ) : ℂ)
        + Complex.I * ((-T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) := inv_line_apply x T
  have h2 : ((x : ℂ) + ↑(-T) * Complex.I)⁻¹
      = ((x / (x ^ 2 + T ^ 2) : ℝ) : ℂ)
        + Complex.I * ((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    have := inv_line_apply x (-T)
    rw [hsq] at this
    rw [this]
    have hT' : (-(-T) : ℝ) = T := by ring
    rw [hT']
  have hL : ((x : ℂ) - ↑T * Complex.I) = ((x : ℂ) + ↑(-T) * Complex.I) := by
    push_cast
    ring
  have hr : (x ^ 2 + T ^ 2 : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < T ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ x ^ 2 := by positivity
    exact ne_of_gt (by linarith)
  rw [hL, h2, h1]
  rw [show (-T / (x ^ 2 + T ^ 2) : ℝ) = -(T / (x ^ 2 + T ^ 2)) by ring]
  push_cast
  field_simp
  ring

/-- The horizontal edges of the winding-number rectangle. -/
theorem integral_inv_horizontal_diff (σ₁ σ T : ℝ) (hT : 0 < T) :
    ∫ x : ℝ in (-σ₁)..σ,
        (((x : ℂ) - ↑T * Complex.I)⁻¹ - ((x : ℂ) + ↑T * Complex.I)⁻¹)
      = Complex.I * ↑(2 * (Real.arctan (σ / T) - Real.arctan ((-σ₁) / T))) := by
  have hdiff : ∀ x : ℝ,
      ((x : ℂ) - ↑T * Complex.I)⁻¹ - ((x : ℂ) + ↑T * Complex.I)⁻¹
        = 2 * Complex.I * (↑T : ℂ) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ) :=
    fun x => inv_line_horizontal_diff x T hT.ne'
  simp only [hdiff]
  have hpt : ∀ x : ℝ, 2 * Complex.I * (↑T : ℂ) / ((x ^ 2 + T ^ 2 : ℝ) : ℂ)
      = (2 * Complex.I * (↑T : ℂ)) * ((1 / (T ^ 2 + x ^ 2) : ℝ) : ℂ) := by
    intro x
    have hx : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) = ((T ^ 2 + x ^ 2 : ℝ) : ℂ) := by
      rw [add_comm]
    rw [hx, Complex.ofReal_div, Complex.ofReal_one, div_eq_mul_inv]
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [integral_one_div_sq_add_sq T hT (-σ₁) σ]
  have key : ∀ A : ℝ, (2 * Complex.I * (↑T : ℂ)) * (↑(A / T) : ℂ)
      = Complex.I * ↑(2 * A) := by
    intro A
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast
    field_simp
    try ring
  exact key _

/-! ### Stage ②''-b: the `σ₁ → ∞` limit producing `2π` -/

/-- `arctan x + arctan (1/x) = π/2` for `x > 0`. -/
theorem arctan_add_arctan_inv {x : ℝ} (hx : 0 < x) :
    Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
  rw [Real.arctan_inv_of_pos hx]
  ring

/-- `arctan(s/T) → π/2` as `s → ∞`, for `T > 0`. -/
theorem tendsto_arctan_div_atTop (T : ℝ) (hT : 0 < T) :
    Tendsto (fun s : ℝ => Real.arctan (s / T)) atTop (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun s : ℝ => s / T) atTop atTop :=
    tendsto_id.atTop_div_const hT
  exact tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp h1)

/-- `arctan(T/s) → 0` as `s → ∞`. -/
theorem tendsto_arctan_const_div_atTop (T : ℝ) :
    Tendsto (fun s : ℝ => Real.arctan (T / s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => T / s) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have h2 := (Real.continuous_arctan.tendsto 0).comp h1
  simpa only [Function.comp_def, Real.arctan_zero] using h2

/-- **The winding sum tends to `2π`**: this is where `∮ dz/z = 2πi` comes from. -/
theorem tendsto_winding_sum (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun s : ℝ => 2 * (Real.arctan (σ / T) + Real.arctan (s / T)
        + Real.arctan (T / σ) + Real.arctan (T / s))) atTop (𝓝 (2 * Real.pi)) := by
  have h1 := tendsto_arctan_div_atTop T hT
  have h2 := tendsto_arctan_const_div_atTop T
  have hstep : Tendsto (fun s : ℝ => Real.arctan (σ / T) + Real.arctan (s / T)
      + Real.arctan (T / σ) + Real.arctan (T / s)) atTop
      (𝓝 (Real.arctan (σ / T) + Real.pi / 2 + Real.arctan (T / σ) + 0)) := by
    have hA : Tendsto (fun s : ℝ => Real.arctan (σ / T) + Real.arctan (s / T)) atTop
        (𝓝 (Real.arctan (σ / T) + Real.pi / 2)) := tendsto_const_nhds.add h1
    have hB : Tendsto (fun s : ℝ => Real.arctan (σ / T) + Real.arctan (s / T)
        + Real.arctan (T / σ)) atTop
        (𝓝 (Real.arctan (σ / T) + Real.pi / 2 + Real.arctan (T / σ))) :=
      hA.add tendsto_const_nhds
    exact hB.add h2
  have hx : 0 < σ / T := by positivity
  have hid : (σ / T)⁻¹ = T / σ := by rw [inv_div]
  have hsum := arctan_add_arctan_inv hx
  rw [hid] at hsum
  have hval : Real.arctan (σ / T) + Real.pi / 2 + Real.arctan (T / σ) + 0 = Real.pi := by
    linarith
  rw [hval] at hstep
  simpa using hstep.const_mul 2

/-- **The winding number, assembled.**  For a rectangle `[-σ₁,σ] × [-T,T]` the
boundary integral of `1/z` equals `i` times the arctan sum, and as `σ₁ → ∞` this
tends to `2πi`. -/
theorem winding_rect (σ₁ σ T : ℝ) (hσ : σ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hT : 0 < T) :
    (∫ x : ℝ in (-σ₁)..σ,
        (((x : ℂ) - ↑T * Complex.I)⁻¹ - ((x : ℂ) + ↑T * Complex.I)⁻¹))
      + Complex.I * (∫ y : ℝ in (-T)..T, ((σ : ℂ) + ↑y * Complex.I)⁻¹)
      - Complex.I * (∫ y : ℝ in (-T)..T, ((↑(-σ₁) : ℂ) + ↑y * Complex.I)⁻¹)
      = Complex.I * ↑(2 * (Real.arctan (σ / T) + Real.arctan (σ₁ / T)
          + Real.arctan (T / σ) + Real.arctan (T / σ₁))) := by
  rw [integral_inv_horizontal_diff σ₁ σ T hT]
  rw [integral_inv_vertical σ T hσ]
  rw [integral_inv_vertical (-σ₁) T (neg_ne_zero.mpr hσ₁)]
  rw [show (-σ₁) / T = -(σ₁ / T) by ring, Real.arctan_neg]
  rw [show T / (-σ₁) = -(T / σ₁) by ring, Real.arctan_neg]
  push_cast
  ring

/-! ### Stage ④: the boundary functional and its linearity -/

/-- The boundary integral of `f` around the rectangle `[-σ₁,σ] × [-T,T]`. -/
noncomputable def bdry (f : ℂ → ℂ) (σ₁ σ T : ℝ) : ℂ :=
  ((∫ x : ℝ in (-σ₁)..σ, f (↑x + ↑(-T) * Complex.I))
      - ∫ x : ℝ in (-σ₁)..σ, f (↑x + ↑T * Complex.I))
    + Complex.I * (∫ y : ℝ in (-T)..T, f (↑σ + ↑y * Complex.I))
    - Complex.I * (∫ y : ℝ in (-T)..T, f (↑(-σ₁) + ↑y * Complex.I))

/-- `pG a` is continuous (it is entire). -/
theorem pG_continuous (a : ℝ) : Continuous (pG a) :=
  (pG_differentiable a).continuous

/-- A vertical line with nonzero real part avoids the origin, so `1/z` is
interval-integrable along it. -/
theorem intervalIntegrable_inv_vertical' (σ : ℝ) (hσ : σ ≠ 0) (c d : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((σ : ℂ) + ↑y * Complex.I)⁻¹)
      MeasureTheory.volume c d := by
  apply Continuous.intervalIntegrable
  have hne : ∀ y : ℝ, ((σ : ℂ) + ↑y * Complex.I) ≠ 0 := by
    intro y h
    have hre : ((σ : ℂ) + ↑y * Complex.I).re = σ := by simp
    rw [h] at hre
    simp only [Complex.zero_re] at hre
    exact hσ hre.symm
  fun_prop (disch := exact hne _)

/-- A horizontal line with nonzero imaginary part avoids the origin. -/
theorem intervalIntegrable_inv_horizontal' (T : ℝ) (hT : T ≠ 0) (c d : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑T * Complex.I)⁻¹)
      MeasureTheory.volume c d := by
  apply Continuous.intervalIntegrable
  have hne : ∀ x : ℝ, ((↑x : ℂ) + ↑T * Complex.I) ≠ 0 := by
    intro x h
    have him : ((↑x : ℂ) + ↑T * Complex.I).im = T := by simp
    rw [h] at him
    simp only [Complex.zero_im] at him
    exact hT him.symm
  fun_prop (disch := exact hne _)

/-- `bdry` of the entire function `pG a` vanishes. -/
theorem bdry_pG_zero (a : ℝ) (σ₁ σ T : ℝ) : bdry (pG a) σ₁ σ T = 0 :=
  contour_pG_zero a σ₁ σ T

/-- `bdry` of `1/z`: the winding number of the rectangle, in closed form. -/
theorem bdry_inv (σ₁ σ T : ℝ) (hσ : σ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hT : 0 < T) :
    bdry (fun z : ℂ => z⁻¹) σ₁ σ T
      = Complex.I * ↑(2 * (Real.arctan (σ / T) + Real.arctan (σ₁ / T)
          + Real.arctan (T / σ) + Real.arctan (T / σ₁))) := by
  unfold bdry
  have h1 : IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑(-T) * Complex.I)⁻¹)
      MeasureTheory.volume (-σ₁) σ :=
    intervalIntegrable_inv_horizontal' (-T) (neg_ne_zero.mpr hT.ne') (-σ₁) σ
  have h2 : IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑T * Complex.I)⁻¹)
      MeasureTheory.volume (-σ₁) σ :=
    intervalIntegrable_inv_horizontal' T hT.ne' (-σ₁) σ
  rw [← intervalIntegral.integral_sub h1 h2]
  have hcongr : (∫ x : ℝ in (-σ₁)..σ,
        (((↑x : ℂ) + ↑(-T) * Complex.I)⁻¹ - ((↑x : ℂ) + ↑T * Complex.I)⁻¹))
      = ∫ x : ℝ in (-σ₁)..σ,
        (((↑x : ℂ) - ↑T * Complex.I)⁻¹ - ((↑x : ℂ) + ↑T * Complex.I)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    rw [show ((↑x : ℂ) + ↑(-T) * Complex.I) = ((↑x : ℂ) - ↑T * Complex.I) by
      push_cast
      ring]
  rw [hcongr]
  exact winding_rect σ₁ σ T hσ hσ₁ hT

/-- **Perron's `2π`**: the boundary integral of `exp(z·a)/z` equals that of `1/z`,
because `exp(z·a)/z − 1/z = pG a z` is entire and the rectangle boundary integrals
of entire functions vanish. -/
theorem bdry_exp_div (a : ℝ) (σ₁ σ T : ℝ) (hσ : σ ≠ 0) (hσ₁ : σ₁ ≠ 0) (hT : 0 < T) :
    bdry (fun z : ℂ => Complex.exp (z * (a : ℂ)) / z) σ₁ σ T
      = Complex.I * ↑(2 * (Real.arctan (σ / T) + Real.arctan (σ₁ / T)
          + Real.arctan (T / σ) + Real.arctan (T / σ₁))) := by
  have hne_b : ∀ x : ℝ, ((↑x : ℂ) + ↑(-T) * Complex.I) ≠ 0 := by
    intro x h
    have him : ((↑x : ℂ) + ↑(-T) * Complex.I).im = -T := by simp
    rw [h] at him
    simp only [Complex.zero_im] at him
    exact hT.ne' (by linarith)
  have hne_t : ∀ x : ℝ, ((↑x : ℂ) + ↑T * Complex.I) ≠ 0 := by
    intro x h
    have him : ((↑x : ℂ) + ↑T * Complex.I).im = T := by simp
    rw [h] at him
    simp only [Complex.zero_im] at him
    exact hT.ne' him.symm
  have hne_r : ∀ y : ℝ, ((σ : ℂ) + ↑y * Complex.I) ≠ 0 := by
    intro y h
    have hre : ((σ : ℂ) + ↑y * Complex.I).re = σ := by simp
    rw [h] at hre
    simp only [Complex.zero_re] at hre
    exact hσ hre.symm
  have hne_l : ∀ y : ℝ, ((↑(-σ₁) : ℂ) + ↑y * Complex.I) ≠ 0 := by
    intro y h
    have hre : ((↑(-σ₁) : ℂ) + ↑y * Complex.I).re = -σ₁ := by simp
    rw [h] at hre
    simp only [Complex.zero_re] at hre
    exact hσ₁ (by linarith [hre])
  have cB : Continuous (fun x : ℝ => (↑x : ℂ) + ↑(-T) * Complex.I) := by fun_prop
  have cT : Continuous (fun x : ℝ => (↑x : ℂ) + ↑T * Complex.I) := by fun_prop
  have cR : Continuous (fun y : ℝ => (↑σ : ℂ) + ↑y * Complex.I) := by fun_prop
  have cL : Continuous (fun y : ℝ => (↑(-σ₁) : ℂ) + ↑y * Complex.I) := by fun_prop
  have e1 : (∫ x : ℝ in (-σ₁)..σ,
        Complex.exp ((↑x + ↑(-T) * Complex.I) * (a : ℂ)) / (↑x + ↑(-T) * Complex.I))
      = (∫ x : ℝ in (-σ₁)..σ, pG a (↑x + ↑(-T) * Complex.I))
        + (∫ x : ℝ in (-σ₁)..σ, ((↑x : ℂ) + ↑(-T) * Complex.I)⁻¹) := by
    have hA : IntervalIntegrable (fun x : ℝ => pG a (↑x + ↑(-T) * Complex.I))
        MeasureTheory.volume (-σ₁) σ :=
      ((pG_continuous a).comp cB).intervalIntegrable (-σ₁) σ
    have hB : IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑(-T) * Complex.I)⁻¹)
        MeasureTheory.volume (-σ₁) σ :=
      intervalIntegrable_inv_horizontal' (-T) (neg_ne_zero.mpr hT.ne') (-σ₁) σ
    calc (∫ x : ℝ in (-σ₁)..σ,
          Complex.exp ((↑x + ↑(-T) * Complex.I) * (a : ℂ)) / (↑x + ↑(-T) * Complex.I))
        = ∫ x : ℝ in (-σ₁)..σ, (pG a (↑x + ↑(-T) * Complex.I)
            + ((↑x : ℂ) + ↑(-T) * Complex.I)⁻¹) := by
          apply intervalIntegral.integral_congr
          intro x _
          simpa only [one_div] using exp_div_eq_pG_add a (hne_b x)
      _ = _ := intervalIntegral.integral_add hA hB
  have e2 : (∫ x : ℝ in (-σ₁)..σ,
        Complex.exp ((↑x + ↑T * Complex.I) * (a : ℂ)) / (↑x + ↑T * Complex.I))
      = (∫ x : ℝ in (-σ₁)..σ, pG a (↑x + ↑T * Complex.I))
        + (∫ x : ℝ in (-σ₁)..σ, ((↑x : ℂ) + ↑T * Complex.I)⁻¹) := by
    have hA : IntervalIntegrable (fun x : ℝ => pG a (↑x + ↑T * Complex.I))
        MeasureTheory.volume (-σ₁) σ :=
      ((pG_continuous a).comp cT).intervalIntegrable (-σ₁) σ
    have hB : IntervalIntegrable (fun x : ℝ => ((↑x : ℂ) + ↑T * Complex.I)⁻¹)
        MeasureTheory.volume (-σ₁) σ :=
      intervalIntegrable_inv_horizontal' T hT.ne' (-σ₁) σ
    calc (∫ x : ℝ in (-σ₁)..σ,
          Complex.exp ((↑x + ↑T * Complex.I) * (a : ℂ)) / (↑x + ↑T * Complex.I))
        = ∫ x : ℝ in (-σ₁)..σ, (pG a (↑x + ↑T * Complex.I)
            + ((↑x : ℂ) + ↑T * Complex.I)⁻¹) := by
          apply intervalIntegral.integral_congr
          intro x _
          simpa only [one_div] using exp_div_eq_pG_add a (hne_t x)
      _ = _ := intervalIntegral.integral_add hA hB
  have e3 : (∫ y : ℝ in (-T)..T,
        Complex.exp ((↑σ + ↑y * Complex.I) * (a : ℂ)) / (↑σ + ↑y * Complex.I))
      = (∫ y : ℝ in (-T)..T, pG a (↑σ + ↑y * Complex.I))
        + (∫ y : ℝ in (-T)..T, ((σ : ℂ) + ↑y * Complex.I)⁻¹) := by
    have hA : IntervalIntegrable (fun y : ℝ => pG a (↑σ + ↑y * Complex.I))
        MeasureTheory.volume (-T) T :=
      ((pG_continuous a).comp cR).intervalIntegrable (-T) T
    have hB : IntervalIntegrable (fun y : ℝ => ((σ : ℂ) + ↑y * Complex.I)⁻¹)
        MeasureTheory.volume (-T) T :=
      intervalIntegrable_inv_vertical' σ hσ (-T) T
    calc (∫ y : ℝ in (-T)..T,
          Complex.exp ((↑σ + ↑y * Complex.I) * (a : ℂ)) / (↑σ + ↑y * Complex.I))
        = ∫ y : ℝ in (-T)..T, (pG a (↑σ + ↑y * Complex.I)
            + ((σ : ℂ) + ↑y * Complex.I)⁻¹) := by
          apply intervalIntegral.integral_congr
          intro y _
          simpa only [one_div] using exp_div_eq_pG_add a (hne_r y)
      _ = _ := intervalIntegral.integral_add hA hB
  have e4 : (∫ y : ℝ in (-T)..T,
        Complex.exp ((↑(-σ₁) + ↑y * Complex.I) * (a : ℂ)) / (↑(-σ₁) + ↑y * Complex.I))
      = (∫ y : ℝ in (-T)..T, pG a (↑(-σ₁) + ↑y * Complex.I))
        + (∫ y : ℝ in (-T)..T, ((↑(-σ₁) : ℂ) + ↑y * Complex.I)⁻¹) := by
    have hA : IntervalIntegrable (fun y : ℝ => pG a (↑(-σ₁) + ↑y * Complex.I))
        MeasureTheory.volume (-T) T :=
      ((pG_continuous a).comp cL).intervalIntegrable (-T) T
    have hB : IntervalIntegrable (fun y : ℝ => ((↑(-σ₁) : ℂ) + ↑y * Complex.I)⁻¹)
        MeasureTheory.volume (-T) T :=
      intervalIntegrable_inv_vertical' (-σ₁) (neg_ne_zero.mpr hσ₁) (-T) T
    calc (∫ y : ℝ in (-T)..T,
          Complex.exp ((↑(-σ₁) + ↑y * Complex.I) * (a : ℂ)) / (↑(-σ₁) + ↑y * Complex.I))
        = ∫ y : ℝ in (-T)..T, (pG a (↑(-σ₁) + ↑y * Complex.I)
            + ((↑(-σ₁) : ℂ) + ↑y * Complex.I)⁻¹) := by
          apply intervalIntegral.integral_congr
          intro y _
          simpa only [one_div] using exp_div_eq_pG_add a (hne_l y)
      _ = _ := intervalIntegral.integral_add hA hB
  have hP : bdry (pG a) σ₁ σ T = 0 := bdry_pG_zero a σ₁ σ T
  have hI := bdry_inv σ₁ σ T hσ hσ₁ hT
  unfold bdry at hP hI ⊢
  rw [e1, e2, e3, e4]
  linear_combination hP + hI

/-! ### Stage ⑤: the decay of the three auxiliary edges -/

/-- Pointwise decay of the kernel on the left vertical edge. -/
theorem pK_left_pointwise (a σ₁ : ℝ) (hσ₁ : 0 < σ₁) (y : ℝ) :
    ‖pK a (↑(-σ₁) + ↑y * Complex.I)‖ ≤ Real.exp (-(σ₁ * a)) / σ₁ := by
  rw [norm_pK]
  have hre : ((↑(-σ₁) : ℂ) + ↑y * Complex.I).re = -σ₁ := by simp
  rw [hre]
  have hnorm : σ₁ ≤ ‖((↑(-σ₁) : ℂ) + ↑y * Complex.I)‖ := by
    have h1 := Complex.abs_re_le_norm ((↑(-σ₁) : ℂ) + ↑y * Complex.I)
    have h2 : ((↑(-σ₁) : ℂ) + ↑y * Complex.I).re = -σ₁ := by simp
    rw [h2, abs_neg, abs_of_pos hσ₁] at h1
    exact h1
  have hrec : (1 : ℝ) / ‖((↑(-σ₁) : ℂ) + ↑y * Complex.I)‖ ≤ 1 / σ₁ :=
    one_div_le_one_div_of_le hσ₁ hnorm
  calc Real.exp (-σ₁ * a) / ‖((↑(-σ₁) : ℂ) + ↑y * Complex.I)‖
      = Real.exp (-σ₁ * a) * (1 / ‖((↑(-σ₁) : ℂ) + ↑y * Complex.I)‖) := by ring
    _ ≤ Real.exp (-σ₁ * a) * (1 / σ₁) :=
        mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
    _ = Real.exp (-(σ₁ * a)) / σ₁ := by ring

/-- **The left vertical edge decays like `e^{-σ₁a}/σ₁`.** -/
theorem left_edge_bound (a σ₁ T : ℝ) (hσ₁ : 0 < σ₁) :
    ‖∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)‖
      ≤ (Real.exp (-(σ₁ * a)) / σ₁) * |T - -T| :=
  intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y _ => pK_left_pointwise a σ₁ hσ₁ y)

/-- The same bound in the shape `2·|T|·e^{-σ₁a}/σ₁`. -/
theorem left_edge_bound_two (a σ₁ T : ℝ) (hσ₁ : 0 < σ₁) :
    ‖∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)‖
      ≤ 2 * |T| * (Real.exp (-(σ₁ * a)) / σ₁) := by
  have h := left_edge_bound a σ₁ T hσ₁
  have hlen : |T - -T| = 2 * |T| := by
    rw [show T - -T = 2 * T by ring, abs_mul]
    norm_num
  rw [hlen] at h
  calc ‖∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)‖
      ≤ (Real.exp (-(σ₁ * a)) / σ₁) * (2 * |T|) := h
    _ = 2 * |T| * (Real.exp (-(σ₁ * a)) / σ₁) := by ring

/-- `∫_{A}^{B} e^x dx = e^B − e^A`. -/
theorem integral_exp_interval (A B : ℝ) :
    ∫ x : ℝ in A..B, Real.exp x = Real.exp B - Real.exp A := by
  have hd : ∀ x ∈ Set.uIcc A B, HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ => Real.hasDerivAt_exp x
  have hint : IntervalIntegrable Real.exp MeasureTheory.volume A B :=
    Real.continuous_exp.intervalIntegrable A B
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

/-- `∫_{−σ₁}^{σ} e^{xa} dx = (e^{σa} − e^{−σ₁a})/a` — the exact value. -/
theorem integral_exp_mul_eq {a σ₁ σ : ℝ} (ha : a ≠ 0) :
    ∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a)
      = (Real.exp (σ * a) - Real.exp ((-σ₁) * a)) / a := by
  have hcomm : ∀ x : ℝ, Real.exp (x * a) = Real.exp (a * x) := fun x => by
    rw [mul_comm x a]
  simp only [hcomm]
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (a := -σ₁) (b := σ) (c := a) ha]
  rw [integral_exp_interval, smul_eq_mul]
  field_simp

/-- **The exponential tail is bounded by `e^{σa}/a`** for `a > 0`. -/
theorem integral_exp_mul_le {a σ₁ σ : ℝ} (ha : 0 < a) :
    ∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a) ≤ Real.exp (σ * a) / a := by
  rw [integral_exp_mul_eq ha.ne']
  have hpos : 0 < Real.exp ((-σ₁) * a) := Real.exp_pos _
  have hle : Real.exp (σ * a) - Real.exp ((-σ₁) * a) ≤ Real.exp (σ * a) := by linarith
  have hden : 0 < a := ha
  rw [div_le_div_iff_of_pos_right hden]  -- or: exact div_le_div_of_nonneg_right
  linarith

/-- Pointwise decay on a horizontal edge `Im = s`. -/
theorem pK_horizontal_pointwise (a s : ℝ) (hs : s ≠ 0) (x : ℝ) :
    ‖pK a (↑x + ↑s * Complex.I)‖ ≤ Real.exp (x * a) / |s| := by
  rw [norm_pK]
  have hre : ((↑x : ℂ) + ↑s * Complex.I).re = x := by simp
  rw [hre]
  have hnorm : |s| ≤ ‖((↑x : ℂ) + ↑s * Complex.I)‖ := by
    have h1 := Complex.abs_im_le_norm ((↑x : ℂ) + ↑s * Complex.I)
    have h2 : ((↑x : ℂ) + ↑s * Complex.I).im = s := by simp
    rwa [h2] at h1
  have hpos : (0 : ℝ) < |s| := abs_pos.mpr hs
  have hrec : (1 : ℝ) / ‖((↑x : ℂ) + ↑s * Complex.I)‖ ≤ 1 / |s| :=
    one_div_le_one_div_of_le hpos hnorm
  calc Real.exp (x * a) / ‖((↑x : ℂ) + ↑s * Complex.I)‖
      = Real.exp (x * a) * (1 / ‖((↑x : ℂ) + ↑s * Complex.I)‖) := by ring
    _ ≤ Real.exp (x * a) * (1 / |s|) :=
        mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
    _ = Real.exp (x * a) / |s| := by ring

/-- The kernel restricted to a horizontal line (nonzero imaginary part) is continuous. -/
theorem pK_line_continuous (a s : ℝ) (hs : s ≠ 0) :
    Continuous (fun x : ℝ => pK a (↑x + ↑s * Complex.I)) := by
  have hpath : Continuous fun x : ℝ => ((↑x : ℂ) + ↑s * Complex.I) := by fun_prop
  have hne : ∀ x : ℝ, ((↑x : ℂ) + ↑s * Complex.I) ≠ 0 := by
    intro x h
    have him : ((↑x : ℂ) + ↑s * Complex.I).im = s := by simp
    rw [h] at him
    simp only [Complex.zero_im] at him
    exact hs him.symm
  unfold pK
  exact Continuous.div (by fun_prop) hpath hne

/-- **The horizontal edge is `O(e^{σa}/(a|s|))`**, uniformly in `σ₁`. -/
theorem horizontal_decay (a σ₁ σ s : ℝ) (ha : 0 < a) (hs : s ≠ 0) (hle : -σ₁ ≤ σ) :
    ‖∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ (Real.exp (σ * a) / a) / |s| := by
  have hcont1 : Continuous (fun x : ℝ => ‖pK a (↑x + ↑s * Complex.I)‖) :=
    continuous_norm.comp (pK_line_continuous a s hs)
  have hcont2 : Continuous (fun x : ℝ => Real.exp (x * a) / |s|) := by
    have hpos : (0 : ℝ) < |s| := abs_pos.mpr hs
    fun_prop (disch := positivity)
  have hstep1 : ‖∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑s * Complex.I)‖
      ≤ ∫ x : ℝ in (-σ₁)..σ, ‖pK a (↑x + ↑s * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have hstep2 : (∫ x : ℝ in (-σ₁)..σ, ‖pK a (↑x + ↑s * Complex.I)‖)
      ≤ ∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a) / |s| := by
    apply intervalIntegral.integral_mono_on hle
    · exact hcont1.intervalIntegrable (-σ₁) σ
    · exact hcont2.intervalIntegrable (-σ₁) σ
    · intro x _
      exact pK_horizontal_pointwise a s hs x
  have hstep3 : (∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a) / |s|)
      ≤ (Real.exp (σ * a) / a) / |s| := by
    have hcongr : (∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a) / |s|)
        = (1 / |s|) * ∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only
      ring
    rw [hcongr]
    have hb := integral_exp_mul_le (σ₁ := σ₁) (σ := σ) ha
    have hpos : (0 : ℝ) < |s| := abs_pos.mpr hs
    calc (1 / |s|) * ∫ x : ℝ in (-σ₁)..σ, Real.exp (x * a)
        ≤ (1 / |s|) * (Real.exp (σ * a) / a) := by
          apply mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (Real.exp (σ * a) / a) / |s| := by ring
  linarith [hstep1, hstep2, hstep3]

/-! ### Stage ⑥: Perron's truncation error for one `b` -/

/-- **The arctan sum is exactly `π`** (no limit needed). -/
theorem winding_sum_eq_pi {σ σ₁ T : ℝ} (hσ : 0 < σ) (hσ₁ : 0 < σ₁) (hT : 0 < T) :
    Real.arctan (σ / T) + Real.arctan (σ₁ / T) + Real.arctan (T / σ)
        + Real.arctan (T / σ₁) = Real.pi := by
  have h1 : Real.arctan (σ / T) + Real.arctan (T / σ) = Real.pi / 2 := by
    have hx : 0 < σ / T := by positivity
    have h := arctan_add_arctan_inv hx
    rwa [show (σ / T)⁻¹ = T / σ by rw [inv_div]] at h
  have h2 : Real.arctan (σ₁ / T) + Real.arctan (T / σ₁) = Real.pi / 2 := by
    have hx : 0 < σ₁ / T := by positivity
    have h := arctan_add_arctan_inv hx
    rwa [show (σ₁ / T)⁻¹ = T / σ₁ by rw [inv_div]] at h
  linarith

/-- **Perron's truncation error, for one frequency.**  The truncated Perron integral
at abscissa `σ` is `2π` up to the two horizontal edges (`O(e^{σa}/(aT))`) and the
left vertical edge (`O(e^{-σ₁a}/σ₁)`, which tends to `0`). -/
theorem perron_R_bound (a σ σ₁ T : ℝ) (ha : 0 < a) (hσ : 0 < σ) (hσ₁ : 0 < σ₁) (hT : 0 < T) :
    ‖(∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)) - ↑(2 * Real.pi)‖
      ≤ 2 * ((Real.exp (σ * a) / a) / T) + 2 * T * (Real.exp (-(σ₁ * a)) / σ₁) := by
  have hle : -σ₁ ≤ σ := by linarith
  have hbd := bdry_exp_div a σ₁ σ T hσ.ne' hσ₁.ne' hT
  rw [winding_sum_eq_pi hσ hσ₁ hT] at hbd
  have hbd' : ((∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
        - ∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I))
      + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
      - Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I))
      = Complex.I * ↑(2 * Real.pi) := by
    simpa [bdry, pK] using hbd
  have hkey : Complex.I * ((∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
        - ↑(2 * Real.pi))
      = -((∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
          - (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I)))
        + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)) := by
    linear_combination hbd'
  have hnormI : ‖Complex.I * ((∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
        - ↑(2 * Real.pi))‖
      = ‖(∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)) - ↑(2 * Real.pi)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [← hnormI, hkey]
  have hstep : ‖-((∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
        - (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I)))
      + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I))‖
      ≤ ‖((∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
        - (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I)))‖
        + ‖∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)‖ := by
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
  have hPQ : ‖((∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
        - (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I)))‖
      ≤ 2 * ((Real.exp (σ * a) / a) / T) := by
    have h1 := horizontal_decay a σ₁ σ (-T) ha (neg_ne_zero.mpr hT.ne') hle
    have h2 := horizontal_decay a σ₁ σ T ha hT.ne' hle
    rw [abs_neg, abs_of_pos hT] at h1
    rw [abs_of_pos hT] at h2
    have hs := norm_sub_le (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑(-T) * Complex.I))
      (∫ x : ℝ in (-σ₁)..σ, pK a (↑x + ↑T * Complex.I))
    linarith
  have hL : ‖∫ y : ℝ in (-T)..T, pK a (↑(-σ₁) + ↑y * Complex.I)‖
      ≤ 2 * T * (Real.exp (-(σ₁ * a)) / σ₁) := by
    have h := left_edge_bound_two a σ₁ T hσ₁
    rwa [abs_of_pos hT] at h
  linarith [hstep, hPQ, hL]

/-- The left-edge term can be made smaller than any `ε > 0` by taking `σ₁` large. -/
theorem exists_sigma1_decay (a T ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ 2 * T * (Real.exp (-(σ₁ * a)) / σ₁) < ε := by
  by_cases hT : 0 < T
  · refine ⟨2 * T / ε + 1, by positivity, ?_⟩
    have hσ1 : 0 < 2 * T / ε + 1 := by positivity
    have hexp : Real.exp (-((2 * T / ε + 1) * a)) ≤ 1 := by
      have h : Real.exp (-((2 * T / ε + 1) * a)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (by nlinarith)
      simpa using h
    have hlt : 2 * T / (2 * T / ε + 1) < ε := by
      rw [div_lt_iff₀ hσ1]
      have heq : ε * (2 * T / ε + 1) = 2 * T + ε := by
        field_simp
        try ring
      rw [heq]
      linarith
    calc 2 * T * (Real.exp (-((2 * T / ε + 1) * a)) / (2 * T / ε + 1))
        ≤ 2 * T * (1 / (2 * T / ε + 1)) := by
          have hdiv : Real.exp (-((2 * T / ε + 1) * a)) / (2 * T / ε + 1)
              ≤ 1 / (2 * T / ε + 1) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right hexp (by positivity)
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * T / (2 * T / ε + 1) := by ring
      _ < ε := hlt
  · push_neg at hT
    refine ⟨1, one_pos, ?_⟩
    have hexp : Real.exp (-(1 * a)) ≤ 1 := by
      have h : Real.exp (-(1 * a)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      simpa using h
    have hdiv : Real.exp (-(1 * a)) / 1 ≤ 1 := by
      rw [div_one]
      exact hexp
    have hnonneg : (0 : ℝ) ≤ Real.exp (-(1 * a)) / 1 := by
      rw [div_one]
      exact (Real.exp_pos _).le
    nlinarith

/-- **The Perron value `2π` is attained up to `2e^{σa}/(aT) + ε`.** -/
theorem perron_R_near (a σ T : ℝ) (ha : 0 < a) (hσ : 0 < σ) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ‖(∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)) - ↑(2 * Real.pi)‖
        < 2 * ((Real.exp (σ * a) / a) / T) + ε := by
  obtain ⟨σ₁, hσ₁, hdec⟩ := exists_sigma1_decay a T ε ha hε
  refine ⟨σ₁, hσ₁, lt_of_le_of_lt (perron_R_bound a σ σ₁ T ha hσ hσ₁ hT) ?_⟩
  linarith

/-- **The Perron statement in the shape of the frozen problem**: the normalised
truncated integral equals `1` up to `(1/2π)(2e^{σa}/(aT) + ε)`. -/
theorem perron_one_near (a σ T : ℝ) (ha : 0 < a) (hσ : 0 < σ) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ‖(1 : ℂ) - (1 / (2 * (Real.pi : ℂ)))
          * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))‖
        < (1 / (2 * Real.pi)) * (2 * ((Real.exp (σ * a) / a) / T) + ε) := by
  obtain ⟨σ₁, hσ₁, h⟩ := perron_R_near a σ T ha hσ hT hε
  refine ⟨σ₁, hσ₁, ?_⟩
  have hc2 : (1 / (2 * (Real.pi : ℂ))) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; ring]
    field_simp
  have hkey : (1 : ℂ) - (1 / (2 * (Real.pi : ℂ)))
        * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
      = -((1 / (2 * (Real.pi : ℂ)))
        * ((∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)) - ↑(2 * Real.pi))) := by
    rw [mul_sub, hc2]
    ring
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hkey, norm_neg, norm_mul, hnorm]
  exact mul_lt_mul_of_pos_left h (by positivity)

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

namespace PerronWindow

/-- For `b ≤ N`, `σ · log (X/b) ≤ 2` with `σ = 1/log N`. -/
theorem sigma_mul_log_le_two {N b : ℕ} (hN : 3 ≤ N) (hb : 0 < b) (h : b ≤ N) :
    (Real.log (X N / (b : ℝ))) / Real.log (N : ℝ) ≤ 2 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  -- `log (X/b) ≤ log X`
  have h1 : Real.log (X N / (b : ℝ)) ≤ Real.log (X N) := by
    have hpos : 0 < X N := X_pos N
    have : Real.log (X N / (b : ℝ)) = Real.log (X N) - Real.log (b : ℝ) :=
      Real.log_div hpos.ne' hbR.ne'
    have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
    linarith
  -- `log X ≤ log (2 * N)`
  have hX2 : X N ≤ 2 * (N : ℝ) := by
    unfold X
    have : (0 : ℝ) ≤ (N : ℝ) := by linarith
    linarith
  have h2 : Real.log (X N) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (X_pos N) hX2
  have h3 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNR
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [div_le_iff₀ hlogN]
  nlinarith [h1, h2, h3, hlogN, hlog2, hlog2pos]

/-- Consequently `e^{σ·log Y} ≤ e²`, a uniform bound. -/
theorem exp_sigma_log_le {N b : ℕ} (hN : 3 ≤ N) (hb : 0 < b) (h : b ≤ N) :
    Real.exp ((Real.log (X N / (b : ℝ))) / Real.log (N : ℝ)) ≤ Real.exp 2 :=
  Real.exp_le_exp.mpr (sigma_mul_log_le_two hN hb h)

end PerronWindow

namespace PerronWindow

/-- A crude numeric bound `e² ≤ 9` (from `e < 3`). -/
theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- `1/log (X/b) ≤ 2N+2` for `0 < b ≤ N`. -/
theorem ainv_le {N b : ℕ} (hb : 0 < b) (h : b ≤ N) :
    1 / Real.log (X N / (b : ℝ)) ≤ 2 * (N : ℝ) + 2 := by
  have hpos : 0 < 1 / (2 * (N : ℝ) + 2) := by positivity
  have hlow := log_lower_of_le (N := N) hb h
  have h := one_div_le_one_div_of_le hpos hlow
  rwa [one_div_one_div] at h

/-- **Per-b Perron bound with an explicit constant.**  For `0 < b ≤ N` and `T ≥ 1`,
the normalised truncated integral at the single frequency `log (X/b)` is within
`12·N/T` of `1`. -/
theorem perron_single_bound {N b : ℕ} {T : ℝ} (hN : 3 ≤ N) (hb : 0 < b) (hbN : b ≤ N)
    (hT : 1 ≤ T) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ‖(1 : ℂ) - (1 / (2 * (Real.pi : ℂ)))
          * (∫ y : ℝ in (-T)..T,
              pK (Real.log (X N / (b : ℝ))) (↑(sigma N) + ↑y * Complex.I))‖
        ≤ 12 * (N : ℝ) / T := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbN' : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbN
  have ha : 0 < Real.log (X N / (b : ℝ)) := by
    have hY : 1 < X N / (b : ℝ) := (one_lt_X_div_iff (N := N) hb).mpr hbN
    exact Real.log_pos hY
  have hσ : 0 < sigma N := sigma_pos hN
  have hT0 : 0 < T := by linarith
  have hε : (0 : ℝ) < (N : ℝ) / T := by positivity
  obtain ⟨σ₁, hσ₁, hbd⟩ :=
    perron_one_near (Real.log (X N / (b : ℝ))) (sigma N) T ha hσ hT0 hε
  refine ⟨σ₁, hσ₁, le_of_lt (lt_of_lt_of_le hbd ?_)⟩
  -- numeric comparison
  have hE : Real.exp (sigma N * Real.log (X N / (b : ℝ))) ≤ 9 := by
    have h2 : sigma N * Real.log (X N / (b : ℝ))
        = (Real.log (X N / (b : ℝ))) / Real.log (N : ℝ) := by
      unfold sigma
      ring
    rw [h2]
    exact le_trans (exp_sigma_log_le hN hb hbN) (by
      have := exp_two_le_nine
      exact this)
  have hA : 1 / Real.log (X N / (b : ℝ)) ≤ 2 * (N : ℝ) + 2 := ainv_le hb hbN
  have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hEA : Real.exp (sigma N * Real.log (X N / (b : ℝ))) / Real.log (X N / (b : ℝ))
      ≤ 9 * (2 * (N : ℝ) + 2) := by
    rw [div_eq_mul_inv]
    have := mul_le_mul hE hA (by positivity) (by norm_num : (0:ℝ) ≤ 9)
    simpa [one_div] using this
  rw [le_div_iff₀ hT0]
  have hexpand : (1 / (2 * Real.pi)) * (2 * ((Real.exp (sigma N * Real.log (X N / (b : ℝ)))
      / Real.log (X N / (b : ℝ))) / T) + (N : ℝ) / T) * T
      = (1 / (2 * Real.pi)) * (2 * (Real.exp (sigma N * Real.log (X N / (b : ℝ)))
      / Real.log (X N / (b : ℝ))) + (N : ℝ)) := by
    field_simp
    try ring
  rw [hexpand]
  have hkey : (1 / (2 * Real.pi)) * (2 * 9 * (2 * (N : ℝ) + 2) + (N : ℝ)) ≤ 12 * (N : ℝ) := by
    have hden : 0 < 2 * Real.pi := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hstep : (1 / (2 * Real.pi)) * (2 * (Real.exp (sigma N * Real.log (X N / (b : ℝ)))
      / Real.log (X N / (b : ℝ))) + (N : ℝ))
      ≤ (1 / (2 * Real.pi)) * (2 * 9 * (2 * (N : ℝ) + 2) + (N : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [hEA]
  linarith [hstep, hkey]

end PerronWindow

namespace PerronWindow

/-- The kernel restricted to a vertical line away from the origin is continuous. -/
theorem pK_vert_continuous (a σ : ℝ) (hσ : σ ≠ 0) :
    Continuous (fun y : ℝ => pK a (↑σ + ↑y * Complex.I)) := by
  have hpath : Continuous fun y : ℝ => ((↑σ : ℂ) + ↑y * Complex.I) := by fun_prop
  have hne : ∀ y : ℝ, ((↑σ : ℂ) + ↑y * Complex.I) ≠ 0 := by
    intro y h
    have hre : ((↑σ : ℂ) + ↑y * Complex.I).re = σ := by simp
    rw [h] at hre
    simp only [Complex.zero_re] at hre
    exact hσ hre.symm
  unfold pK
  exact Continuous.div (by fun_prop) hpath hne

/-- **Interchange the integral with the finite sum over the coefficient family.** -/
theorem integral_finset_kernel (a : ℕ → ℕ → ℂ) (B : Finset (ℕ × ℕ)) {N : ℕ} {σ T : ℝ}
    (hσ : σ ≠ 0) :
    (∫ t : ℝ in (-T)..T,
        ∑ b ∈ B, a b.1 b.2
          * pK (Real.log (X N / ((b.1 * b.2 : ℕ) : ℝ))) (↑σ + ↑t * Complex.I))
      = ∑ b ∈ B, a b.1 b.2
          * (∫ t : ℝ in (-T)..T,
              pK (Real.log (X N / ((b.1 * b.2 : ℕ) : ℝ))) (↑σ + ↑t * Complex.I)) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro b _
    exact intervalIntegral.integral_const_mul _ _
  · intro b _
    exact (continuous_const.mul (pK_vert_continuous _ σ hσ)).intervalIntegrable (-T) T

end PerronWindow

/-- **A rectangle that does not enclose the origin has winding number zero.** -/
theorem winding_rect_zero (L R T : ℝ) (hL : 0 < L) (hLR : L ≤ R) (hT : 0 < T) :
    (∫ x : ℝ in L..R,
        (((x : ℂ) - ↑T * Complex.I)⁻¹ - ((x : ℂ) + ↑T * Complex.I)⁻¹))
      + Complex.I * (∫ y : ℝ in (-T)..T, ((R : ℂ) + ↑y * Complex.I)⁻¹)
      - Complex.I * (∫ y : ℝ in (-T)..T, ((L : ℂ) + ↑y * Complex.I)⁻¹) = 0 := by
  have hH := integral_inv_horizontal_diff (-L) R T hT
  rw [show (-(-L)) = L by ring] at hH
  rw [hH]
  rw [integral_inv_vertical R T (ne_of_gt (lt_of_lt_of_le hL hLR))]
  rw [integral_inv_vertical L T (ne_of_gt hL)]
  have hRpos : 0 < R := lt_of_lt_of_le hL hLR
  have h1 : Real.arctan (R / T) + Real.arctan (T / R) = Real.pi / 2 := by
    have hx : 0 < R / T := by positivity
    have h := arctan_add_arctan_inv hx
    rwa [show (R / T)⁻¹ = T / R by rw [inv_div]] at h
  have h2 : Real.arctan (L / T) + Real.arctan (T / L) = Real.pi / 2 := by
    have hx : 0 < L / T := by positivity
    have h := arctan_add_arctan_inv hx
    rwa [show (L / T)⁻¹ = T / L by rw [inv_div]] at h
  have hkey : (2 : ℝ) * (Real.arctan (R / T) - Real.arctan (L / T))
      + 2 * Real.arctan (T / R) - 2 * Real.arctan (T / L) = 0 := by
    linarith
  have hkeyC := congrArg ((↑) : ℝ → ℂ) hkey
  push_cast at hkeyC
  push_cast
  linear_combination Complex.I * hkeyC

namespace PerronWindow

/-! ### Stage ⑦: the `a < 0` branch (indicator `0`)

For `b > N` the frequency `a = log (X/b)` is negative.  Then we push the contour
to the **right** instead of the left: the rectangle `[σ, R]` no longer encloses the
origin, so its boundary integral is `0`, and the far edge decays like `e^{Ra}/R`.
-/

/-- `∫_σ^R e^{xa} ≤ e^{σa}/(-a)` for `a < 0`. -/
theorem integral_exp_mul_le_neg {a σ R : ℝ} (ha : a < 0) (hσR : σ ≤ R) :
    ∫ x : ℝ in σ..R, Real.exp (x * a) ≤ Real.exp (σ * a) / (-a) := by
  have heq := integral_exp_mul_eq (a := a) (σ₁ := -σ) (σ := R) ha.ne
  rw [show -(-σ) = σ by ring] at heq
  rw [heq]
  have hpos : (0 : ℝ) < -a := by linarith
  rw [le_div_iff₀ hpos]
  have hsplit : (Real.exp (R * a) - Real.exp (σ * a)) / a * (-a)
      = Real.exp (σ * a) - Real.exp (R * a) := by
    have h1 : (Real.exp (R * a) - Real.exp (σ * a)) / a * a
        = Real.exp (R * a) - Real.exp (σ * a) := div_mul_cancel₀ _ ha.ne
    have h2 : (Real.exp (R * a) - Real.exp (σ * a)) / a * (-a)
        = -((Real.exp (R * a) - Real.exp (σ * a)) / a * a) := by ring
    rw [h2, h1]
    ring
  rw [hsplit]
  linarith [Real.exp_pos (R * a)]

/-- **The horizontal edge decays on the right**, for `a < 0`. -/
theorem horizontal_decay_neg (a σ R s : ℝ) (ha : a < 0) (hs : s ≠ 0) (hσR : σ ≤ R) :
    ‖∫ x : ℝ in σ..R, pK a (↑x + ↑s * Complex.I)‖
      ≤ (Real.exp (σ * a) / (-a)) / |s| := by
  have hcont1 : Continuous (fun x : ℝ => ‖pK a (↑x + ↑s * Complex.I)‖) :=
    continuous_norm.comp (pK_line_continuous a s hs)
  have hcont2 : Continuous (fun x : ℝ => Real.exp (x * a) / |s|) := by
    have hpos : (0 : ℝ) < |s| := abs_pos.mpr hs
    fun_prop (disch := positivity)
  have hstep1 : ‖∫ x : ℝ in σ..R, pK a (↑x + ↑s * Complex.I)‖
      ≤ ∫ x : ℝ in σ..R, ‖pK a (↑x + ↑s * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hσR
  have hstep2 : (∫ x : ℝ in σ..R, ‖pK a (↑x + ↑s * Complex.I)‖)
      ≤ ∫ x : ℝ in σ..R, Real.exp (x * a) / |s| := by
    apply intervalIntegral.integral_mono_on hσR
    · exact hcont1.intervalIntegrable σ R
    · exact hcont2.intervalIntegrable σ R
    · intro x _
      exact pK_horizontal_pointwise a s hs x
  have hstep3 : (∫ x : ℝ in σ..R, Real.exp (x * a) / |s|)
      ≤ (Real.exp (σ * a) / (-a)) / |s| := by
    have hcongr : (∫ x : ℝ in σ..R, Real.exp (x * a) / |s|)
        = (1 / |s|) * ∫ x : ℝ in σ..R, Real.exp (x * a) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only
      ring
    rw [hcongr]
    have hb := integral_exp_mul_le_neg (σ := σ) (R := R) ha hσR
    calc (1 / |s|) * ∫ x : ℝ in σ..R, Real.exp (x * a)
        ≤ (1 / |s|) * (Real.exp (σ * a) / (-a)) := by
          apply mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (Real.exp (σ * a) / (-a)) / |s| := by ring
  linarith [hstep1, hstep2, hstep3]

/-- Pointwise decay of the kernel on the far vertical edge `Re = R > 0`. -/
theorem pK_right_pointwise (a R : ℝ) (hR : 0 < R) (y : ℝ) :
    ‖pK a (↑R + ↑y * Complex.I)‖ ≤ Real.exp (R * a) / R := by
  rw [norm_pK]
  have hre : ((↑R : ℂ) + ↑y * Complex.I).re = R := by simp
  rw [hre]
  have hnorm : R ≤ ‖((↑R : ℂ) + ↑y * Complex.I)‖ := by
    have h1 := Complex.abs_re_le_norm ((↑R : ℂ) + ↑y * Complex.I)
    have h2 : ((↑R : ℂ) + ↑y * Complex.I).re = R := by simp
    rw [h2, abs_of_pos hR] at h1
    exact h1
  have hrec : (1 : ℝ) / ‖((↑R : ℂ) + ↑y * Complex.I)‖ ≤ 1 / R :=
    one_div_le_one_div_of_le hR hnorm
  calc Real.exp (R * a) / ‖((↑R : ℂ) + ↑y * Complex.I)‖
      = Real.exp (R * a) * (1 / ‖((↑R : ℂ) + ↑y * Complex.I)‖) := by ring
    _ ≤ Real.exp (R * a) * (1 / R) :=
        mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
    _ = Real.exp (R * a) / R := by ring

/-- The far vertical edge is `O(e^{Ra}/R)`. -/
theorem right_edge_bound (a R T : ℝ) (hR : 0 < R) :
    ‖∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I)‖
      ≤ (Real.exp (R * a) / R) * |T - -T| :=
  intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y _ => pK_right_pointwise a R hR y)

end PerronWindow

namespace PerronWindow

/-- **The rectangle `[σ, R]` with `σ > 0` does not enclose the origin**, so the
boundary integral of `exp(z·a)/z` vanishes.  This is `bdry_exp_div` with the
winding sum shown to be `0` instead of `π`. -/
theorem bdry_exp_div_shift (a σ R T : ℝ) (hσ : 0 < σ) (hR : 0 < R) (hT : 0 < T) :
    bdry (fun z : ℂ => Complex.exp (z * (a : ℂ)) / z) (-σ) R T = 0 := by
  have hbd := bdry_exp_div a (-σ) R T (ne_of_gt hR) (neg_ne_zero.mpr hσ.ne') hT
  rw [hbd]
  have hsum : Real.arctan (R / T) + Real.arctan ((-σ) / T) + Real.arctan (T / R)
      + Real.arctan (T / (-σ)) = 0 := by
    have h1 : Real.arctan (R / T) + Real.arctan (T / R) = Real.pi / 2 := by
      have hx : 0 < R / T := by positivity
      have h := arctan_add_arctan_inv hx
      rwa [show (R / T)⁻¹ = T / R by rw [inv_div]] at h
    have h2 : Real.arctan (σ / T) + Real.arctan (T / σ) = Real.pi / 2 := by
      have hx : 0 < σ / T := by positivity
      have h := arctan_add_arctan_inv hx
      rwa [show (σ / T)⁻¹ = T / σ by rw [inv_div]] at h
    rw [show (-σ) / T = -(σ / T) by ring, show T / (-σ) = -(T / σ) by ring,
      Real.arctan_neg, Real.arctan_neg]
    linarith
  rw [hsum]
  simp

/-- **The `a < 0` analogue of `perron_R_bound`**: moving the contour right instead
of left, the truncated integral itself is `O(1/T)`. -/
theorem perron_zero_R_bound (a σ R T : ℝ) (ha : a < 0) (hσ : 0 < σ) (hσR : σ ≤ R)
    (hT : 0 < T) :
    ‖∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)‖
      ≤ 2 * ((Real.exp (σ * a) / (-a)) / T) + 2 * T * (Real.exp (R * a) / R) := by
  have hR : 0 < R := lt_of_lt_of_le hσ hσR
  have hbd := bdry_exp_div_shift a σ R T hσ hR hT
  have hbd' : ((∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
        - ∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I))
      + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I))
      - Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)) = 0 := by
    have h := hbd
    unfold bdry at h
    rw [show (-(-σ) : ℝ) = σ from neg_neg σ] at h
    simpa [pK] using h
  have hkey : Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))
      = ((∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
          - (∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I)))
        + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I)) := by
    linear_combination -hbd'
  have hnormI : ‖Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))‖
      = ‖∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  have hstep : ‖((∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
          - (∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I)))
        + Complex.I * (∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I))‖
      ≤ ‖((∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
          - (∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I)))‖
        + ‖∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I)‖ := by
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
  have hPQ : ‖((∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
        - (∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I)))‖
      ≤ 2 * ((Real.exp (σ * a) / (-a)) / T) := by
    have h1 := horizontal_decay_neg a σ R (-T) ha (neg_ne_zero.mpr hT.ne') hσR
    have h2 := horizontal_decay_neg a σ R T ha hT.ne' hσR
    rw [abs_neg, abs_of_pos hT] at h1
    rw [abs_of_pos hT] at h2
    have hs := norm_sub_le (∫ x : ℝ in σ..R, pK a (↑x + ↑(-T) * Complex.I))
      (∫ x : ℝ in σ..R, pK a (↑x + ↑T * Complex.I))
    linarith
  have hC : ‖∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I)‖
      ≤ 2 * T * (Real.exp (R * a) / R) := by
    have h := right_edge_bound a R T hR
    rw [show |T - -T| = 2 * T from by
      rw [show T - -T = 2 * T by ring, abs_of_pos (by linarith)]]
      at h
    calc ‖∫ y : ℝ in (-T)..T, pK a (↑R + ↑y * Complex.I)‖
        ≤ (Real.exp (R * a) / R) * (2 * T) := h
      _ = 2 * T * (Real.exp (R * a) / R) := by ring
  rw [← hnormI, hkey]
  linarith [hstep, hPQ, hC]

end PerronWindow

namespace PerronWindow

/-- The far edge can be made smaller than any `ε > 0` by taking `R` large (`a < 0`). -/
theorem exists_R_decay (a σ T ε : ℝ) (ha : a < 0) (hσ : 0 < σ) (hT : 0 < T) (hε : 0 < ε) :
    ∃ R : ℝ, σ < R ∧ 2 * T * (Real.exp (R * a) / R) < ε := by
  set R := max (σ + 1) (2 * T / ε + 1) with hRdef
  have hσR : σ < R := by
    have h : σ + 1 ≤ R := by rw [hRdef]; exact le_max_left _ _
    linarith
  have hR : 0 < R := lt_trans hσ hσR
  have hRle : 2 * T / ε + 1 ≤ R := by rw [hRdef]; exact le_max_right _ _
  refine ⟨R, hσR, ?_⟩
  have hexp : Real.exp (R * a) ≤ 1 := by
    have h : Real.exp (R * a) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    simpa using h
  have hlt : 2 * T / R < ε := by
    have hRpos : 0 < 2 * T / ε + 1 := by positivity
    have h1 : 2 * T / R ≤ 2 * T / (2 * T / ε + 1) := by
      apply div_le_div_of_nonneg_left (by positivity) hRpos hRle
    have h2 : 2 * T / (2 * T / ε + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 * T / ε + 1)]
      have heq : ε * (2 * T / ε + 1) = 2 * T + ε := by
        field_simp
      rw [heq]
      linarith
    linarith
  have hstep : 2 * T * (Real.exp (R * a) / R) ≤ 2 * T / R := by
    have h1 : Real.exp (R * a) / R ≤ 1 / R := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    calc 2 * T * (Real.exp (R * a) / R) ≤ 2 * T * (1 / R) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * T / R := by ring
  linarith

/-- **The indicator-`0` statement**: for `a < 0` the normalised truncated integral is
small, with the same `C = 12` constant after substituting `σ = 1/log N`, `a = log(X/b)`. -/
theorem perron_zero_near (a σ T : ℝ) (ha : a < 0) (hσ : 0 < σ) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I))‖
        < (1 / (2 * Real.pi)) * (2 * ((Real.exp (σ * a) / (-a)) / T) + ε) := by
  obtain ⟨R, hσR, hdec⟩ := exists_R_decay a σ T ε ha hσ hT hε
  have hR : 0 < R := lt_of_lt_of_le hσ hσR.le
  have hbd := perron_zero_R_bound a σ R T ha hσ hσR.le hT
  refine ⟨R, hR, ?_⟩
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, hnorm]
  have hstep : ‖∫ y : ℝ in (-T)..T, pK a (↑σ + ↑y * Complex.I)‖
      < 2 * ((Real.exp (σ * a) / (-a)) / T) + ε := by linarith
  exact mul_lt_mul_of_pos_left hstep (by positivity)

end PerronWindow

namespace PerronWindow

/-- A generic finite-sum / integral interchange, for an arbitrary kernel family. -/
theorem integral_finset_kernel_gen {T : ℝ} (B : Finset (ℕ × ℕ)) (a : ℕ → ℕ → ℂ)
    (K : ℕ × ℕ → ℝ → ℂ) (hK : ∀ b ∈ B, Continuous (K b)) :
    (∫ t : ℝ in (-T)..T, ∑ b ∈ B, a b.1 b.2 * K b t)
      = ∑ b ∈ B, a b.1 b.2 * (∫ t : ℝ in (-T)..T, K b t) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro b _
    exact intervalIntegral.integral_const_mul _ _
  · intro b hb
    exact (continuous_const.mul (hK b hb)).intervalIntegrable (-T) T

/-- The frozen kernel is continuous along a vertical line of positive real part. -/
theorem frozen_kernel_continuous (L σ : ℝ) (hσ : σ ≠ 0) :
    Continuous (fun t : ℝ => Complex.exp (((σ : ℂ) + Complex.I * (t : ℂ)) * (L : ℂ))
      / ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  have h := pK_vert_continuous L σ hσ
  refine h.congr ?_
  intro t
  simp [pK, mul_comm]

/-- The arithmetic part of the `C = 12` constant, for the indicator-`0` branch. -/
theorem const_bound {N : ℕ} (hN : 3 ≤ N) {T E A : ℝ} (hT : 0 < T)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hA0 : 0 < A) (hA : 1 / A ≤ 2 * (N : ℝ) + 2) :
    (1 / (2 * Real.pi)) * (2 * (E / A / T) + (N : ℝ) / T) ≤ 12 * (N : ℝ) / T := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hEA : E / A ≤ 2 * (N : ℝ) + 2 := by
    have h1 : E / A = E * (1 / A) := by ring
    rw [h1]
    have hpos : (0 : ℝ) ≤ 1 / A := le_of_lt (div_pos one_pos hA0)
    calc E * (1 / A) ≤ 1 * (2 * (N : ℝ) + 2) :=
          mul_le_mul hE1 hA hpos (by norm_num : (0 : ℝ) ≤ 1)
      _ = 2 * (N : ℝ) + 2 := by ring
  have hnum : 2 * (E / A) + (N : ℝ) ≤ 24 * Real.pi * (N : ℝ) := by
    nlinarith
  rw [le_div_iff₀ hT]
  have heq : (1 / (2 * Real.pi)) * (2 * (E / A / T) + (N : ℝ) / T) * T
      = (2 * (E / A) + (N : ℝ)) / (2 * Real.pi) := by
    field_simp
  rw [heq]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_le_iff₀ h2π]
  linarith

/-- The `C = 12` arithmetic in the indicator-`0` branch, isolated so that the
elaborator never faces the full goal at once. -/
theorem zero_branch_const {N b : ℕ} {T : ℝ} (hN : 3 ≤ N) (hb : 0 < b)
    (hN1 : N + 1 ≤ b) (hT : 0 < T) :
    (1 / (2 * Real.pi)) *
      (2 * (Real.exp (sigma N * Real.log (X N / (b : ℝ))) / (-(Real.log (X N / (b : ℝ)))) / T)
        + (N : ℝ) / T) ≤ 12 * (N : ℝ) / T := by
  have hσ : 0 < sigma N := sigma_pos hN
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hXlt : X N / (b : ℝ) < 1 := by
    rw [div_lt_one hbR]
    have h : ((N : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hN1
    unfold X
    linarith
  have hXpos : 0 < X N / (b : ℝ) := div_pos (X_pos N) hbR
  have ha : Real.log (X N / (b : ℝ)) < 0 := Real.log_neg hXpos hXlt
  have hE1 : Real.exp (sigma N * Real.log (X N / (b : ℝ))) ≤ 1 := by
    have h : sigma N * Real.log (X N / (b : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hσ.le ha.le
    have h2 := Real.exp_le_exp.mpr h
    simpa using h2
  have hE0 : (0 : ℝ) ≤ Real.exp (sigma N * Real.log (X N / (b : ℝ))) := (Real.exp_pos _).le
  have hlow : 1 / (2 * (N : ℝ) + 2) ≤ -(Real.log (X N / (b : ℝ))) := by
    have h := log_upper_of_le hb hN1
    linarith
  have hD : 1 / (-(Real.log (X N / (b : ℝ)))) ≤ 2 * (N : ℝ) + 2 := by
    have hpos : (0 : ℝ) < 1 / (2 * (N : ℝ) + 2) := by positivity
    have h := one_div_le_one_div_of_le hpos hlow
    rwa [one_div_one_div] at h
  have hA0 : (0 : ℝ) < -(Real.log (X N / (b : ℝ))) := by linarith
  exact const_bound hN hT hE0 hE1 hA0 hD

/-- **Pointwise error bound, both branches**, written with the frozen kernel shape. -/
theorem perron_pointwise_bound {N b : ℕ} {T : ℝ} (hN : 3 ≤ N) (hb : 0 < b) (hT : 1 ≤ T) :
    ‖(if b ≤ N then (1 : ℂ) else 0)
      - (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ in (-T)..T,
          Complex.exp ((((sigma N : ℝ) : ℂ) + Complex.I * (t : ℂ))
            * ((Real.log (X N / (b : ℝ))) : ℂ))
          / (((sigma N : ℝ) : ℂ) + Complex.I * (t : ℂ)))‖
      ≤ 12 * (N : ℝ) / T := by
  have hconv : ∀ t : ℝ,
      Complex.exp ((((sigma N : ℝ) : ℂ) + Complex.I * (t : ℂ))
          * ((Real.log (X N / (b : ℝ))) : ℂ))
        / (((sigma N : ℝ) : ℂ) + Complex.I * (t : ℂ))
      = pK (Real.log (X N / (b : ℝ))) (↑(sigma N) + ↑t * Complex.I) := by
    intro t
    simp [pK, mul_comm]
  simp only [hconv]
  by_cases hbN : b ≤ N
  · rw [if_pos hbN]
    obtain ⟨σ₁, -, h⟩ := perron_single_bound hN hb hbN hT
    exact h
  · rw [if_neg hbN]
    simp only [zero_sub, norm_neg]
    push_neg at hbN
    have hbN1 : N + 1 ≤ b := hbN
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hXlt : X N / (b : ℝ) < 1 := by
      rw [div_lt_one hbR]
      have h : ((N : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hbN1
      unfold X
      linarith
    have hXpos : 0 < X N / (b : ℝ) := div_pos (X_pos N) hbR
    have ha : Real.log (X N / (b : ℝ)) < 0 := Real.log_neg hXpos hXlt
    have hσ : 0 < sigma N := sigma_pos hN
    have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
    have hε : (0 : ℝ) < (N : ℝ) / T := by positivity
    obtain ⟨R, -, hbd⟩ :=
      perron_zero_near (Real.log (X N / (b : ℝ))) (sigma N) T ha hσ hT0 hε
    have hc := zero_branch_const hN hb hbN1 hT0
    exact le_of_lt (lt_of_lt_of_le hbd hc)

end PerronWindow

namespace PerronWindow

/-- **The frozen statement** of the twin-primes desk: the weighted Perron rectangle
error with the explicit constant `C = 12`. -/
theorem perron_rectangle_error :
    ∃ C : ℝ, 0 < C ∧ ∀ N M R : ℕ, 3 ≤ N → 0 < M → 0 < R → M * R ≤ N →
      ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℕ → ℂ,
      let B := (Finset.Ioc M (2 * M)).product (Finset.Ioc R (2 * R))
      let X : ℝ := (N : ℝ) + 1 / 2
      let σ : ℝ := 1 / Real.log (N : ℝ)
      let kernel := fun (t : ℝ) (b : ℕ × ℕ) =>
        let s := (σ : ℂ) + Complex.I * (t : ℂ)
        Complex.exp (s * (Real.log (X / ((b.1 * b.2 : ℕ) : ℝ)) : ℂ)) / s
      ‖(∑ b ∈ B.filter (fun b => b.1 * b.2 ≤ N), a b.1 b.2) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ t in -T..T, ∑ b ∈ B, a b.1 b.2 * kernel t b)‖ ≤
        C * (N : ℝ) / T * (∑ b ∈ B, ‖a b.1 b.2‖) := by
  refine ⟨12, by norm_num, ?_⟩
  intro N M R hN hM hR hMR T hT a
  dsimp only
  have hσne : (1 / Real.log (N : ℝ)) ≠ 0 := (sigma_pos hN).ne'
  have hint := integral_finset_kernel_gen (T := T)
    ((Finset.Ioc M (2 * M)).product (Finset.Ioc R (2 * R))) a
    (fun b t => Complex.exp (((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ))
        * ((Real.log (((N : ℝ) + 1 / 2) / ((b.1 * b.2 : ℕ) : ℝ))) : ℂ))
      / ((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    (fun b _ => by
      have h := frozen_kernel_continuous
        (L := Real.log (((N : ℝ) + 1 / 2) / ((b.1 * b.2 : ℕ) : ℝ))) (sigma N) hσne
      simpa only [sigma, X] using h)
  rw [sum_filter_eq_sum_indicator]
  rw [hint]
  rw [Finset.mul_sum]
  have hscale : ∀ b ∈ (Finset.Ioc M (2 * M)).product (Finset.Ioc R (2 * R)),
      (1 / (2 * (Real.pi : ℂ))) * (a b.1 b.2 *
        (∫ t : ℝ in (-T)..T, Complex.exp
          (((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ))
            * ((Real.log (((N : ℝ) + 1 / 2) / ((b.1 * b.2 : ℕ) : ℝ))) : ℂ))
          / ((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ))))
        = a b.1 b.2 * ((1 / (2 * (Real.pi : ℂ))) *
          (∫ t : ℝ in (-T)..T, Complex.exp
            (((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ))
              * ((Real.log (((N : ℝ) + 1 / 2) / ((b.1 * b.2 : ℕ) : ℝ))) : ℂ))
            / ((((1 / Real.log (N : ℝ)) : ℝ) : ℂ) + Complex.I * (t : ℂ)))) := by
    intro b _
    ring
  rw [Finset.sum_congr rfl hscale]
  apply rectangle_error_of_pointwise (C₀ := 12) (N := (N : ℝ)) (T := T)
  intro b hb
  obtain ⟨hb1, hb2⟩ := (Finset.mem_product.mp hb)
  rw [Finset.mem_Ioc] at hb1 hb2
  have hbpos : 0 < b.1 * b.2 := Nat.mul_pos (by omega) (by omega)
  exact perron_pointwise_bound hN hbpos hT

end PerronWindow

/-! ### The frozen task, discharged -/

/-- The exact frozen proposition of `L-twin-primes-vaughan-perron-weighted-rectangle-error`. -/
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
