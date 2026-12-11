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
