import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic

/-!
# Toolkit for primitive-character projection identities

Reusable core for the `ratios-conditional` projection identities on the Goldbach
research desk: rewriting a sum over *primitive* Dirichlet characters of a fixed
level `q` as a Möbius-weighted sum over all characters of the divisors of `q`.

Main results:

* `sum_moebius_div` : `∑_{d ∣ q, e ∣ d} μ(q/d) = if e = q then 1 else 0`.
* `isPrimitive_indicator` : the indicator of primitivity as such a Möbius sum.
* `factorsThrough_iff_conductor_dvd` : `FactorsThrough χ d ↔ conductor χ ∣ d`.
* `sum_isPrimitive_eq_sum_moebius` (filter form) and
  `sum_isPrimitive_eq_sum_level` (divisor-attached form):
  `∑_{χ primitive of level q} g χ
     = ∑_{d ∣ q} μ(q/d) · ∑_{ψ of level d} g (changeLevel ψ)`.

Everything is proved from Mathlib only; the file depends on no extra axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

open scoped Classical BigOperators
open Finset

namespace GoldbachToolkit

variable {q : ℕ} [NeZero q]

/-! ### Lifting characters along a divisor -/

/-- A character of level `q` factors through level `d ∣ q` exactly when it is the
lift (`changeLevel`) of a character of level `d`. -/
lemma factorsThrough_iff_exists_changeLevel {d : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ q) :
    χ.FactorsThrough d ↔
      ∃ ψ : DirichletCharacter ℂ d, DirichletCharacter.changeLevel hd ψ = χ := by
  constructor
  · intro h
    exact ⟨h.χ₀, (h.eq_changeLevel).symm⟩
  · rintro ⟨ψ, rfl⟩
    exact DirichletCharacter.changeLevel_factorsThrough (χ := ψ) hd

/-- The characters of level `q` that factor through level `d ∣ q`. -/
noncomputable def factorsThroughFinset (d : ℕ) (hd : d ∣ q) :
    Finset (DirichletCharacter ℂ q) :=
  (Finset.univ : Finset (DirichletCharacter ℂ d)).image
    (fun ψ => DirichletCharacter.changeLevel hd ψ)

lemma mem_factorsThroughFinset {d : ℕ} (hd : d ∣ q) (χ : DirichletCharacter ℂ q) :
    χ ∈ factorsThroughFinset (q := q) d hd ↔ χ.FactorsThrough d := by
  classical
  unfold factorsThroughFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨ψ, -, rfl⟩
    exact DirichletCharacter.changeLevel_factorsThrough (χ := ψ) hd
  · intro h
    obtain ⟨ψ, rfl⟩ := (factorsThrough_iff_exists_changeLevel hd χ).mp h
    exact ⟨ψ, Finset.mem_univ _, rfl⟩

/-- Summing over the characters of level `q` factoring through `d` equals summing
over all characters of level `d`, after lifting. -/
lemma sum_factorsThroughFinset {d : ℕ} (hd : d ∣ q) (hd0 : d ≠ 0)
    (g : DirichletCharacter ℂ q → ℂ) :
    ∑ χ ∈ factorsThroughFinset (q := q) d hd, g χ
      = ∑ ψ : DirichletCharacter ℂ d, g (DirichletCharacter.changeLevel hd ψ) := by
  classical
  haveI : NeZero d := ⟨hd0⟩
  unfold factorsThroughFinset
  rw [Finset.sum_image]
  intro x _ y _ hxy
  exact DirichletCharacter.changeLevel_injective hd hxy

/-! ### Antidiagonal bridges -/

/-- An antidiagonal sum can be read on the first coordinate. -/
lemma sum_antidiag_fst (f : ℕ → ℂ) (n : ℕ) :
    (∑ x ∈ n.divisorsAntidiagonal, f x.1) = ∑ i ∈ n.divisors, f i := by
  simpa using Nat.sum_divisorsAntidiagonal (fun a _ => f a) (n := n)

/-- An antidiagonal sum can be read on the second coordinate. -/
lemma sum_antidiag_snd (f : ℕ → ℂ) (n : ℕ) :
    (∑ x ∈ n.divisorsAntidiagonal, f x.2) = ∑ i ∈ n.divisors, f (n / i) := by
  simpa using Nat.sum_divisorsAntidiagonal (fun _ b => f b) (n := n)

/-! ### The Möbius collapse -/

/-- `∑_{m ∣ M} μ(M/m) = [M = 1]`. -/
lemma sum_moebius_div_self (M : ℕ) (hM : M ≠ 0) :
    ∑ m ∈ M.divisors, (ArithmeticFunction.moebius (M / m) : ℂ)
      = if M = 1 then 1 else 0 := by
  have hconv : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) M
        = (1 : ArithmeticFunction ℂ) M := by
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hconv
  have h' : (∑ x ∈ M.divisorsAntidiagonal, (ArithmeticFunction.moebius x.2 : ℂ))
      = if M = 1 then 1 else 0 := by
    rw [← hconv]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hprod, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by
      intro h
      rw [h, Nat.zero_mul] at hprod
      exact hM hprod.symm
    show (ArithmeticFunction.moebius x.2 : ℂ)
      = (ArithmeticFunction.zeta x.1 : ℂ) * (ArithmeticFunction.moebius x.2 : ℂ)
    rw [ArithmeticFunction.zeta_apply, if_neg hx1, Nat.cast_one, one_mul]
  rw [sum_antidiag_snd (fun b => (ArithmeticFunction.moebius b : ℂ)) M] at h'
  exact h'

/-- Möbius collapse over the divisors of `q` lying above a fixed `e ∣ q`. -/
lemma sum_moebius_div {e : ℕ} (he : e ∣ q) (he0 : e ≠ 0) :
    (∑ d ∈ q.divisors.filter (fun d => e ∣ d),
        (ArithmeticFunction.moebius (q / d) : ℂ))
      = if e = q then 1 else 0 := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqe : q = e * (q / e) := (Nat.mul_div_cancel' he).symm
  have hpos : 0 < e := Nat.pos_of_ne_zero he0
  have hset : q.divisors.filter (fun d => e ∣ d)
      = (q / e).divisors.image (fun m => e * m) := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, hqne⟩, hed⟩ := hd
      have hd0 : d ≠ 0 := fun h => hqne (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
      refine Finset.mem_image.mpr ⟨d / e, ?_, Nat.mul_div_cancel' hed⟩
      rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_div hed hdvd, fun h => hq0 (by
        calc q = e * (q / e) := hqe
          _ = e * 0 := by rw [h]
          _ = 0 := Nat.mul_zero e)⟩
    · intro hd
      rw [Finset.mem_image] at hd
      obtain ⟨m, hm, rfl⟩ := hd
      rw [Nat.mem_divisors] at hm
      obtain ⟨hmd, _⟩ := hm
      rw [Finset.mem_filter, Nat.mem_divisors]
      have hdiv : e * m ∣ e * (q / e) := Nat.mul_dvd_mul_left e hmd
      refine ⟨⟨?_, hq0⟩, ⟨m, rfl⟩⟩
      show e * m ∣ q
      rw [hqe]
      exact hdiv
  rw [hset, Finset.sum_image]
  · have hterm : ∀ m ∈ (q / e).divisors,
        (ArithmeticFunction.moebius (q / (e * m)) : ℂ)
          = (ArithmeticFunction.moebius ((q / e) / m) : ℂ) := by
      intro m _
      congr 1
      rw [Nat.div_div_eq_div_mul]
    have hsum : (∑ m ∈ (q / e).divisors,
          (ArithmeticFunction.moebius (q / (e * m)) : ℂ))
        = ∑ m ∈ (q / e).divisors,
          (ArithmeticFunction.moebius ((q / e) / m) : ℂ) :=
      Finset.sum_congr rfl hterm
    rw [hsum, sum_moebius_div_self (q / e) (fun h => hq0 (by
      calc q = e * (q / e) := hqe
        _ = e * 0 := by rw [h]
        _ = 0 := Nat.mul_zero e))]
    have hiff : (q / e = 1) ↔ (e = q) := by
      constructor
      · intro h
        rw [hqe, h, mul_one]
      · intro h
        rw [← h, Nat.div_self hpos]
    by_cases h : q / e = 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]
  · intro x _ y _ hxy
    exact Nat.mul_left_cancel hpos hxy

/-- The indicator of primitivity, written as a Möbius-weighted sum over the
divisors of `q` that are multiples of the conductor. -/
lemma isPrimitive_indicator (χ : DirichletCharacter ℂ q) :
    (if χ.IsPrimitive then (1 : ℂ) else 0)
      = ∑ d ∈ q.divisors.filter (fun d => χ.conductor ∣ d),
          (ArithmeticFunction.moebius (q / d) : ℂ) := by
  have hc : χ.conductor ∣ q := χ.conductor_dvd_level
  have hc0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  rw [sum_moebius_div hc hc0]
  by_cases h : χ.conductor = q <;> simp [h, DirichletCharacter.IsPrimitive]

/-- For `d ∣ q`, a character of level `q` factors through level `d` exactly when
its conductor divides `d`. -/
lemma factorsThrough_iff_conductor_dvd {d : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ q) :
    χ.FactorsThrough d ↔ χ.conductor ∣ d := by
  constructor
  · intro h
    have hcond : χ.conductor = h.χ₀.conductor := by
      calc χ.conductor
          = (DirichletCharacter.changeLevel h.dvd h.χ₀).conductor :=
              congrArg DirichletCharacter.conductor h.eq_changeLevel
        _ = h.χ₀.conductor :=
              DirichletCharacter.conductor_changeLevel (χ := h.χ₀) h.dvd
    rw [hcond]
    exact h.χ₀.conductor_dvd_level
  · intro hcd
    obtain ⟨hcdq, ψ, hψ⟩ := χ.factorsThrough_conductor
    have step : DirichletCharacter.changeLevel hcdq ψ
        = DirichletCharacter.changeLevel hd (DirichletCharacter.changeLevel hcd ψ) := by
      rw [show hcdq = dvd_trans hcd hd from Subsingleton.elim _ _,
        DirichletCharacter.changeLevel_trans]
    exact ⟨hd, DirichletCharacter.changeLevel hcd ψ, hψ.trans step⟩

/-- **Möbius decomposition of the primitive-character sum (filter form).** -/
theorem sum_isPrimitive_eq_sum_moebius (g : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), g χ)
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius (q / d) : ℂ) *
          ∑ χ ∈ Finset.univ.filter
            (fun χ : DirichletCharacter ℂ q => χ.conductor ∣ d), g χ := by
  classical
  rw [Finset.sum_filter]
  have h1 : ∀ χ : DirichletCharacter ℂ q,
      (if χ.IsPrimitive then g χ else 0)
        = ∑ d ∈ q.divisors, if χ.conductor ∣ d then
            (ArithmeticFunction.moebius (q / d) : ℂ) * g χ else 0 := by
    intro χ
    calc (if χ.IsPrimitive then g χ else 0)
        = (if χ.IsPrimitive then (1 : ℂ) else 0) * g χ := by
            by_cases h : χ.IsPrimitive <;> simp [h]
      _ = (∑ d ∈ q.divisors.filter (fun d => χ.conductor ∣ d),
              (ArithmeticFunction.moebius (q / d) : ℂ)) * g χ := by
            rw [isPrimitive_indicator]
      _ = ∑ d ∈ q.divisors, if χ.conductor ∣ d then
              (ArithmeticFunction.moebius (q / d) : ℂ) * g χ else 0 := by
            rw [Finset.sum_mul, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [Finset.mul_sum, Finset.sum_filter]

/-- The condition `conductor χ ∣ d` defines the same finset as "factors through d". -/
lemma filter_conductor_dvd_eq_factorsThroughFinset {d : ℕ} (hd : d ∣ q) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor ∣ d))
      = factorsThroughFinset (q := q) d hd := by
  ext χ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_factorsThroughFinset]
  exact (factorsThrough_iff_conductor_dvd hd χ).symm

/-- Summing `g` over the characters of level `q` whose conductor divides `d` equals
summing `g` over all characters of level `d`, after lifting. -/
lemma sum_filter_conductor_dvd_eq_sum_level {d : ℕ} (hd : d ∣ q) (hd0 : d ≠ 0)
    (g : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor ∣ d), g χ)
      = ∑ ψ : DirichletCharacter ℂ d,
          g (DirichletCharacter.changeLevel hd ψ) := by
  rw [filter_conductor_dvd_eq_factorsThroughFinset hd,
    sum_factorsThroughFinset hd hd0 g]

/-- **Möbius decomposition, packaged over the attached divisors.**
Each divisor carries its own divisibility proof, so downstream proofs can rewrite
the inner sum into a sum over all characters of that level. -/
theorem sum_isPrimitive_eq_sum_level (g : DirichletCharacter ℂ q → ℂ) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive), g χ)
      = ∑ x ∈ q.divisors.attach,
          (ArithmeticFunction.moebius (q / x.1) : ℂ) *
            ∑ ψ : DirichletCharacter ℂ x.1,
              g (DirichletCharacter.changeLevel (Nat.mem_divisors.mp x.2).1 ψ) := by
  classical
  rw [sum_isPrimitive_eq_sum_moebius]
  rw [← Finset.sum_attach (q.divisors)
    (fun d => (ArithmeticFunction.moebius (q / d) : ℂ) *
      ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ.conductor ∣ d), g χ)]
  refine Finset.sum_congr rfl ?_
  intro x _
  obtain ⟨hd, hq0⟩ := Nat.mem_divisors.mp x.2
  have hd0 : x.1 ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  exact congrArg ((ArithmeticFunction.moebius (q / x.1) : ℂ) * ·)
    (sum_filter_conductor_dvd_eq_sum_level hd hd0 g)

end GoldbachToolkit
