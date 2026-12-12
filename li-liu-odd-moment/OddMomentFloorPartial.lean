import Mathlib

/-!
The odd-character projection identity: expanding the squared norms of the twisted sums and
applying orthogonality of Dirichlet characters modulo N leaves the diagonal n = m and the
anti-diagonal n + m = N, because the weight is supported in the middle third.
-/

namespace LiLiuOddProjAux

open Finset

theorem conj_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N} (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have h1 : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    exact χ.unit_norm_eq_one u
  have h2 : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  rw [← Complex.inv_eq_conj h1]
  exact (eq_inv_of_mul_eq_one_right h2).symm

theorem ortho {N : ℕ} [NeZero N] (x m : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
      if IsUnit m ∧ m = x then (N.totient : ℂ) else 0 := by
  by_cases hm : IsUnit m
  · have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm x
    have e : ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
        ∑ χ : DirichletCharacter ℂ N, χ m⁻¹ * χ x :=
      Finset.sum_congr rfl (fun χ _ => by rw [conj_char χ hm, mul_comm])
    rw [e, h]
    by_cases hx : m = x
    · rw [if_pos hx, if_pos ⟨hm, hx⟩]
    · rw [if_neg hx, if_neg (fun h => hx h.2)]
  · have e : ∀ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) = 0 := by
      intro χ
      rw [MulChar.map_nonunit χ hm, map_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun χ _ => e χ), Finset.sum_const_zero, if_neg (fun h => hm h.1)]

theorem sum_single_of {I : Finset ℕ} {f : ℕ → ℂ} {P : ℕ → Prop} [DecidablePred P] {m₀ : ℕ}
    (h0 : m₀ ∈ I) (huniq : ∀ m ∈ I, f m ≠ 0 → P m → m = m₀) :
    ∑ m ∈ I, (if P m then f m else 0) = if P m₀ then f m₀ else 0 := by
  rw [Finset.sum_eq_single m₀]
  · intro m hm hne
    by_cases hP : P m
    · rw [if_pos hP]
      by_contra hf
      exact hne (huniq m hm hf hP)
    · rw [if_neg hP]
  · intro h
    exact absurd h0 h

theorem eq_of_cast_eq {N m n : ℕ} (hN : 0 < N) (hm : 3 * m ≥ N ∧ 3 * m ≤ 2 * N)
    (hn : 3 * n ≥ N ∧ 3 * n ≤ 2 * N) (h : (m : ZMod N) = (n : ZMod N)) : m = n := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  rcases Nat.le_total m n with hle | hle
  · have hd := (Nat.modEq_iff_dvd' hle).mp h
    have hz : n - m = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hz : m - n = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

theorem eq_sub_of_cast_eq_neg {N m n : ℕ} (hN : 0 < N) (hm : 3 * m ≥ N ∧ 3 * m ≤ 2 * N)
    (hn : 3 * n ≥ N ∧ 3 * n ≤ 2 * N) (h : (m : ZMod N) = -(n : ZMod N)) : m = N - n := by
  have h0 : ((m + n : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [h]
    ring
  rw [ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k
      · omega
      · rfl
    · have h3 := Nat.mul_le_mul_left N h2
      omega
  subst hk1
  omega

theorem inner_eq {N : ℕ} [NeZero N] (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, b n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N) {n : ℕ} (hn : n ∈ Icc 1 N) :
    ∑ m ∈ Icc 1 N, (b n : ℂ) * (b m : ℂ) *
        ((if IsUnit (m : ZMod N) ∧ (m : ZMod N) = (n : ZMod N) then (N.totient : ℂ) else 0) -
          (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N) then (N.totient : ℂ) else 0)) =
      (N.totient : ℂ) * (((if Nat.Coprime n N then b n ^ 2 else 0) -
        (if Nat.Coprime (n * (N - n)) N then b n * b (N - n) else 0) : ℝ) : ℂ) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases hbn : b n = 0
  · simp [hbn]
  · have hnr := hb n hbn
    have hmem : N - n ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum1 : ∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = (n : ZMod N)
        then (b m : ℂ) else 0) =
        if IsUnit (n : ZMod N) ∧ (n : ZMod N) = (n : ZMod N) then (b n : ℂ) else 0 := by
      apply sum_single_of hn
      intro m _ hfm hP
      have hbm : b m ≠ 0 := by exact_mod_cast hfm
      exact eq_of_cast_eq hNpos (hb m hbm) hnr hP.2
    have hsum2 : ∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
        then (b m : ℂ) else 0) =
        if IsUnit ((N - n : ℕ) : ZMod N) ∧ ((N - n : ℕ) : ZMod N) = -(n : ZMod N)
          then (b (N - n) : ℂ) else 0 := by
      apply sum_single_of hmem
      intro m _ hfm hP
      have hbm : b m ≠ 0 := by exact_mod_cast hfm
      exact eq_sub_of_cast_eq_neg hNpos (hb m hbm) hnr hP.2
    have hcastsub : ((N - n : ℕ) : ZMod N) = -(n : ZMod N) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hcop : Nat.Coprime (N - n) N ↔ Nat.Coprime n N := Nat.coprime_self_sub_left (by omega)
    have hcop2 : Nat.Coprime (n * (N - n)) N ↔ Nat.Coprime n N := by
      rw [Nat.coprime_mul_iff_left, hcop, and_self]
    have hu1 : IsUnit (n : ZMod N) ↔ Nat.Coprime n N := ZMod.isUnit_iff_coprime n N
    have hu2 : (IsUnit ((N - n : ℕ) : ZMod N) ∧ ((N - n : ℕ) : ZMod N) = -(n : ZMod N)) ↔
        Nat.Coprime n N := by
      rw [ZMod.isUnit_iff_coprime, hcop]
      exact and_iff_left hcastsub
    have hL : ∑ m ∈ Icc 1 N, (b n : ℂ) * (b m : ℂ) *
        ((if IsUnit (m : ZMod N) ∧ (m : ZMod N) = (n : ZMod N) then (N.totient : ℂ) else 0) -
          (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N) then (N.totient : ℂ) else 0)) =
        (b n : ℂ) * (N.totient : ℂ) *
          ((∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = (n : ZMod N)
              then (b m : ℂ) else 0)) -
            ∑ m ∈ Icc 1 N, (if IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)
              then (b m : ℂ) else 0)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ring
    rw [hL, hsum1, hsum2]
    simp only [and_true, hu1, hu2, hcop2]
    split_ifs <;> push_cast <;> ring

theorem total {N : ℕ} [NeZero N] (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N) :
    ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1 : ZMod N)) *
      ((∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ))) =
      (N.totient : ℂ) * ∑ n ∈ Icc 1 N,
        (((if Nat.Coprime n N then (ArithmeticFunction.vonMangoldt n * w n) ^ 2 else 0) -
          (if Nat.Coprime (n * (N - n)) N then
            (ArithmeticFunction.vonMangoldt n * w n) *
              (ArithmeticFunction.vonMangoldt (N - n) * w (N - n)) else 0) : ℝ) : ℂ) := by
  have hb : ∀ n : ℕ, (fun k : ℕ => ArithmeticFunction.vonMangoldt k * w k) n ≠ 0 →
      3 * n ≥ N ∧ 3 * n ≤ 2 * N := by
    intro n hn
    exact hw n (fun h => hn (by simp [h]))
  have hχ : ∀ χ : DirichletCharacter ℂ N, (1 - χ (-1 : ZMod N)) *
      ((∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)) *
        (starRingEnd ℂ) (∑ n ∈ Icc 1 N,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ))) =
      ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) *
          ((ArithmeticFunction.vonMangoldt m * w m : ℝ) : ℂ) *
        (χ (n : ZMod N) * (starRingEnd ℂ) (χ (m : ZMod N)) -
          χ (-(n : ZMod N)) * (starRingEnd ℂ) (χ (m : ZMod N))) := by
    intro χ
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hneg : χ (-(n : ZMod N)) = χ (-1) * χ (n : ZMod N) := by
      rw [← map_mul, neg_one_mul]
    rw [hneg]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun χ _ => hχ χ), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hin := inner_eq (fun k : ℕ => ArithmeticFunction.vonMangoldt k * w k) hb hn
  beta_reduce at hin
  rw [Finset.sum_comm, ← hin]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ortho, ortho]

theorem main (N : ℕ) [NeZero N] (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N) :
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime (n * (N - n)) N then
        (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          w n * w (N - n) else 0) =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) -
      (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N, (if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have key : ∀ χ : DirichletCharacter ℂ N,
      (((if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0 : ℝ)) : ℂ) =
        (1 / (2 * (N : ℂ))) * ((1 - χ (-1 : ZMod N)) *
          ((∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)) *
            (starRingEnd ℂ) (∑ n ∈ Icc 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)))) := by
    intro χ
    have hnorm : ‖(1 / Real.sqrt (N : ℝ) : ℂ)‖ ^ 2 = 1 / (N : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt hNr.le, one_pow]
    rw [Complex.mul_conj']
    rcases χ.even_or_odd with he | ho
    · have he' : χ (-1 : ZMod N) = 1 := he
      rw [he']
      have hne : ¬ ((1 : ℂ) = -1) := by norm_num
      rw [if_neg hne]
      simp
    · have ho' : χ (-1 : ZMod N) = -1 := ho
      rw [ho', if_pos rfl, norm_mul, mul_pow, hnorm]
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      push_cast
      field_simp
      ring
  have hsumC : ((∑ χ : DirichletCharacter ℂ N, (if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0) : ℝ) : ℂ) =
      (((1 / (2 * (N : ℝ))) * ((N.totient : ℝ) * ∑ n ∈ Icc 1 N,
        ((if Nat.Coprime n N then (ArithmeticFunction.vonMangoldt n * w n) ^ 2 else 0) -
          (if Nat.Coprime (n * (N - n)) N then
            (ArithmeticFunction.vonMangoldt n * w n) *
              (ArithmeticFunction.vonMangoldt (N - n) * w (N - n)) else 0))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun χ _ => key χ), ← Finset.mul_sum, total w hw]
    push_cast
    ring
  have hsumR := Complex.ofReal_injective hsumC
  rw [hsumR, Finset.sum_sub_distrib]
  have e1 : ∀ n ∈ Icc 1 N, (if Nat.Coprime n N then
      (ArithmeticFunction.vonMangoldt n * w n) ^ 2 else 0) =
      (if Nat.Coprime n N then
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) := by
    intro n _
    split_ifs
    · ring
    · rfl
  have e2 : ∀ n ∈ Icc 1 N, (if Nat.Coprime (n * (N - n)) N then
      (ArithmeticFunction.vonMangoldt n * w n) *
        (ArithmeticFunction.vonMangoldt (N - n) * w (N - n)) else 0) =
      (if Nat.Coprime (n * (N - n)) N then
        (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          w n * w (N - n) else 0) := by
    intro n _
    split_ifs
    · ring
    · rfl
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  field_simp
  ring

end LiLiuOddProjAux

theorem Conjectures.Goldbach.LiLiuOddCharacterProjection : (by
  classical
  exact ∀ (N : ℕ) [NeZero N] (w : ℕ → ℝ), Even N → 4 ≤ N →
    (∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N) →
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime (n * (N - n)) N then
        (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          w n * w (N - n) else 0) =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) -
      (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N, (if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0)) := by
  intro N _ w _ _ hw
  exact LiLiuOddProjAux.main N w hw


open Finset

theorem odd_moment_le_diagonal (N : ℕ) [NeZero N]
    (w : ℕ → ℝ) (hEven : Even N) (h4 : 4 ≤ N)
    (hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N)
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w n) :
    (2 / (N.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖(1 / Real.sqrt (N : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N,
                  (ArithmeticFunction.vonMangoldt n : ℂ) *
                    χ (n : ZMod N) * (w n : ℂ)‖ ^ 2
          else 0) ≤
      (1 / (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N,
          if n.Coprime N then
            (ArithmeticFunction.vonMangoldt n) ^ 2 * (w n) ^ 2
          else 0 := by
  let P := (2 / (N.totient : ℝ)) *
        (∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖(1 / Real.sqrt (N : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N,
                  (ArithmeticFunction.vonMangoldt n : ℂ) *
                    χ (n : ZMod N) * (w n : ℂ)‖ ^ 2
          else 0)
  let D := (1 / (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N,
          if n.Coprime N then
            (ArithmeticFunction.vonMangoldt n) ^ 2 * (w n) ^ 2
          else 0
  let A := (1 / (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime (n * (N - n)) N then
            (ArithmeticFunction.vonMangoldt n : ℝ) *
              (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
              w n * w (N - n)
          else 0
  have hproj := Conjectures.Goldbach.LiLiuOddCharacterProjection N w hEven h4 hw
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro n hn
      split_ifs with hcop
      · have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have h2 : 0 ≤ ArithmeticFunction.vonMangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
        have h3 : 0 ≤ w n := hw_nonneg n
        have h4 : 0 ≤ w (N - n) := hw_nonneg (N - n)
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
      · exact le_rfl
  have hAD : A = D - P := by
    dsimp [A, D, P]
    exact hproj
  rw [hAD] at hA_nonneg
  linarith
