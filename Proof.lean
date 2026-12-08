import Mathlib

/-! OEIS A227017 (Clark Kimberling): the index-shifted closed form. This is the Claude
formalization, chosen as the primary file; a second formalization by Codex is in
`alternatives/codex/`. The definitions `g`, `a`, `f` in the `OEIS227017` namespace are verbatim
from `Statement.lean`, and `full_result` is the theorem `main` of `Statement.lean`.

The entry's closed form `f(n) = (1 - (-1)^n + 4n + 6n^2)/4` is, with the entry's offset 1, the
value one index later: `a(n) = f(n-1)` for `n ≥ 2`, `a(1) = 1`, and `a(n) ≠ f(n)` for all `n ≥ 1`.
This is an easy estimate, not a research result. -/
open BigOperators
namespace OEIS227017

/-- Pentagonal number g(n) = n(3n-1)/2 (A000326). -/
def g (n : ℕ) : ℕ := n * (3 * n - 1) / 2

/-- A227017(n), offset 1: floor of the harmonic mean of the integers g(n-1)+1, …, g(n),
i.e. floor( (number of terms) / (sum of their reciprocals) ). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊((Finset.Ioc (g (n - 1)) (g n)).card : ℚ) /
      ∑ k ∈ Finset.Ioc (g (n - 1)) (g n), (1 / (k : ℚ))⌋

/-- The closed form listed in the entry: (1 - (-1)^n + 4n + 6n^2)/4. -/
def f (n : ℕ) : ℚ := (1 - (-1 : ℚ) ^ n + 4 * n + 6 * (n : ℚ) ^ 2) / 4

/-! ### Sums -/

theorem sum_Ioc_eq_range (F : ℕ → ℚ) (L m : ℕ) :
    ∑ k ∈ Finset.Ioc L (L + m), F k = ∑ i ∈ Finset.range m, F (L + 1 + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (Nat.le_add_right L m), ih,
      Finset.sum_range_succ]
    congr 2
    omega

theorem sum_sq_gen (s : ℚ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * (i : ℚ) - s) ^ 2 =
      2 * m * ((m : ℚ) - 1) * (2 * m - 1) / 3 - 2 * s * m * ((m : ℚ) - 1) + m * s ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_sq_centered (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 = m * ((m : ℚ) ^ 2 - 1) / 3 := by
  rw [sum_sq_gen]
  ring

theorem two_mul_sum_pair (L m : ℕ) :
    2 * ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) =
      ∑ i ∈ Finset.range m, (1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i)) := by
  have h1 : ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) =
      ∑ i ∈ Finset.range m, 1 / ((L + 1 + i : ℕ) : ℚ) :=
    sum_Ioc_eq_range (fun k => 1 / (k : ℚ)) L m
  have h2 : ∑ i ∈ Finset.range m, 1 / ((L + 1 + (m - 1 - i) : ℕ) : ℚ) =
      ∑ i ∈ Finset.range m, 1 / ((L + 1 + i : ℕ) : ℚ) :=
    Finset.sum_range_reflect (fun i => 1 / ((L + 1 + i : ℕ) : ℚ)) m
  rw [two_mul, Finset.sum_add_distrib, h1]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · rw [← h2]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e : L + 1 + (m - 1 - i) = L + m - i := by omega
    rw [e, Nat.cast_sub (by omega)]
    push_cast
    ring

theorem aux_lower (x y : ℚ) (hx : 0 < x) (hy : 0 < y) : 4 / (x + y) ≤ 1 / x + 1 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by linarith) (mul_pos hx hy)]
  nlinarith [sq_nonneg (x - y)]

theorem aux_lower_strict (x y : ℚ) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    4 / (x + y) < 1 / x + 1 / y := by
  rw [div_add_div _ _ hx.ne' hy.ne', div_lt_div_iff₀ (by linarith) (mul_pos hx hy)]
  have : 0 < (x - y) ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hne
    positivity
  nlinarith

theorem aux_upper (x y c : ℚ) (hx : 0 < x) (hy : 0 < y) (hc : (x - y) ^ 2 ≤ c)
    (hQ : 0 < (x + y) ^ 2 - c) :
    1 / x + 1 / y ≤ 4 / (x + y) + 4 * (x - y) ^ 2 / ((x + y) * ((x + y) ^ 2 - c)) := by
  have hxy : 0 < x + y := by linarith
  have key : 1 / x + 1 / y = 4 / (x + y) + 4 * (x - y) ^ 2 / ((x + y) * (4 * x * y)) := by
    field_simp
    ring
  rw [key]
  have hle : (x + y) * ((x + y) ^ 2 - c) ≤ (x + y) * (4 * x * y) := by
    apply mul_le_mul_of_nonneg_left _ hxy.le
    nlinarith
  have hpos : 0 < (x + y) * ((x + y) ^ 2 - c) := mul_pos hxy hQ
  have : 4 * (x - y) ^ 2 / ((x + y) * (4 * x * y)) ≤
      4 * (x - y) ^ 2 / ((x + y) * ((x + y) ^ 2 - c)) :=
    div_le_div_of_nonneg_left (by positivity) hpos hle
  linarith

theorem pair_pos (L m i : ℕ) (hi : i < m) :
    (0 : ℚ) < (L : ℚ) + 1 + i ∧ (0 : ℚ) < (L : ℚ) + m - i := by
  have hi' : (i : ℚ) + 1 ≤ m := by exact_mod_cast hi
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  constructor <;> linarith

theorem pair_lower (L m i : ℕ) (hi : i < m) :
    4 / (2 * (L : ℚ) + m + 1) ≤ 1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i) := by
  obtain ⟨hx, hy⟩ := pair_pos L m i hi
  have h := aux_lower _ _ hx hy
  have e1 : (L : ℚ) + 1 + i + (L + m - i) = 2 * L + m + 1 := by ring
  rw [e1] at h
  exact h

theorem pair_lower_strict (L m i : ℕ) (hi : i < m) (hne : (L : ℚ) + 1 + i ≠ (L : ℚ) + m - i) :
    4 / (2 * (L : ℚ) + m + 1) < 1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i) := by
  obtain ⟨hx, hy⟩ := pair_pos L m i hi
  have h := aux_lower_strict _ _ hx hy hne
  have e1 : (L : ℚ) + 1 + i + (L + m - i) = 2 * L + m + 1 := by ring
  rw [e1] at h
  exact h

theorem pair_upper (L m i : ℕ) (hi : i < m) :
    1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i) ≤
      4 / (2 * (L : ℚ) + m + 1) + 4 * (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 /
        ((2 * (L : ℚ) + m + 1) * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2)) := by
  obtain ⟨hx, hy⟩ := pair_pos L m i hi
  have hi' : (i : ℚ) + 1 ≤ m := by exact_mod_cast hi
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hi0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  have e1 : (L : ℚ) + 1 + i + (L + m - i) = 2 * L + m + 1 := by ring
  have e2 : (L : ℚ) + 1 + i - (L + m - i) = 2 * i - (m - 1) := by ring
  have hc : ((L : ℚ) + 1 + i - (L + m - i)) ^ 2 ≤ ((m : ℚ) - 1) ^ 2 := by
    rw [e2]
    nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hi')]
  have hQ : 0 < ((L : ℚ) + 1 + i + (L + m - i)) ^ 2 - ((m : ℚ) - 1) ^ 2 := by
    rw [e1]
    have : (2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2 = (2 * L + 2) * (2 * L + 2 * m) := by
      ring
    rw [this]
    apply mul_pos <;> linarith
  have h := aux_upper _ _ _ hx hy hc hQ
  rw [e1, e2] at h
  exact h

theorem sum_lower (L m : ℕ) (hm : 2 ≤ m) :
    2 * (m : ℚ) / (2 * L + m + 1) < ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have h2 : ∑ _i ∈ Finset.range m, (4 / (2 * (L : ℚ) + m + 1)) <
      ∑ i ∈ Finset.range m, (1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i)) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact pair_lower L m i (Finset.mem_range.mp hi)
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      apply pair_lower_strict L m 0 (by omega)
      push_cast
      intro h
      linarith
  rw [← two_mul_sum_pair, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have e : 2 * (m : ℚ) / (2 * L + m + 1) = (m * (4 / (2 * (L : ℚ) + m + 1))) / 2 := by ring
  rw [e]
  linarith

theorem final_ineq (m T1 T Q : ℚ) (hm : 0 ≤ m) (hT1 : 0 < T1) (hT : 0 < T) (hQ : 0 < Q)
    (hTT : T = T1 + 1) (h : (m ^ 2 - 1) * T1 ≤ 3 * Q) :
    m * (4 / T) + 4 * (m * (m ^ 2 - 1) / 3) / (T * Q) ≤ 4 * m / T1 := by
  rw [← sub_nonneg]
  have e : 4 * m / T1 - (m * (4 / T) + 4 * (m * (m ^ 2 - 1) / 3) / (T * Q)) =
      4 * m * (3 * Q - (m ^ 2 - 1) * T1) / (3 * T * Q * T1) := by
    subst hTT
    field_simp
    ring
  rw [e]
  apply div_nonneg
  · apply mul_nonneg (by positivity)
    linarith
  · positivity

theorem sum_upper (L m : ℕ) (hm : 1 ≤ m)
    (h : ((m : ℚ) ^ 2 - 1) * (2 * L + m) ≤ 3 * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2)) :
    ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) ≤ 2 * (m : ℚ) / (2 * L + m) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hT : (0 : ℚ) < 2 * L + m + 1 := by linarith
  have hT1 : (0 : ℚ) < 2 * L + m := by linarith
  have hQ : (0 : ℚ) < (2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2 := by
    have : (2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2 = (2 * L + 2) * (2 * L + 2 * m) := by
      ring
    rw [this]
    apply mul_pos <;> linarith
  have h2 : ∑ i ∈ Finset.range m, (1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i)) ≤
      ∑ i ∈ Finset.range m, (4 / (2 * (L : ℚ) + m + 1) +
        4 * (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 /
        ((2 * (L : ℚ) + m + 1) * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2))) :=
    Finset.sum_le_sum (fun i hi => pair_upper L m i (Finset.mem_range.mp hi))
  have h3 : ∑ i ∈ Finset.range m, (4 / (2 * (L : ℚ) + m + 1) +
        4 * (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 /
        ((2 * (L : ℚ) + m + 1) * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2))) =
      m * (4 / (2 * (L : ℚ) + m + 1)) + 4 * (m * ((m : ℚ) ^ 2 - 1) / 3) /
        ((2 * (L : ℚ) + m + 1) * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum, sum_sq_centered]
  rw [← two_mul_sum_pair, h3] at h2
  have h4 := final_ineq (m : ℚ) (2 * L + m) (2 * L + m + 1)
    ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2) (by linarith) hT1 hT hQ rfl h
  have e : 2 * (m : ℚ) / (2 * L + m) = (4 * m / (2 * (L : ℚ) + m)) / 2 := by ring
  rw [e]
  linarith

/-! ### Closed form of the block -/

theorem two_mul_g_succ (j : ℕ) : 2 * g (j + 1) = (j + 1) * (3 * j + 2) := by
  have h : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
  unfold g
  rw [h]
  have hd : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · exact Dvd.dvd.mul_left ⟨3 * t + 1, by ring⟩ _
    · exact Dvd.dvd.mul_right ⟨t + 1, by ring⟩ _
  exact Nat.mul_div_cancel' hd

theorem g_step (j : ℕ) : g (j + 2) = g (j + 1) + (3 * j + 4) := by
  have h1 := two_mul_g_succ j
  have h2 : 2 * g (j + 2) = (j + 2) * (3 * (j + 1) + 2) := two_mul_g_succ (j + 1)
  nlinarith

theorem a_one : a 1 = 1 := by
  have h0 : g 0 = 0 := by norm_num [g]
  have h1 : g 1 = 1 := by norm_num [g]
  unfold a
  simp [h0, h1]

theorem a_succ_succ (j : ℕ) : a (j + 2) = (((3 * j ^ 2 + 8 * j + 6) / 2 : ℕ) : ℤ) := by
  unfold a
  simp only [show j + 2 - 1 = j + 1 by omega]
  rw [g_step, Nat.card_Ioc, show g (j + 1) + (3 * j + 4) - g (j + 1) = 3 * j + 4 by omega]
  have hg := two_mul_g_succ j
  generalize g (j + 1) = L at hg ⊢
  have hL : (L : ℚ) = ((j : ℚ) + 1) * (3 * j + 2) / 2 := by
    have : (2 : ℚ) * (L : ℚ) = ((j : ℚ) + 1) * (3 * j + 2) := by exact_mod_cast hg
    linarith
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hlo := sum_lower L (3 * j + 4) (by omega)
  have hup := sum_upper L (3 * j + 4) (by omega) (by
    push_cast
    rw [hL]
    nlinarith)
  generalize (∑ k ∈ Finset.Ioc L (L + (3 * j + 4)), (1 / (k : ℚ))) = S at hlo hup ⊢
  push_cast at hlo hup
  have hD : 2 * (L : ℚ) + (3 * j + 4) = 3 * (j : ℚ) ^ 2 + 8 * j + 6 := by
    rw [hL]; ring
  rw [hD] at hlo hup
  have hDpos : (0 : ℚ) < 3 * (j : ℚ) ^ 2 + 8 * j + 6 := by positivity
  have hSpos : 0 < S := lt_of_le_of_lt (by positivity) hlo
  obtain ⟨z, hz⟩ : ∃ z, (3 * j ^ 2 + 8 * j + 6) / 2 = z := ⟨_, rfl⟩
  have hz1 : 2 * z ≤ 3 * j ^ 2 + 8 * j + 6 := by omega
  have hz2 : 3 * j ^ 2 + 8 * j + 6 + 1 ≤ 2 * z + 2 := by omega
  have hz1' : (2 : ℚ) * z ≤ 3 * (j : ℚ) ^ 2 + 8 * j + 6 := by exact_mod_cast hz1
  have hz2' : 3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1 ≤ 2 * (z : ℚ) + 2 := by exact_mod_cast hz2
  have hz0 : (0 : ℚ) ≤ z := Nat.cast_nonneg z
  rw [hz, Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ hSpos]
    have h1 : (z : ℚ) * S ≤ z * (2 * (3 * (j : ℚ) + 4) / (3 * (j : ℚ) ^ 2 + 8 * j + 6)) :=
      mul_le_mul_of_nonneg_left hup hz0
    have h2 : (z : ℚ) * (2 * (3 * (j : ℚ) + 4) / (3 * (j : ℚ) ^ 2 + 8 * j + 6)) =
        (3 * (j : ℚ) + 4) * (2 * z / (3 * (j : ℚ) ^ 2 + 8 * j + 6)) := by ring
    have h3 : 2 * (z : ℚ) / (3 * (j : ℚ) ^ 2 + 8 * j + 6) ≤ 1 := (div_le_one hDpos).mpr hz1'
    have h4 : (3 * (j : ℚ) + 4) * (2 * z / (3 * (j : ℚ) ^ 2 + 8 * j + 6)) ≤
        (3 * (j : ℚ) + 4) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · rw [div_lt_iff₀ hSpos]
    have h1 : ((z : ℚ) + 1) * (2 * (3 * (j : ℚ) + 4) / (3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1)) <
        ((z : ℚ) + 1) * S := mul_lt_mul_of_pos_left hlo (by positivity)
    have h2 : ((z : ℚ) + 1) * (2 * (3 * (j : ℚ) + 4) / (3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1)) =
        (3 * (j : ℚ) + 4) * ((2 * z + 2) / (3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1)) := by ring
    have h3 : 1 ≤ (2 * (z : ℚ) + 2) / (3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1) :=
      (one_le_div (by positivity)).mpr hz2'
    have h4 : (3 * (j : ℚ) + 4) * 1 ≤
        (3 * (j : ℚ) + 4) * ((2 * z + 2) / (3 * (j : ℚ) ^ 2 + 8 * j + 6 + 1)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

/-! ### The closed form f -/

theorem f_succ (j : ℕ) : f (j + 1) = (((3 * j ^ 2 + 8 * j + 6) / 2 : ℕ) : ℚ) := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have h : (3 * (2 * t) ^ 2 + 8 * (2 * t) + 6) / 2 = 6 * t ^ 2 + 8 * t + 3 := by
      have : 3 * (2 * t) ^ 2 + 8 * (2 * t) + 6 = 2 * (6 * t ^ 2 + 8 * t + 3) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    have hp : (-1 : ℚ) ^ (2 * t + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [h]
    unfold f
    rw [hp]
    push_cast
    ring
  · have h : (3 * (2 * t + 1) ^ 2 + 8 * (2 * t + 1) + 6) / 2 = 6 * t ^ 2 + 14 * t + 8 := by
      have : 3 * (2 * t + 1) ^ 2 + 8 * (2 * t + 1) + 6 = 2 * (6 * t ^ 2 + 14 * t + 8) + 1 := by
        ring
      rw [this]
      omega
    have hp : (-1 : ℚ) ^ (2 * t + 1 + 1) = 1 := by
      rw [pow_succ, pow_succ, pow_mul]; norm_num
    rw [h]
    unfold f
    rw [hp]
    push_cast
    ring

theorem f_lt (j : ℕ) : f (j + 1) < f (j + 2) := by
  have h1 : (-1 : ℚ) ^ (j + 1) = -(-1) ^ j := by rw [pow_succ]; ring
  have h2 : (-1 : ℚ) ^ (j + 2) = (-1) ^ j := by rw [pow_add]; norm_num
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  unfold f
  rw [h1, h2]
  rcases neg_one_pow_eq_or ℚ j with h | h <;> rw [h] <;> push_cast <;> nlinarith

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := by
  refine ⟨?_, a_one, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    rw [a_succ_succ, Int.cast_natCast, show j + 2 - 1 = j + 1 by omega, f_succ]
  · intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      rw [a_one]
      norm_num [f]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      rw [a_succ_succ, Int.cast_natCast, ← f_succ]
      exact ne_of_lt (f_lt j)

theorem full_result :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := main

end OEIS227017

#print axioms OEIS227017.full_result
