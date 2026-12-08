import Mathlib
open BigOperators
namespace OEIS227017

def g (n : ℕ) : ℕ := n * (3 * n - 1) / 2
noncomputable def a (n : ℕ) : ℤ :=
  ⌊((Finset.Ioc (g (n - 1)) (g n)).card : ℚ) /
      ∑ k ∈ Finset.Ioc (g (n - 1)) (g n), (1 / (k : ℚ))⌋
def f (n : ℕ) : ℚ := (1 - (-1 : ℚ) ^ n + 4 * n + 6 * (n : ℚ) ^ 2) / 4

theorem two_mul_g_succ (j : ℕ) : 2 * g (j + 1) = (j + 1) * (3 * j + 2) := by
  unfold g
  rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
  have h : 2 ∣ (j + 1) * (3 * j + 2) := by
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · exact ⟨(2*t+1)*(3*t+1), by ring⟩
    · exact ⟨(t+1)*(3*(2*t+1)+2), by ring⟩
  omega

theorem g_step (j : ℕ) : g (j + 2) = g (j + 1) + (3 * j + 4) := by
  have h := two_mul_g_succ j
  have h' := two_mul_g_succ (j+1)
  have he : j+1+1 = j+2 := by omega
  rw [he] at h'
  nlinarith

theorem a_one : a 1 = 1 := by norm_num [a, g, Finset.sum_Ioc_succ_top]

theorem f_succ (j : ℕ) : f (j + 1) = (((3 * j ^ 2 + 8 * j + 6) / 2 : ℕ) : ℚ) := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have hd : (3 * (2*t)^2 + 8*(2*t)+6)/2 = 6*t^2+8*t+3 := by
      ring_nf
      omega
    rw [hd]
    simp [f, pow_add, pow_mul]
    ring
  · have hd : (3 * (2*t+1)^2 + 8*(2*t+1)+6)/2 = 6*t^2+14*t+8 := by
      ring_nf
      omega
    rw [hd]
    simp [f, pow_add, pow_mul]
    ring

theorem f_lt (j : ℕ) : f (j + 1) < f (j + 2) := by
  unfold f
  simp only [pow_add, pow_one, neg_one_sq, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rcases neg_one_pow_eq_or (R := ℚ) j with h | h <;> rw [h] <;> nlinarith [Nat.cast_nonneg (α := ℚ) j]


theorem sum_Ioc_eq_range (F : ℕ → ℚ) (L m : ℕ) :
    ∑ k ∈ Finset.Ioc L (L + m), F k = ∑ i ∈ Finset.range m, F (L + 1 + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega), Finset.sum_range_succ, ih]
    congr 2
    omega

theorem sum_sq_centered (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 = m * ((m : ℚ) ^ 2 - 1) / 3 := by
  have hh (m : ℕ) (s : ℚ) :
      ∑ i ∈ Finset.range m, (2*(i:ℚ)-s)^2 =
        2*m*(m-1)*(2*m-1)/3 - 2*s*m*(m-1) + m*s^2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hh]
  ring

theorem two_mul_sum_pair (L m : ℕ) :
    2 * ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) =
      ∑ i ∈ Finset.range m, (1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i)) := by
  rw [two_mul, sum_Ioc_eq_range]
  conv_lhs => rhs; rw [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m-1 := by have := Finset.mem_range.mp hi; omega
  have hm : 1 ≤ m := by have := Finset.mem_range.mp hi; omega
  push_cast [Nat.cast_sub hi', Nat.cast_sub hm]
  congr 2
  ring

theorem pair_lower (L m i : ℕ) (hi : i < m) :
    4 / (2 * (L : ℚ) + m + 1) ≤ 1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i) := by
  have hiq : (i:ℚ)+1 ≤ m := by exact_mod_cast hi
  have hx : 0 < (L:ℚ)+1+i := by positivity
  have hy : 0 < (L:ℚ)+m-i := by linarith [Nat.cast_nonneg (α := ℚ) L]
  have ht : 0 < 2*(L:ℚ)+m+1 := by positivity
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ ht (mul_pos hx hy)]
  nlinarith [sq_nonneg ((L:ℚ)+1+i-((L:ℚ)+m-i))]

theorem pair_upper (L m i : ℕ) (hi : i < m) :
    1 / ((L : ℚ) + 1 + i) + 1 / ((L : ℚ) + m - i) ≤
      4 / (2 * (L : ℚ) + m + 1) + 4 * (2 * (i : ℚ) - ((m : ℚ) - 1)) ^ 2 /
        ((2 * (L : ℚ) + m + 1) * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2)) := by
  have hiq : (i:ℚ)+1 ≤ m := by exact_mod_cast hi
  have hL : (0:ℚ) ≤ L := Nat.cast_nonneg L
  have hi0 : (0:ℚ) ≤ i := Nat.cast_nonneg i
  set x : ℚ := L+1+i
  set y : ℚ := L+m-i
  set T : ℚ := 2*L+m+1
  set e : ℚ := 2*i-((m:ℚ)-1)
  set Q : ℚ := T^2-((m:ℚ)-1)^2
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; linarith
  have ht : 0 < T := by dsimp [T]; positivity
  have hq : 0 < Q := by dsimp [Q, T]; nlinarith
  have he : e^2 ≤ ((m:ℚ)-1)^2 := by
    have hp := mul_nonneg hi0 (show 0 ≤ (m:ℚ)-1-i by linarith)
    dsimp [e]; nlinarith
  have hid : 4*x*y = T^2-e^2 := by dsimp [x,y,T,e]; ring
  have hle : Q ≤ 4*x*y := by dsimp [Q]; linarith
  have hdiv : 4*e^2/(T*(4*x*y)) ≤ 4*e^2/(T*Q) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos ht hq) (mul_le_mul_of_nonneg_left hle ht.le)
  have heq : 1/x+1/y = 4/T + 4*e^2/(T*(4*x*y)) := by
    field_simp
    dsimp [x,y,T,e]
    ring
  change 1/x+1/y ≤ 4/T+4*e^2/(T*Q)
  rw [heq]
  linarith

theorem pair_lower_strict (L m : ℕ) (hm : 2 ≤ m) :
    4 / (2 * (L : ℚ) + m + 1) < 1 / ((L : ℚ) + 1) + 1 / ((L : ℚ) + m) := by
  have hmq : (2:ℚ) ≤ m := by exact_mod_cast hm
  have hx : 0 < (L:ℚ)+1 := by positivity
  have hy : 0 < (L:ℚ)+m := by linarith [Nat.cast_nonneg (α := ℚ) L]
  have ht : 0 < 2*(L:ℚ)+m+1 := by positivity
  rw [div_add_div _ _ hx.ne' hy.ne', div_lt_div_iff₀ ht (mul_pos hx hy)]
  nlinarith

theorem sum_lower (L m : ℕ) (hm : 2 ≤ m) :
    2 * (m : ℚ) / (2 * L + m + 1) < ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) := by
  have hh := Finset.sum_lt_sum
    (fun i (hi : i ∈ Finset.range m) => pair_lower L m i (Finset.mem_range.mp hi))
    (show ∃ i ∈ Finset.range m, 4/(2*(L:ℚ)+m+1) <
        1/((L:ℚ)+1+i)+1/((L:ℚ)+m-i) from
      ⟨0, Finset.mem_range.mpr (by omega), by simpa using pair_lower_strict L m hm⟩)
  rw [← two_mul_sum_pair] at hh
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  have he : (m:ℚ)*(4/(2*L+m+1)) = 2*(2*m/(2*L+m+1)) := by ring
  rw [he] at hh
  linarith

theorem sum_upper (L m : ℕ) (hm : 1 ≤ m)
    (h : ((m : ℚ) ^ 2 - 1) * (2 * L + m) ≤ 3 * ((2 * (L : ℚ) + m + 1) ^ 2 - ((m : ℚ) - 1) ^ 2)) :
    ∑ k ∈ Finset.Ioc L (L + m), (1 / (k : ℚ)) ≤ 2 * (m : ℚ) / (2 * L + m) := by
  set T : ℚ := 2*L+m+1
  set Q : ℚ := T^2-((m:ℚ)-1)^2
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hL : (0:ℚ) ≤ L := Nat.cast_nonneg L
  have ht : 0 < T := by dsimp [T]; positivity
  have ht' : 0 < T-1 := by dsimp [T]; linarith
  have hq : 0 < Q := by dsimp [Q,T]; nlinarith
  have hh := Finset.sum_le_sum
    (fun i (hi : i ∈ Finset.range m) => pair_upper L m i (Finset.mem_range.mp hi))
  rw [← two_mul_sum_pair] at hh
  change 2 * ∑ k ∈ Finset.Ioc L (L+m), 1/(k:ℚ) ≤
    ∑ i ∈ Finset.range m, (4/T + 4*(2*(i:ℚ)-((m:ℚ)-1))^2/(T*Q)) at hh
  rw [Finset.sum_add_distrib] at hh
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_sq_centered] at hh
  have he : (m:ℚ)*(4/T)+4*(m*((m:ℚ)^2-1)/3)/(T*Q) =
      (4*m/T)*(1+((m:ℚ)^2-1)/(3*Q)) := by ring
  rw [he] at hh
  have hratio : ((m:ℚ)^2-1)/(3*Q) ≤ 1/(T-1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 3*Q) ht').mpr
    simpa [Q,T] using h
  have hbound : (4*(m:ℚ)/T)*(1+((m:ℚ)^2-1)/(3*Q)) ≤
      (4*m/T)*(1+1/(T-1)) :=
    mul_le_mul_of_nonneg_left (by linarith : 1+((m:ℚ)^2-1)/(3*Q) ≤ 1+1/(T-1)) (by positivity)
  have he' : (4*(m:ℚ)/T)*(1+1/(T-1)) = 2*(2*m/(T-1)) := by
    field_simp
    ring
  rw [he'] at hbound
  have hlast : ∑ k ∈ Finset.Ioc L (L+m), 1/(k:ℚ) ≤ 2*m/(T-1) := by linarith
  simpa [T] using hlast


theorem a_succ_succ (j : ℕ) : a (j + 2) = (((3 * j ^ 2 + 8 * j + 6) / 2 : ℕ) : ℤ) := by
  set L := g (j+1)
  set m := 3*j+4
  set T : ℚ := 2*L+m+1
  set S : ℚ := ∑ k ∈ Finset.Ioc L (L+m), 1/(k:ℚ)
  set N := 3*j^2+8*j+6
  set z := N/2
  have hL : 2*(L:ℚ) = ((j:ℚ)+1)*(3*j+2) := by
    exact_mod_cast two_mul_g_succ j
  have hLeq : (L:ℚ) = ((j:ℚ)+1)*(3*j+2)/2 := by linarith
  have hT : T = (N:ℚ)+1 := by dsimp [T,N,m]; push_cast; nlinarith [hL]
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm0 : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht : 0 < T := by dsimp [T]; positivity
  have ht' : 0 < T-1 := by rw [hT]; simp only [add_sub_cancel_right]; dsimp [N]; positivity
  have hcondition : ((m:ℚ)^2-1)*(2*L+m) ≤ 3*((2*(L:ℚ)+m+1)^2-((m:ℚ)-1)^2) := by
    rw [hLeq]
    dsimp [m]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) j]
  have hlo : 2*(m:ℚ)/T < S := sum_lower L m hm
  have hup : S ≤ 2*(m:ℚ)/(T-1) := by
    simpa [T,S] using sum_upper L m (by omega) hcondition
  have hs : 0 < S := lt_trans (div_pos (by positivity) ht) hlo
  have hHlo : (T-1)/2 ≤ (m:ℚ)/S := by
    apply (le_div_iff₀ hs).mpr
    have hh := (le_div_iff₀ ht').mp hup
    nlinarith
  have hHhi : (m:ℚ)/S < T/2 := by
    apply (div_lt_iff₀ hs).mpr
    have hh := (div_lt_iff₀ ht).mp hlo
    nlinarith
  have hzlo : 2*z ≤ N := by dsimp [z]; omega
  have hzhi : N < 2*z+2 := by dsimp [z]; omega
  have hzloq : 2*(z:ℚ) ≤ N := by exact_mod_cast hzlo
  have hzhiq : (N:ℚ) < 2*(z:ℚ)+2 := by exact_mod_cast hzhi
  have hzi : N+1 ≤ 2*z+2 := by omega
  have hziq : (N:ℚ)+1 ≤ 2*(z:ℚ)+2 := by exact_mod_cast hzi
  have hfloor : ⌊(m:ℚ)/S⌋ = (z:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · rw [hT] at hHlo
      linarith
    · rw [hT] at hHhi
      linarith
  unfold a
  rw [show j+2-1 = j+1 by omega, g_step]
  change ⌊((Finset.Ioc L (L+m)).card:ℚ)/S⌋ = (z:ℤ)
  simpa using hfloor

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := by
  have hclosed (j : ℕ) : (a (j+2):ℚ) = f (j+1) := by
    rw [a_succ_succ, f_succ]
    norm_cast
  refine ⟨?_, a_one, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
    simpa using hclosed j
  · intro n hn
    by_cases h : n = 1
    · subst n
      norm_num [a_one, f]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
      rw [hclosed]
      exact ne_of_lt (f_lt j)

theorem full_result :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := main

end OEIS227017
