import Mathlib

/-!
# OEIS A227017: the closed form, read with the entry's offset

Source: https://oeis.org/A227017

This is a proposed replacement for the official Left to Solve statement.
The current official `main` states the closed form `(1 - (-1)^n + 4n + 6n^2)/4`
at the printed index, which is false for every `n ≥ 1` (disproved; the entry
has offset 1 and the printed expression is the value of `a(n+1)`). The
printed recurrence also fails at `n = 5` (it reaches back to `a(1)`).

The replacement states the index-shifted closed form: for `n ≥ 2`,
`a(n) = (1 - (-1)^(n-1) + 4(n-1) + 6(n-1)^2)/4`, together with `a(1) = 1`,
and records that the printed reading fails for every `n ≥ 1`. The definition
of `a` here is the exact-rational harmonic mean over the integer interval
`(g(n-1), g(n)]`, floored; it is the definition used by the standalone
project, not the list-based `a` of the official file.

Do not prove it here: the theorem body stays `sorry`.
-/
open BigOperators
namespace OMA.S_oeis_a227017

/-- Pentagonal number g(n) = n(3n-1)/2 (A000326). -/
def g (n : ℕ) : ℕ := n * (3 * n - 1) / 2

/-- A227017(n), offset 1: floor of the harmonic mean of the integers g(n-1)+1, ..., g(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊((Finset.Ioc (g (n - 1)) (g n)).card : ℚ) /
      ∑ k ∈ Finset.Ioc (g (n - 1)) (g n), (1 / (k : ℚ))⌋

/-- The closed form printed in the entry: (1 - (-1)^n + 4n + 6n^2)/4. -/
def f (n : ℕ) : ℚ := (1 - (-1 : ℚ) ^ n + 4 * n + 6 * (n : ℚ) ^ 2) / 4

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := by
  sorry

end OMA.S_oeis_a227017
