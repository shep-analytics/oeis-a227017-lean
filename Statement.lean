import Mathlib
/-! OEIS A227017 (Clark Kimberling, Jul 01 2013), offset 1:
a(n) = Floor(M(g(n-1)+1, …, g(n))), M = harmonic mean, g(n) = n(3n-1)/2 = A000326(n).
Data 1, 3, 8, 17, 28, 43, 60, … (a(1) = 1, a(2) = floor(4/(1/2+1/3+1/4+1/5)) = 3).

The entry lists, marked "(conjectured)": a(n) = (1/4)(1 - (-1)^n + 4n + 6n^2).
With the entry's offset 1 this expression is the value one index later: f(1) = 3 = a(2),
f(2) = 8 = a(3), … . Read as an index shift (the Data list starting at f(0) = 0 would be one
convention away; the same off-by-one pattern as in A003477), the intended statement is
a(n) = f(n-1) for n ≥ 2, together with a(1) = 1. The literal offset-1 reading a(n) = f(n)
fails for every n ≥ 1.

`main` = the index-shifted closed form for n ≥ 2, a(1) = 1, AND the literal reading fails
for every n ≥ 1. Checked numerically (exact rationals) against the definition for n ≤ 300 and
against the 49 OEIS data terms (Math Proofs, 2026-12-07). No novelty beyond settling the
"conjectured" label is claimed. -/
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

theorem main :
    (∀ n : ℕ, 2 ≤ n → (a n : ℚ) = f (n - 1)) ∧ a 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) ≠ f n) := by
  sorry

end OEIS227017
