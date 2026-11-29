import Mathlib

/-!
# A192821: 3-Ramanujan primes, conjecture primepi(a(n)) < 10 n for large n

Source: OEIS A192821 (T. D. Noe, Jul 11 2011; comment of Aug 26 2011:
it is conjectured that primepi(a(n)) < 10*n for large n).

Ramanujan primes (A104272): R(n) is the least m such that the interval (x/2, x]
contains at least n primes for every x >= m. The 2-Ramanujan primes (A192820) are
obtained in the same way with Ramanujan primes in place of primes, and the
3-Ramanujan primes (A192821) with 2-Ramanujan primes in place of primes:
a(n) is the least m such that (x/2, x] contains at least n 2-Ramanujan primes for
every x >= m (and not for x = m - 1).

Conventions. For real x the set of integers in (x/2, x] equals the integers in
(floor(x)/2, floor(x)], so it suffices to let x range over natural numbers.
The entry notes that the existence of a(n) is not proved (no upper bound is known),
so the statement asserts, for all large n, both that a(n) exists and the bound.
The definitions were checked numerically: with this reading the first 45 terms of
A192821 (41, 149, 227, ...) are reproduced.
-/

namespace OMA.S_oeis_a192821

open Classical

/-- Number of elements of `S` in the integer interval `(x/2, x]`. -/
noncomputable def cnt (S : Set ℕ) (x : ℕ) : ℕ :=
  ((Finset.Ioc (x / 2) x).filter (fun k => k ∈ S)).card

/-- `m` works for index `n`: every `x ≥ m` has at least `n` elements of `S` in `(x/2, x]`. -/
def Works (S : Set ℕ) (n m : ℕ) : Prop := ∀ x : ℕ, m ≤ x → n ≤ cnt S x

/-- The `n`-th generalized Ramanujan number of `S` (meaningful when some `m` works). -/
noncomputable def ramSeq (S : Set ℕ) (n : ℕ) : ℕ := sInf {m | Works S n m}

/-- The set of all generalized Ramanujan numbers of `S` that exist. -/
def ramSet (S : Set ℕ) : Set ℕ :=
  {r | ∃ n : ℕ, 1 ≤ n ∧ (∃ m, Works S n m) ∧ r = ramSeq S n}

/-- Ramanujan primes, A104272. -/
def ram1 : Set ℕ := ramSet {p | p.Prime}

/-- 2-Ramanujan primes, A192820. -/
def ram2 : Set ℕ := ramSet ram1

/-- A192821(n): the `n`-th 3-Ramanujan prime. -/
noncomputable def a (n : ℕ) : ℕ := ramSeq ram2 n

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ m : ℕ, Works ram2 n m) ∧ Nat.primeCounting (a n) < 10 * n := by
  sorry

end OMA.S_oeis_a192821
