import Mathlib

/-!
# Statement of McEachen's conjecture on OEIS A048610 (as proved here)

This file contains only the definitions used in the statement of the main theorem
`A048610.a048610_mod_ten` (in `Main.lean`). These definitions and that theorem's statement are
what a human reviewer must check; all proofs are machine-checked by Lean.

* `c m` counts pairs `(x, y)` of natural numbers with `0 < x ≤ y` and `x² + y² = m`,
  directly by enumeration (both coordinates of such a pair are at most `m`).
* `BreuschHypothesis` is the one outside theorem the proof uses, stated as an explicit
  hypothesis (it is *not* proved in Lean): R. Breusch (1932) proved that for every real
  `x ≥ 7` there is a prime `q ≡ 1 (mod 4)` with `x < q < 2x`. We only use natural `x`.
-/

namespace A048610

/-- The number of pairs `(x, y)` with `0 < x ≤ y` and `x ^ 2 + y ^ 2 = m`, counted directly. -/
def c (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m)).card

/-- Breusch (1932), restricted to natural `x`: for every `x ≥ 7` there is a prime
`q ≡ 1 (mod 4)` with `x < q < 2x`. Used as an explicit hypothesis, not proved here. -/
def BreuschHypothesis : Prop :=
  ∀ x : ℕ, 7 ≤ x → ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ x < q ∧ q < 2 * x

end A048610
