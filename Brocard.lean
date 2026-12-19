module

public import Brocard.Large
public import Brocard.Finite

/-! Complete classification for the even double factorial. -/

public section
set_option autoImplicit false
open scoped Nat

theorem double_factorial_brocard (n m : ℕ) :
    (2 * n)‼ + 1 = m ^ 2 ↔
      (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7) := by
  constructor
  · intro h
    rcases lt_or_ge n 4 with hn | hn
    · exact Brocard.small hn h
    rcases lt_or_ge n 18000 with ht | ht
    · exact (Brocard.Sieve.finite hn ht h).elim
    · exact (Brocard.large ht h).elim
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide +kernel
