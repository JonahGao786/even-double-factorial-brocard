import Brocard

set_option autoImplicit false
open scoped Nat

-- Check the literal question as well as its elaboration without the notation.
example (n m : ℕ) :
    (2 * n)‼ + 1 = m ^ 2 ↔
      (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7) :=
  double_factorial_brocard n m

example : ∀ n m : Nat, Nat.doubleFactorial (2 * n) + 1 = m ^ 2 ↔
    (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7) :=
  double_factorial_brocard

#check @double_factorial_brocard
set_option pp.notation false in
#check @double_factorial_brocard
#print axioms Brocard.spectral_input
#print axioms Brocard.oriented
#print axioms Brocard.neighbor_bound
#print axioms Brocard.factorial_loss
#print axioms Brocard.growth
#print axioms Brocard.to_neighbors
#print axioms Brocard.large
#print axioms Brocard.Sieve.advance
#print axioms Brocard.Sieve.finite
#print axioms Brocard.small
#print axioms double_factorial_brocard
