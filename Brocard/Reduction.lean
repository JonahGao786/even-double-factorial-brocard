module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Linarith

/-! Reduction to consecutive factors. The double factorial throughout is
Mathlib's Nat.doubleFactorial. -/

public section
set_option autoImplicit false
open scoped Nat
namespace Brocard

theorem to_neighbors {n m : ℕ} (hn : 2 ≤ n) (he : (2 * n)‼ + 1 = m ^ 2) :
    ∃ a : ℕ, 0 < a ∧ a * (a+1) = 2^(n-2) * n ! := by
  have hD : (2*n)‼ = 4 * (2^(n-2) * n !) := by
    rw [Nat.doubleFactorial_two_mul,← mul_assoc,← show (2:ℕ)^2 = 4 by rfl,← pow_add,
      Nat.add_sub_of_le hn]
  rw [hD] at he
  have odd : m % 2 = 1 := by
    by_contra h
    have hm : m % 2 = 0 := by omega
    have hr : m^2 % 2 = 0 := by rw [sq,Nat.mul_mod,hm,zero_mul,Nat.zero_mod]
    omega
  let a := m / 2
  have hm : m = 2*a + 1 := by unfold a; omega
  rw [hm] at he
  have ha : a * (a+1) = 2^(n-2) * n ! := by nlinarith only [he]
  have hu : 0 < a * (a+1) := by rw [ha]; positivity
  exact ⟨a,Nat.pos_of_mul_pos_right hu,ha⟩

theorem small {n m : ℕ} (hn : n < 4) (he : (2 * n)‼ + 1 = m ^ 2) :
    (n = 2 ∧ m = 3) ∨ (n = 3 ∧ m = 7) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl
  · change 2 = m^2 at he
    rcases le_or_gt m 1 with hm|hm <;> nlinarith
  · change 3 = m^2 at he
    rcases le_or_gt m 1 with hm|hm <;> nlinarith
  · change 9 = m^2 at he
    exact .inl ⟨rfl,by nlinarith⟩
  · change 49 = m^2 at he
    exact .inr ⟨rfl,by nlinarith⟩

end Brocard
