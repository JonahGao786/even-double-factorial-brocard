module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The two flags together. A loss is charged once per prime, and only
depends on the multiplicity in the product of the two coprime factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Brocard

def rate (s : Bool) : ℝ := if s then 0.6569 else 0.2857
def overhead (s : Bool) : ℝ := if s then 0.419 else 0.241

def credit (s : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
  if k < 4 then rate s * ((k:ℝ)/2 - 1) else rate s * ((k:ℝ)/2) - overhead s

def loss (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then 1.4713 else if k < 4 then 0.9426 else 0.66

@[simp] theorem credit_zero (s : Bool) : credit s 0 = 0 := ite_eq_left rfl
@[simp] theorem loss_zero : loss 0 = 0 := ite_eq_left rfl

theorem credit_pair (k : ℕ) :
    credit true k + credit false k = 0.4713 * k - loss k := by
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · norm_num [credit, loss, h1]
  by_cases hk : k < 4 <;> norm_num [credit, loss, h0, h1, hk, rate, overhead] <;> ring

theorem loss_anti {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : loss k ≤ loss j := by
  have hk := hj.trans_le h
  unfold loss
  split_ifs <;> first | omega | norm_num

end Brocard
