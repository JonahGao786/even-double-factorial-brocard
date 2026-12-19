module

public import Brocard.Mass
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! A linear combination of six factorials covers the local losses.
The floor inequality uses 1/2 + 1/3 + 1/7 + 1/43 = 1 - 1/1806.
We apply it to each prime power in Legendre's formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Brocard
open Finset Real OAI.NumberTheory.Beal.Cyclic
open scoped Nat

def form (a b c d e f : ℝ) : ℝ :=
  1.4713 * a - 2 * b - 1.2252 * c + 0.2826 * d - 0.66 * e - 0.66 * f

def layer (k : ℕ) : ℝ :=
  form k (k/2 : ℕ) (k/3 : ℕ) (k/6 : ℕ) (k/7 : ℕ) (k/43 : ℕ)

lemma layer_bound (k : ℕ) : loss k ≤ layer k := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [loss,layer,form]
  have h₁ : 2 * ((k/2 : ℕ) : ℝ) ≤ k := by
    exact_mod_cast (show 2 * (k/2) ≤ k by omega)
  have h₂ : ((k/2 : ℕ) : ℝ) + 2 * (k/3 : ℕ) ≤ (k:ℝ) + (k/6 : ℕ) := by
    exact_mod_cast (show k/2 + 2 * (k/3) ≤ k + k/6 by omega)
  have h₃ : ((k/2 : ℕ) : ℝ) + (k/3 : ℕ) + (k/7 : ℕ) + (k/43 : ℕ) + 1 ≤ k := by
    exact_mod_cast (show k/2 + k/3 + k/7 + k/43 + 1 ≤ k by omega)
  simp only [loss,show k ≠ 0 by omega,show k ≠ 1 by omega,hk,ite_false,layer,form]
  linarith only [h₁,h₂,h₃]

lemma layer_nonneg (k : ℕ) : 0 ≤ layer k := by
  apply le_trans _ (layer_bound k)
  unfold loss
  split_ifs <;> norm_num

def toll (n : ℕ) : ℝ :=
  form (log n !) (log (n/2)!) (log (n/3)!) (log (n/6)!) (log (n/7)!) (log (n/43)!)

def weighted (n : ℕ) (p : Nat.Primes) : ℝ :=
  form ((n !).factorization p.val) (((n/2)!).factorization p.val)
    (((n/3)!).factorization p.val) (((n/6)!).factorization p.val)
    (((n/7)!).factorization p.val) (((n/43)!).factorization p.val)

lemma weighted_sum (n : ℕ) : HasPrimeSum (weighted n) (toll n) := by
  have s (k : ℕ) := HasPrimeSum.factorization (k !)
  exact ((((((s n).const_mul 1.4713).sub ((s (n/2)).const_mul 2)).sub
    ((s (n/3)).const_mul 1.2252)).add ((s (n/6)).const_mul 0.2826)).sub
    ((s (n/7)).const_mul 0.66)).sub ((s (n/43)).const_mul 0.66)

private lemma legendre (n d : ℕ) (p : Nat.Primes) :
    (((n/d)!).factorization p.val : ℝ) =
      ∑ i ∈ Ico 1 (n+2), ((n / p.val ^ i / d : ℕ) : ℝ) := by
  have h : Nat.log p.val (n/d) < n+2 :=
    lt_of_le_of_lt ((Nat.log_le_self ..).trans (Nat.div_le_self n d)) (by omega)
  rw [Nat.factorization_factorial p.property h, Nat.cast_sum]
  exact sum_congr rfl fun _ _ => by rw [Nat.div_right_comm]

lemma weighted_eq (n : ℕ) (p : Nat.Primes) :
    weighted n p = ∑ i ∈ Ico 1 (n+2), layer (n / p.val^i) := by
  have h := legendre n 1 p
  simp only [Nat.div_one] at h
  unfold weighted
  rw [h,legendre,legendre,legendre,legendre,legendre]
  simp only [layer,form,sum_sub_distrib,sum_add_distrib,mul_sum]

lemma first_layer (n : ℕ) (p : Nat.Primes) : loss (n/p.val) ≤ weighted n p := by
  rw [weighted_eq]
  apply (layer_bound _).trans
  have h := single_le_sum (f:=fun i => layer (n / p.val^i)) (fun _ _ => layer_nonneg _)
    (show 1 ∈ Ico 1 (n+2) by simp)
  simpa only [pow_one] using h

lemma factorial_loss {n u : ℕ} (hn : 2 ≤ n) (hu : u = 2^(n-2) * n !) :
    totalLoss u ≤ toll n := by
  apply prime_mono (payment_sum u) (weighted_sum n)
  intro p
  apply le_trans _ (first_layer n p)
  unfold payment
  by_cases h : p.val ≤ n
  · apply loss_anti (Nat.div_pos h p.property.pos)
    have h₀ : n / p.val ≤ ((n !).factorization p.val) := by
      rw [Nat.factorization_factorial p.property
        (show Nat.log p.val n < n+2 by have := Nat.log_le_self p.val n; omega)]
      have hs := single_le_sum (f:=fun i => n / p.val^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (n+2) by simp)
      simpa only [pow_one] using hs
    rw [hu,Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),Finsupp.add_apply]
    exact h₀.trans (Nat.le_add_left _ _)
  · have hnd : ¬p.val ∣ u := by
      rw [hu]
      intro hd
      rcases p.property.dvd_mul.mp hd with hp | hp
      · exact h ((Nat.le_of_dvd (by decide : 0 < 2) (p.property.dvd_of_dvd_pow hp)).trans hn)
      · exact h (p.property.dvd_factorial.mp hp)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd,Nat.div_eq_of_lt (by omega)]

end Brocard
