module

public import Brocard.Charges
public import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith

/-! Local credit at a prime of positive multiplicity. At multiplicity four
we change the jet parameters. Translating both parameters by the same
nonnegative amount preserves at least the limiting linear rate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Brocard
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape

private def start (s : Bool) : ℝ := if s then 2 else 1.375

private lemma rates (s : Bool) :
    rate s ≤ score (13/4) (hex.weightLog s) 1 1 := by
  cases s <;> simp only [rate,score,weightLog,Bool.false_eq_true,ite_false,ite_true] <;> beal_num

private lemma bases (s : Bool) :
    2 * rate s - overhead s ≤ score (13/4) (hex.weightLog s) (start s) 1 := by
  cases s <;>
    simp only [rate,overhead,score,weightLog,start,Bool.false_eq_true,ite_false,ite_true] <;>
    beal_num

private lemma shifted {t c σ : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    score (13/4) σ c 1 + t * score (13/4) σ 1 1 ≤
      score (13/4) σ (c+t) (1+t) := by
  have h₀ : 0 ≤ 2*c - 1 := by linarith
  have h₁ : √(2*c - 1) ≤ c :=
    sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (c - 1)]⟩
  have h₂ : √(2*c - 1) + t ≤ √((1+t) * (2*(c+t) - (1+t))) := by
    apply (le_sqrt (by positivity) (mul_nonneg (by linarith) (by linarith))).mpr
    nlinarith only [Real.sq_sqrt h₀, mul_le_mul_of_nonneg_right h₁ ht]
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ exp (-σ / 2) * √(13/4) by positivity)
  simp only [score,one_mul,show (2:ℝ)-1=1 by norm_num,sqrt_one,mul_one] at *
  rw [show (13:ℝ)/4 - 1 = 9/4 by norm_num]
  simp only [div_div_eq_mul_div]
  linarith only [h₃]

private lemma high {m : ℝ} (s : Bool) (hm : 2 ≤ m) :
    rate s * m - overhead s ≤ score (13/4) (hex.weightLog s) (start s + (m-2)) (m-1) := by
  have hc : 1 ≤ start s := by cases s <;> norm_num [start]
  have ht : 0 ≤ m-2 := by linarith
  have h := shifted (σ := hex.weightLog s) ht hc
  rw [show 1+(m-2) = m-1 by ring] at h
  linarith only [h, bases s, mul_le_mul_of_nonneg_left (rates s) ht]

variable {p : Nat.Primes} {z : PadicAlgCl p.val} {k : ℕ}

private lemma ordinary (s : Bool) (hp : p.val ≠ 3) (hk : 0 < k)
    (h : JBound (z - ε s) (k/2 : ℝ) (k/2 - 1)) :
    hex.Local p (13/4) z (credit s k) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos : hex.vd p.val < (k:ℝ)/2 - hex.wild p.val := by
    norm_num [vd, wild, Shape.n, hp]
    linarith
  have hd : hex.depth p.val s (k/2) = (k:ℝ)/2 := by
    cases s <;> norm_num [depth, vd, vf, wild, Shape.n, hp]
  have hf : hex.vf p.val s = 0 := by
    cases s <;> norm_num [vd, vf, wild, Shape.n, hp]
  unfold credit
  rw [ite_eq_right hk.ne']
  split
  · rename_i he
    refine .light s h hpos ?_
    rw [hf,hd,he]
    norm_num
  · rename_i hne
    split
    · have hl : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      refine Local.scaled s (k/2-1) 1 (rate s) h hpos (by linarith)
        (by norm_num) le_rfl ?_ ?_ (rates s) ?_
      · rw [hd]; linarith
      · rw [hd,mul_one]
      · rw [hf]; linarith
    · rename_i hh
      have hl : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
      have hstart : 1 ≤ start s ∧ start s ≤ 2 := by cases s <;> norm_num [start]
      refine .active s (start s + (k/2-2)) (k/2-1) h hpos ?_ ?_ (by linarith)
        (by linarith [hstart.1]) ?_
      · rw [hd]; linarith [hstart.2]
      · rw [hd]
      · rw [hf,mul_zero,zero_add]
        exact high s (by linarith)

private lemma at_three (s : Bool) (hp : p.val = 3)
    (h : JBound (z - ε s) (k/2 : ℝ) (k/2 - 1)) (hu : JExact z 0 (0-1)) :
    hex.Local p (13/4) z (credit s k - 3) := by
  by_cases hk : 5 ≤ k
  · have hl : (5:ℝ) ≤ k := by exact_mod_cast hk
    have he : credit s k = rate s * (k/2) - overhead s := by
      simp [credit,show k ≠ 0 by omega, show k ≠ 1 by omega, show ¬k < 4 by omega]
    rw [he]
    refine Local.scaled s (k/2-2.5) 1 (rate s) h ?_ (by linarith)
      (by norm_num) le_rfl ?_ ?_ (rates s) ?_
    all_goals cases s <;> norm_num [rate,overhead,depth,vd,vf,wild,Shape.n,hp] <;> linarith
  · refine .inactive (D:=1) hu (by norm_num) ?_
    have hl : (k:ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
    norm_num [vd,wild,Shape.n,hp]
    unfold credit
    split_ifs <;> cases s <;> norm_num [rate,overhead] <;> linarith

public theorem marked (s : Bool) (hk : 0 < k)
    (h : JBound (z - ε s) (k/2 : ℝ) (k/2 - 1))
    (hu : p.val = 3 → JExact z 0 (0-1)) :
    hex.Local p (13/4) z (credit s k - 3 * (if p.val = 3 then 1 else 0)) := by
  by_cases hp : p.val = 3
  · simpa only [hp,ite_true,mul_one] using at_three s hp h (hu hp)
  · simpa only [hp,ite_false,mul_zero,sub_zero] using ordinary s hp hk h

end Brocard
