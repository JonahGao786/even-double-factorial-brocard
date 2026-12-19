module

public import Brocard.Geometry
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith

/-! Eliminate the height of the larger neighbor by adding the two bounds. -/

public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Brocard
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem neighbor_bound (hg : Global Shape.Local) {a b : ℕ} (ha : 0 < a) (hd : b = a+1) :
    0.1379 * log (a*b : ℕ) ≤ totalLoss (a*b) + 29 := by
  have hb : 0 < b := by omega
  have hab : a.Coprime b := by
    rw [hd]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have pr : PrimitiveSum a b 1 :=
    ⟨ha,hb,one_pos,hab,Nat.coprime_one_right _,Nat.coprime_one_right _,.inr (.inl hd)⟩
  have hf := oriented hg pr
  have hr := oriented hg pr.bac
  have ht : logHt a b 1 = log b := by
    rw [logHt,max_eq_left (by omega : 1 ≤ b),max_eq_right (by omega : a ≤ b)]
  have ht' : logHt b a 1 = log b := by
    rw [logHt,max_eq_left (by omega : 1 ≤ a),max_eq_left (by omega : a ≤ b)]
  rw [ht] at hf
  rw [ht'] at hr
  have hsum := orientations ha hb hab
  have he : log (a*b : ℕ) = log a + log b := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hl : log b ≤ log 2 + log a := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show b ≤ 2*a by omega))
  have hp : 0 ≤ log (a*b : ℕ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ a*b from Nat.mul_pos ha hb))
  linarith only [hf,hr,hsum,hl,hp,he,show log 2 ≤ 0.7 by beal_num,show log 3 ≤ 1.1 by beal_num]

end Brocard
