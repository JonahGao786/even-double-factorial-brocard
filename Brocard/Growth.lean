module

public import Brocard.Factorial
import Mathlib.Analysis.SpecialFunctions.Stirling
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith

/-! Explicit estimates for the six factorials. All interval calculations
in this file construct proofs with rational endpoints in the kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Brocard
open Real
open scoped Nat

private def mainTerm (x : ℝ) : ℝ := x * (log x - 1)

private lemma stirling {n : ℕ} (hn : 0 < n) :
    mainTerm n ≤ log n ! ∧ log n ! ≤ mainTerm n + log n / 2 + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl := Stirling.log_stirlingSeq_bounded_by_constant k
  have hu := Stirling.log_stirlingSeq'_antitone (show 0 ≤ k from Nat.zero_le k)
  change log (Stirling.stirlingSeq (k+1)) ≤ log (Stirling.stirlingSeq 1) at hu
  rw [Stirling.stirlingSeq_one,log_div (by positivity) (by positivity),log_exp,
    log_sqrt (by norm_num)] at hu
  have hf := Stirling.log_stirlingSeq_formula (k+1)
  rw [log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),log_exp] at hf
  have hlog := log_nonneg (show (1:ℝ) ≤ (k+1 : ℕ) by exact_mod_cast hn)
  unfold mainTerm
  constructor <;> linarith only [hl,hu,hf,hlog]

private lemma lower_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y) * log y ≤ mainTerm x - mainTerm y := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have H := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at H
  unfold mainTerm
  linarith only [H]

private def model (n d : ℕ) : ℝ := (n:ℝ) / d * (log n - 1 - log d)

private lemma scaled {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    model n d - log n ≤ log (n/d)! ∧
    log (n/d)! ≤ model n d + log n / 2 + 1 := by
  let r : ℝ := (n:ℝ) / d
  let m : ℝ := (n/d : ℕ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm₀ := Nat.div_pos hdn hd
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ n/d from hm₀)
  have hr : m ≤ r := (le_div_iff₀ hd').mpr (by unfold m; exact_mod_cast Nat.div_mul_le_self n d)
  have hr' : r ≤ m + 1 := by
    apply (div_le_iff₀ hd').mpr
    unfold m
    exact_mod_cast (show n ≤ (n/d+1)*d by
      have h := Nat.mod_lt n hd
      have h' := Nat.mod_add_div n d
      rw [add_mul,one_mul,Nat.mul_comm (n/d)]
      omega)
  have hrn : r ≤ n := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hp : 0 < m := by linarith
  have hq : 0 < r := hp.trans_le hr
  have he : model n d = mainTerm r := by
    unfold model mainTerm r
    rw [log_div (by exact_mod_cast (hd.trans_le hdn).ne') hd'.ne']
    ring
  have hl : log r ≤ log n := log_le_log hq hrn
  have hml : log m ≤ log r := log_le_log hp hr
  have h₀ := log_nonneg hm
  have hlo : mainTerm r - log n ≤ mainTerm m := by
    linarith only [lower_tangent hp hq,hl,
      mul_le_mul_of_nonneg_right hr' (h₀.trans hml)]
  have hhi : mainTerm m ≤ mainTerm r := by
    linarith only [lower_tangent hq hp,mul_nonneg (sub_nonneg.mpr hr) h₀]
  rw [he]
  have hf : mainTerm m ≤ log (n/d)! ∧ log (n/d)! ≤ mainTerm m + log m/2 + 1 :=
    stirling hm₀
  exact ⟨hlo.trans hf.1,by linarith only [hf.2,hhi,hml,hl]⟩

private lemma coefficient :
    2 * log 2 / 2 + 1.2252 * log 3 / 3 - 0.2826 * log 6 / 6 +
      0.66 * log 7 / 7 + 0.66 * log 43 / 43 ≤ 1.299 := by beal_num

private lemma toll_bound {n : ℕ} (hn : 18000 ≤ n) (hlog : 1 ≤ log n) :
    toll n ≤ 0.00037 * mainTerm n + 1.299 * n + 5.5 * log n + 2 := by
  have h₁ := (stirling (n:=n) (by omega)).2
  have h₂ := (scaled (n:=n) (d:=2) (by decide) (by omega)).1
  have h₃ := (scaled (n:=n) (d:=3) (by decide) (by omega)).1
  have h₆ := (scaled (n:=n) (d:=6) (by decide) (by omega)).2
  have h₇ := (scaled (n:=n) (d:=7) (by decide) (by omega)).1
  have h₄₃ := (scaled (n:=n) (d:=43) (by decide) (by omega)).1
  have hc := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg (α:=ℝ) n)
  have hm : 0 ≤ mainTerm n := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlog)
  simp only [toll,form,model,mainTerm,Nat.cast_ofNat] at *
  linarith only [h₁,h₂,h₃,h₆,h₇,h₄₃,hc,hm,hlog]

public theorem growth {n u : ℕ} (hn : 18000 ≤ n) (hu : u = 2^(n-2) * n !) :
    totalLoss u + 29 < 0.1379 * log u := by
  have hn' : (18000:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 9.798 ≤ log n := le_trans (by beal_num : (9.798:ℝ) ≤ log 18000)
    (log_le_log (by norm_num) hn')
  have ht := (factorial_loss (by omega) hu).trans (toll_bound hn (by linarith))
  have hf := (stirling (n:=n) (by omega)).1
  have he : log u = ((n:ℝ)-2)*log 2 + log n ! := by
    rw [hu,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,
      Nat.cast_sub (by omega)]
    norm_num
  have hb := mul_le_mul_of_nonneg_left (by beal_num : (0.693:ℝ) ≤ log 2)
    (show 0 ≤ (n:ℝ)-2 by linarith)
  have hd := mul_nonneg (show 0 ≤ 0.13753 * (n:ℝ) - 5.5 by linarith)
    (sub_nonneg.mpr hl)
  unfold mainTerm at ht hf
  linarith only [ht,hf,he,hb,hd,hn']

end Brocard
