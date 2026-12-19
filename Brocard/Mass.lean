module

public import Brocard.Charges
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import Mathlib.Tactic.Linarith

/-! Finite prime sums. The two orientations charge a common exceptional
allowance of 3 log 3 each. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Brocard
open Real OAI.NumberTheory.Beal.Cyclic

def gain (a b : ℕ) (p : Nat.Primes) : ℝ :=
  credit true (a.factorization p.val) + credit false (b.factorization p.val) -
    3 * (if p.val = 3 then 1 else 0)

def payment (u : ℕ) (p : Nat.Primes) : ℝ := loss (u.factorization p.val)

def totalLoss (u : ℕ) := primeSum (payment u)

lemma supported {f : ℕ → ℝ} (h0 : f 0 = 0) (a : ℕ) :
    HasPrimeSum (fun p => f (a.factorization p.val))
      (primeSum (fun p => f (a.factorization p.val))) :=
  ⟨(a.factorization.hasFiniteSupport.comp h0).comp_of_injective
    (g := fun p : Nat.Primes => p.val) Subtype.val_injective, rfl⟩

lemma payment_sum (u : ℕ) : HasPrimeSum (payment u) (totalLoss u) :=
  supported loss_zero u

lemma gain_sum (a b : ℕ) : HasPrimeSum (gain a b) (primeSum (gain a b)) :=
  ⟨(((supported (credit_zero true) a).add (supported (credit_zero false) b)).sub
    (HasPrimeSum.three.const_mul 3)).fin, rfl⟩

lemma prime_mono {f g : Nat.Primes → ℝ} {X Y : ℝ}
    (hf : HasPrimeSum f X) (hg : HasPrimeSum g Y) (h : ∀ p, f p ≤ g p) : X ≤ Y := by
  rw [← hf.eq, ← hg.eq]
  exact finsum_le_finsum (hf.fin.mul_left _) (hg.fin.mul_left _)
    (fun p => mul_le_mul_of_nonneg_right (h p)
      (log_nonneg (by exact_mod_cast p.property.one_lt.le)))

lemma separate {a b : ℕ} (h : a.Coprime b) (p : Nat.Primes) :
    a.factorization p.val = 0 ∨ b.factorization p.val = 0 := by
  by_cases ha : p.val ∣ a
  · right
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hb
    exact p.property.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  · exact .inl (Nat.factorization_eq_zero_of_not_dvd ha)

lemma orientations {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    primeSum (gain a b) + primeSum (gain b a) =
      0.4713 * log (a*b : ℕ) - totalLoss (a*b) - 6 * log 3 := by
  have both := (gain_sum a b).add (gain_sum b a)
  have main := ((((HasPrimeSum.factorization (a*b)).const_mul 0.4713).sub
    (payment_sum (a*b))).sub (HasPrimeSum.three.const_mul 6))
  rw [← both.eq]
  apply (main.congr _).eq
  intro p
  simp only [gain,payment,Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  rcases separate hab p with h | h
  · simp only [h,zero_add,credit_zero,add_zero]
    linarith only [credit_pair (b.factorization p.val)]
  · simp only [h,zero_add,credit_zero,add_zero]
    linarith only [credit_pair (a.factorization p.val)]

end Brocard
