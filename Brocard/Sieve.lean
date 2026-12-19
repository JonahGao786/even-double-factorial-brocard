module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic

/-!
A single residue modulo M suffices for every prime dividing M.
Write p = 2ab + 1 and compute first the a-th and then the b-th power,
reducing modulo p in between. For any square this is either zero or one.
The loop checks each obstruction and the last residue of its block.
-/

@[expose] public section
set_option autoImplicit false
namespace Brocard.Sieve
open scoped Nat

def test (a b x : ℕ) : Bool :=
  let p := 2*a*b+1
  Nat.ble 2 (((x % p) ^ a % p) ^ b % p)

def Sound (M : ℕ) (t : ℕ → Bool) : Prop :=
  ∀ x m : ℕ, x ≡ m^2 [MOD M] → t x = false

theorem sound_test {M a b : ℕ} (hp : (2*a*b+1).Prime) (hd : 2*a*b+1 ∣ M) :
    Sound M (test a b) := by
  intro x m hx
  let p := 2*a*b+1
  have h : x ≡ m^2 [MOD p] := hx.of_dvd hd
  have h₁ := ((Nat.mod_modEq x p).trans h).pow a
  have h₂ := ((Nat.mod_modEq ((x%p)^a) p).trans h₁).pow b
  have he : 2*a*b = p-1 := by unfold p; omega
  rw [← pow_mul,← pow_mul,← mul_assoc 2 a b,he] at h₂
  change Nat.ble 2 (((x % p) ^ a % p) ^ b % p) = false
  rw [show ((x % p) ^ a % p) ^ b % p = m^(p-1) % p from h₂]
  by_cases hm : p ∣ m
  · have hl : 1 < p := hp.one_lt
    rw [Nat.mod_eq_zero_of_dvd (dvd_pow hm (by omega : p-1 ≠ 0))]
    rfl
  · have hc : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hm).symm
    have hu := Nat.pow_totient_mod_eq_one (show 1 < p from hp.one_lt) hc
    rw [Nat.totient_prime (show p.Prime from hp)] at hu
    rw [hu]
    rfl

theorem Sound.join {M : ℕ} {f g : ℕ → Bool} (h : Sound M f) (k : Sound M g) :
    Sound M (fun x => f x || g x) := by
  intro x m hx
  change (f x || g x) = false
  rw [h x m hx,k x m hx]
  rfl

def State (M n z : ℕ) : Prop :=
  z ≡ (2*n)‼ [MOD M] ∧
  ∀ i m : ℕ, 4 ≤ i → i < n → (2*i)‼ + 1 ≠ m^2

theorem initial (M : ℕ) : State M 4 384 :=
  ⟨Nat.ModEq.rfl,fun i _ hi hj => by omega⟩

def scan (M : ℕ) (t : ℕ → Bool) (last : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, z => z == last
  | k+1, n, z => t (z+1) && scan M t last k (n+1) ((2*(n+1)*z) % M)

theorem advance {M n z last : ℕ} {t : ℕ → Bool} (ht : Sound M t)
    (k : ℕ) (h : State M n z) (hc : scan M t last k n z = true) :
    State M (n+k) last := by
  induction k generalizing n z with
  | zero =>
    simp only [scan,beq_iff_eq] at hc
    subst last
    exact h
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at hc
    rw [show n+(k+1) = n+1+k by omega]
    apply ih _ hc.2
    constructor
    · refine (Nat.mod_modEq _ _).trans ?_
      have hr := h.1.mul_left (2*(n+1))
      rw [Nat.mul_add,Nat.mul_one,Nat.doubleFactorial_add_two]
      simpa only [Nat.mul_add,Nat.mul_one] using hr
    · intro i m hi hin he
      rcases lt_or_eq_of_le (show i ≤ n by omega) with hl|rfl
      · exact h.2 i m hi hl he
      have hh := h.1.add_right 1
      rw [he] at hh
      exact Bool.noConfusion (hc.1.symm.trans (ht _ _ hh))

end Brocard.Sieve
