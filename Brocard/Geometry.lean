module

import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
public import OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
public import Brocard.Mass
public import Brocard.Local
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith

/-! Use the unit (y+x)/(y-x), where y² - x² = 1. We need a jet
estimate for square roots of arbitrary nonzero integers, including
those with a prime of multiplicity one. The two-point frame and the
archimedean bound are the ones proved in OAI's DegreeSixBound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Brocard
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open DegreeSix (w two w_bounds int_exact unit_factors)

variable {a b : ℕ} {p : Nat.Primes} {X Y : ℤ} {x y : PadicAlgCl p.val}

private lemma jet_root (hX : X.natAbs = a) (ha : 0 < a) (hx : x^2 = X) :
    JExact x (a.factorization p.val / 2 : ℝ) (a.factorization p.val / 2 - 1 - w p) := by
  have h := int_exact p hX ha
  rw [← hx] at h
  simpa only [Nat.cast_ofNat] using h.of_pow (two p)

private lemma unit_root (hX : X.natAbs = a) (ha : 0 < a) (hx : x^2 = X)
    (h0 : a.factorization p.val = 0) : DegreeSix.Input p x 0 := by
  have h := int_exact p hX ha
  rw [h0,Nat.cast_zero] at h
  have hu : JExact (x^2) 0 (0-0) := by
    rw [hx,sub_zero]
    exact (JBound.intCast X).exact h.val
  refine ⟨le_rfl, ?_⟩
  simpa using hu.of_pow (two p)

private lemma two_div {m : ℝ} (hx : JExact x m (m - 1 - w p))
    (hy : JExact y 0 (-1 - w p)) : JBound (2*x/y) m (m-1) := by
  have h₂ := (JBound.natCast (p:=p.val) 2).exact (two p)
  rw [Nat.cast_ofNat] at h₂
  apply ((h₂.mul hx).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero,zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private lemma one_place (h : PrimitiveSum a b 1) (hX : X.natAbs = a) (hY : Y.natAbs = b)
    (hd : Y - X = 1) (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p (13/4) ((y+x)/(y-x)) (gain a b p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  have ha := jet_root hX h.a_pos hx
  have hb := jet_root hY h.b_pos hy
  have hx' : JBound x 0 (-1-w p) :=
    ha.bound.mono (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (a.factorization p.val)])
  have hy' : JBound y 0 (-1-w p) :=
    hb.bound.mono (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (b.factorization p.val)])
  have he : (y+x)*(y-x) = 1 := by
    rw [← sq_sub_sq, hy, hx, ← Int.cast_sub, hd, Int.cast_one]
  obtain ⟨hr,ht⟩ := unit_factors (p:=p) (x:=y+x) (y:=y-x)
    (by rw [he]; exact JExact.one.val) (hy'.add hx').val (hy'.sub hx').val
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have hj := (hy'.sub hx').exact ht
  have hu (hp : p.val = 3) : JExact ((y+x)/(y-x)) 0 (0-1) := by
    simpa [w,hp] using ((hy'.add hx').exact hr).div hj
  have hc := separate h.ab p
  unfold gain
  by_cases pa : a.factorization p.val = 0
  · rw [pa,credit_zero,zero_add]
    by_cases pb : b.factorization p.val = 0
    · rw [pb,credit_zero]
      have ax := unit_root hX h.a_pos hx pa
      have ay := unit_root hY h.b_pos hy pb
      have near := ax.two_div ((ay.bound.sub ax.bound).exact ht)
      rw [show 2*x/(y-x) = (y+x)/(y-x)-1 by field_simp [ht.ne]; ring] at near
      norm_num at near
      have jet := near.add JExact.one.bound
      rw [sub_add_cancel] at jet
      have hval : VExact p.val ((y+x)/(y-x)) 0 := by simpa using hr.div ht
      refine .inactive (D:=0) (by simpa using jet.exact hval :
        JExact ((y+x)/(y-x)) 0 (0-0)) le_rfl ?_
      by_cases hp : p.val = 3 <;> norm_num [vd,wild,Shape.n,hp]
    · apply marked false (Nat.pos_of_ne_zero pb) _ hu
      change JBound ((y+x)/(y-x) - -1) _ _
      rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
      exact two_div hb hj
  · rw [hc.resolve_left pa,credit_zero,add_zero]
    apply marked true (Nat.pos_of_ne_zero pa) _ hu
    change JBound ((y+x)/(y-x) - 1) _ _
    rw [show (y+x)/(y-x) - 1 = 2*x/(y-x) by field_simp [ht.ne]; ring]
    exact two_div ha hj

private lemma fee :
    log 2 + hex.delta + max 0 (log 3 + budget (13/4)) ≤ 1.652 := by
  simp only [delta,e,budget]
  beal_num

public theorem oriented (hg : Global Shape.Local) (h : PrimitiveSum a b 1) :
    primeSum (gain a b) ≤ logHt a b 1 / 3 + 10.652 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (by decide : 0 < 2)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  obtain ⟨R,card,mem,stable,avoid⟩ := DegreeSix.envelope ω hx hy
    (by have := h.a_pos; omega) (by have := h.b_pos; omega) (by omega)
  let A := log 2 + logHt a b 1 / 3 + 9
  have hA : 9 + primeSum (fun _ => 0) ≤ A := by
    rw [HasPrimeSum.zero.eq]
    have hp := h.logc_le
    rw [Nat.cast_one,log_one] at hp
    dsimp [A]
    linarith [log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have hb := hg hex ω R (fun _ : Unit => y+x) (fun _ => y-x) (13/4) A (gain a b)
    (fun _ => 0) hω stable avoid (fun _ => mem) (by norm_num)
    (gain_sum a b).fin HasPrimeSum.zero.fin (by
      intro _ σ
      rw [map_add,map_sub]
      exact (DegreeSix.arch h hX hY hd (by rw [← map_pow,hx,map_intCast])
        (by rw [← map_pow,hy,map_intCast])).trans (le_add_of_nonneg_right (by norm_num))) (by
      intro p σ
      rw [map_add,map_sub]
      obtain ⟨hl,hpad⟩ := one_place (p:=p) (x:=σ x) (y:=σ y) h hX hY (by omega)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      exact ⟨fun _ => gain a b p,fun _ => ⟨hl,hpad.le⟩,by simp [hpad]⟩) hA
  rw [card,show (hex.n:ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [Shape.n]] at hb
  dsimp [A] at hb
  linarith only [hb,fee]

end Brocard
