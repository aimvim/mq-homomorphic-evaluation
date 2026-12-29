import Shared

/-! Finite bounds separating three growth rates. b is J-2.
All quantities in this module are linear dimensions, including the one
coordinate used for normalization. -/
set_option autoImplicit false
namespace Growth
open Finset

def next (s : ℕ × ℕ) := ((s.1+1).choose 2, 2*s.1*s.2+s.2^2)
def level (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2,b)
  | j+1 => next (level b j)
def total (b j : ℕ) := (level b j).1 + (level b j).2

theorem common (e : ℕ) : (e+1).choose 2 ≤ e^2 := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.add_mul,one_mul,sq]
  have h := Nat.le_mul_self e
  omega

theorem step (b j : ℕ) :
    (level b j).2 ^ 2 ≤ (level b (j+1)).2 ∧ total b (j+1) ≤ total b j ^ 2 := by
  simp only [total,level,next]
  constructor
  · exact Nat.le_add_left _ _
  · calc
      _ ≤ (level b j).1^2 + (2*(level b j).1*(level b j).2 + (level b j).2^2) :=
        Nat.add_le_add_right (common _) _
      _ = _ := by ring

theorem envelope (b k : ℕ) :
    (b^2+4*b)^(2^k) ≤ (level b (k+1)).2 ∧
     total b (k+1) ≤ (b^2+4*b+3)^(2^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,total,level,next]
    rw [show (2+1:ℕ).choose 2 = 3 by decide]
    constructor <;> exact le_of_eq (by ring)
  | succ k ih =>
    rw [Nat.pow_succ 2 k, Nat.pow_mul (b^2+4*b), Nat.pow_mul (b^2+4*b+3)]
    have h := step b (k+1)
    exact ⟨(Nat.pow_le_pow_left ih.1 2).trans h.1,h.2.trans (Nat.pow_le_pow_left ih.2 2)⟩

def fused (b p m : ℕ) :=
  ∑ i ∈ range (m+1), (b^(m-i) * m.choose i) * min p (i+1)

theorem fused_bounds (b p m : ℕ) (hp : 1 ≤ p) :
    (b+1)^m ≤ fused b p m ∧ fused b p m ≤ p*(b+1)^m := by
  have e : (b+1)^m = ∑ i ∈ range (m+1), b^(m-i) * m.choose i := by
    rw [add_comm b 1,add_pow]
    simp
  rw [e,fused,Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    have h := Nat.mul_le_mul_left (b^(m-i)*m.choose i) (le_min hp (Nat.succ_pos i))
    simpa using h
  · apply sum_le_sum
    intro i _
    rw [mul_comm p]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)

theorem distinct (b : ℕ) (hb : 1 ≤ b) :
    (b+1)^2 < b^2+4*b ∧ b^2+4*b+3 < (b+2)^2 := by
  rw [show (b+1)^2 = b^2+2*b+1 by ring,show (b+2)^2 = b^2+4*b+4 by ring]
  omega

theorem example_four :
    total 12 2 = 38022 ∧ fused 12 5 4 = 37349 ∧ 14^4 = (38416:ℕ) := by decide

#print axioms envelope
#print axioms fused_bounds
#print axioms distinct
#print axioms example_four
end Growth
