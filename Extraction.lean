import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strong leftover hashing, in squared statistical distance form. -/
set_option autoImplicit false
noncomputable section
namespace Extraction
open Finset
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq Y]

def cardR (A : Type) [Fintype A] : ℝ := Fintype.card A
def hit (a b : Y) : ℝ := if a = b then 1 else 0

theorem same_point (a b : Y) :
    (∑ y, hit a y * hit b y) = hit a b := by
  by_cases h : a = b
  · subst b
    simp [hit]
  · simp [hit,h]

variable (P : H → X → Y)

def pairwiseEq : Prop := ∀ x x' : X, x ≠ x' →
    cardR Y * (∑ h, hit (P h x) (P h x')) = cardR H

def count (h : H) (y : Y) := ∑ x, hit (P h x) y

omit [Fintype H] in
theorem first (h : H) : (∑ y, count P h y) = cardR X := by
  unfold count
  rw [sum_comm]
  simp [hit,cardR]

omit [Fintype H] in
theorem second (h : H) :
    (∑ y, count P h y ^ 2) = ∑ x, ∑ z, hit (P h x) (P h z) := by
  simp only [count,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [same_point]
  apply sum_congr rfl
  intro z _
  simp [hit,eq_comm]

omit [Fintype X] in
theorem pair_sum [DecidableEq X] (good : pairwiseEq P) (x z : X) :
    cardR Y * (∑ h, hit (P h x) (P h z)) =
      cardR H + (cardR Y - 1)*cardR H*hit x z := by
  by_cases e : x = z
  · subst z
    simp [cardR,hit]
    ring
  · rw [good x z e]
    simp [hit,e]

theorem second_total (good : pairwiseEq P) :
    cardR Y * (∑ h, ∑ y, count P h y ^ 2) =
      cardR H * cardR X * (cardR X + cardR Y - 1) := by
  classical
  simp_rw [second]
  rw [sum_comm,mul_sum]
  have step (x : X) : cardR Y * (∑ h, ∑ z, hit (P h x) (P h z)) =
      cardR X * cardR H + (cardR Y-1)*cardR H := by
    rw [sum_comm,mul_sum]
    simp_rw [pair_sum P good]
    simp [sum_add_distrib,hit,cardR,mul_ite]
  simp_rw [step]
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold cardR
  ring

def diff (h : H) (y : Y) := cardR Y * count P h y - cardR X

theorem variance (good : pairwiseEq P) :
    (∑ h, ∑ y, diff P h y ^ 2) = cardR H * cardR X * cardR Y * (cardR Y - 1) := by
  have e (h : H) (y : Y) : diff P h y ^ 2 =
      cardR Y ^ 2 * count P h y ^ 2 -
      (2 * cardR Y * cardR X) * count P h y + cardR X ^ 2 := by
    unfold diff
    ring
  simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,first]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have mom := second_total P good
  unfold cardR at *
  linear_combination (Fintype.card Y : ℝ) * mom

def tv : ℝ :=
  (∑ h, ∑ y, |diff P h y|) / (2 * cardR H * cardR X * cardR Y)

theorem leftover [Nonempty H] [Nonempty X] [Nonempty Y] (good : pairwiseEq P) :
    4 * cardR X * tv P ^ 2 ≤ cardR Y - 1 := by
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset (H × Y))
    (fun _ => (1 : ℝ)) (fun p => |diff P p.1 p.2|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs,
    Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul] at cs
  rw [variance P good] at cs
  unfold tv cardR at *
  have ph : (0 : ℝ) < Fintype.card H := by positivity
  have px : (0 : ℝ) < Fintype.card X := by positivity
  have py : (0 : ℝ) < Fintype.card Y := by positivity
  field_simp
  nlinarith

section LinearCoefficients
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable [AddCommGroup Y] [Module K Y]

/-- Condition on all higher-degree and constant coefficients. -/
def mask (u : (I → K) → Y) (a : I → Y) (x : I → K) : Y :=
  u x + ∑ i, x i • a i

omit [Fintype Y] [DecidableEq Y] in
theorem move_mask (u : (I → K) → Y) (a : I → Y) (x : I → K) (i : I) (v : Y) :
    mask u (a + fun j => if j = i then v else 0) x = mask u a x + x i • v := by
  simp [mask,smul_add,smul_ite,sum_add_distrib,add_assoc]

theorem linear_collision (u : (I → K) → Y) : pairwiseEq (mask u) := by
  intro x z ne
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ z i := Function.ne_iff.mp ne
  let D : (I → Y) → Y := fun a => mask u a x - mask u a z
  have balance (v : Y) : (∑ a, hit (mask u a x) (mask u a z)) = ∑ a, hit (D a) v := by
    let s := (x i-z i)⁻¹ • v
    let E := Equiv.addRight (fun j => if j = i then s else (0 : Y))
    apply Fintype.sum_equiv E
    intro a
    have eq : D (E a) = D a + v := by
      change mask u (a + fun j => if j = i then s else 0) x -
        mask u (a + fun j => if j = i then s else 0) z = D a + v
      rw [move_mask,move_mask,add_sub_add_comm,← sub_smul]
      rw [smul_inv_smul₀ (sub_ne_zero.mpr hi)]
    rw [eq]
    simp [hit,D,sub_eq_zero]
  calc
    _ = ∑ _v : Y, ∑ a, hit (mask u a x) (mask u a z) := by simp [cardR]
    _ = ∑ v : Y, ∑ a, hit (D a) v := sum_congr rfl fun v _ => balance v
    _ = _ := by rw [sum_comm]; simp [hit,cardR]

theorem mask_bound [Fintype K] (u : (I → K) → Y) :
    4 * cardR (I → K) * tv (mask u) ^ 2 ≤ cardR Y - 1 :=
  leftover _ (linear_collision u)
end LinearCoefficients

#print axioms mask_bound
#print axioms variance
#print axioms leftover
end Extraction
