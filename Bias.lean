import Separation
import Shared

/-! Simultaneous coordinates for the five slices of translated squares.
The trace is the common scalar. Coordinate zero is always one. -/
set_option autoImplicit false
noncomputable section
namespace Bias
open Tables Module Submodule

def keep (a : Param) : Fin 13 → F :=
  let c := coefficients a
  ![c 0,c 1,c 2,c 3,c 4,c 5,c 7,c 8,c 9,c 10,c 11,c 12,c 13]

def total (a : Param) := coefficients a 4 + coefficients a 5 + coefficients a 6
def param (t : F) (z : Point) : Param := (-2*z.1,-2*z.2.1,-2*z.2.2,q z + t)
def reduced (t : F) (z : Point) := keep (param t z)
def row (t : F) (z y : Point) := (shift z y + t)^2

def assemble : ((Fin 13 → F) × F) →ₗ[F] (Point → F) where
  toFun v y := (∑ i, v.1 i * basis13 y i) + v.2 * y.2.2^2
  map_add' x y := by
    ext z
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' t x := by
    ext y
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      mul_add,Finset.mul_sum,mul_assoc]

set_option maxHeartbeats 1500000 in
theorem reconstruct (a : Param) : assemble (keep a,total a) = lifted a := by
  ext y
  rw [full_formula]
  change (∑ i, keep a i * basis13 y i) + total a * y.2.2^2 = _
  simp [Fin.sum_univ_succ,basis13,basis14,keep,total]
  ring

theorem injective : Function.Injective assemble := by
  have sub : span F (Set.range lifted) ≤ assemble.range := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨_,reconstruct a⟩
  have le : 14 ≤ finrank F assemble.range := by
    rw [← lifted_rank]
    exact Submodule.finrank_mono sub
  have e := assemble.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Module.finrank_self] at e
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem trace (t : F) (z : Point) : total (param t z) = t := by
  have e : (5:F) = 0 := by decide
  simp [total,param,coefficients,q]
  linear_combination (2*(z.1^2 + z.2.1^2 + z.2.2^2) + t)*e

theorem fixed (t : F) (z : Point) : assemble (reduced t z,t) = row t z := by
  have e := reconstruct (param t z)
  rw [trace] at e
  refine e.trans ?_
  ext y
  simp [row,lifted,flat,param,shift,q]
  ring

theorem normalized (t : F) (z : Point) : reduced t z 0 = 1 := rfl

#print axioms injective
#print axioms fixed
end Bias
