import Stages
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The middle coefficient operator of a squared translate, divided by two.
J is a supplied inverse of H. The kernel calculation holds on all matrices
and restricts to symmetric matrices when H and J are symmetric. -/
set_option autoImplicit false
noncomputable section
namespace Defect
open Matrix Module
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
abbrev Sq (I K : Type) := Matrix I I K

def middle (H : Sq I K) : Sq I K →ₗ[K] Sq I K where
  toFun Z := (H * Z).trace • H + (2:K) • (H * Z * H)
  map_add' U V := by
    simp only [Matrix.mul_add,Matrix.add_mul,trace_add,add_smul,smul_add]
    abel
  map_smul' b Z := by
    simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      smul_eq_mul,mul_smul,smul_add]
    rw [smul_comm (2:K) b]

variable {H J : Sq I K} (hj : H * J = 1) (jh : J * H = 1)

include hj jh in
theorem kernel (two : (2:K) ≠ 0) (Z : Sq I K) :
    Z ∈ (middle H).ker ↔ ∃ a : K, Z = a • J ∧ a * ((Fintype.card I : K) + 2) = 0 := by
  rw [LinearMap.mem_ker]
  change (H*Z).trace • H + (2:K) • (H*Z*H) = 0 ↔ _
  constructor
  · intro e
    have back := congrArg (fun X => J * X * J) e
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,jh,Matrix.one_mul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,jh,Matrix.one_mul,Matrix.mul_assoc,hj,Matrix.mul_one,
      Matrix.mul_zero,Matrix.zero_mul] at back
    have scaled : (2:K) • Z = -(H * Z).trace • J := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans back)
    let a := (2:K)⁻¹ * (-(H*Z).trace)
    have rep : Z = a • J := by
      dsimp only [a]
      rw [mul_smul,← scaled,inv_smul_smul₀ two]
    refine ⟨a,rep,?_⟩
    have t : (2:K) * a = -(H*Z).trace := by
      dsimp only [a]
      rw [← mul_assoc,mul_inv_cancel₀ two,one_mul]
    conv_rhs at t =>
      rw [rep,Matrix.mul_smul,hj,trace_smul,trace_one,smul_eq_mul]
    linear_combination t
  · rintro ⟨a,rfl,h⟩
    rw [Matrix.mul_smul,hj,Matrix.smul_mul,Matrix.one_mul,trace_smul,
        trace_one,smul_eq_mul,smul_smul,← add_smul]
    rw [show a * ↑(Fintype.card I) + 2*a = 0 by linear_combination h,zero_smul]

include hj jh in
theorem exceptional (two : (2:K) ≠ 0) (zero : (Fintype.card I : K) + 2 = 0) :
    (middle H).ker = Submodule.span K {J} := by
  ext Z
  simp [kernel hj jh two,zero,Submodule.mem_span_singleton,eq_comm]

include hj jh in
theorem ordinary (two : (2:K) ≠ 0) (nz : (Fintype.card I : K) + 2 ≠ 0) :
    (middle H).ker = ⊥ := by
  ext Z
  simp [kernel hj jh two,mul_eq_zero,nz]

#print axioms kernel
#print axioms exceptional
#print axioms ordinary
end Defect
