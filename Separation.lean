import Minors

/-! A concrete width separation for any product tree. No numerical rank
oracle or handwritten claim of linear independence enters these theorems. -/
set_option autoImplicit false
noncomputable section
namespace Tables
open Products

theorem direct_rank : Products.rank (Set.range direct) = 13 :=
  Nat.le_antisymm (upper direct coeff13 basis13 reduced_formula)
    (lower direct inputs13 labels13 inverse13 witness13)

theorem lifted_rank : Products.rank (Set.range lifted) = 14 :=
  Nat.le_antisymm (upper lifted coefficients basis14 full_formula)
    (lower lifted inputs14 labels14 inverse14 witness14)

def top : (Point → F) →ₗ[F] F where
  toFun f := -(f 0 + f (1,0,0) + f (-1,0,0) + f (2,0,0) + f (-2,0,0))
  map_add' f g := by simp; ring
  map_smul' a f := by simp; ring

theorem top_lifted (a : Param) : top (lifted a) = 1 := by
  have h : (5 : F) = 0 := by decide
  simp [top,lifted,flat,q]
  linear_combination -(7+2*a.1^2+4*a.2.2.2+a.2.2.2^2)*h

theorem top_direct (z : Point) : top (direct z) = 1 := by
  have e : direct z = lifted (coords z) := by
    funext y
    rw [direct,expansion,lifted]
  rw [e,top_lifted]

def square (f : Point → F) (y : Point) := f y ^ 2
theorem after_cut : square '' (affineSpan F (Set.range shift) : Set (Point → F)) =
    Set.range lifted := by
  rw [hull_eq,← Set.range_comp]
  rfl

theorem no_cut : square '' Set.range shift = Set.range direct := by
  rw [← Set.range_comp]
  rfl

def tight : Block F where
  label := Point
  finite := inferInstance
  rows := Set.range direct
  ne := ⟨_,0,rfl⟩
  norm := ⟨top,by rintro _ ⟨z,rfl⟩; exact top_direct z⟩

def reset : Block F where
  label := Point
  finite := inferInstance
  rows := Set.range lifted
  ne := ⟨_,0,rfl⟩
  norm := ⟨top,by rintro _ ⟨a,rfl⟩; exact top_lifted a⟩

theorem power_gap (t : Block.Tree) :
    (tight.compose t).cost + 1 = 13 ^ t.leaves ∧
    (reset.compose t).cost + 1 = 14 ^ t.leaves := by
  have d : tight.dim = 13 := direct_rank
  have e : reset.dim = 14 := lifted_rank
  rw [Block.exactTree,Block.exactTree,d,e]
  exact ⟨rfl,rfl⟩

theorem single_gap :
    Stages.size (affineSpan F (square '' Set.range shift)) = 12 ∧
    Stages.size (affineSpan F (square '' (affineSpan F (Set.range shift) :
      Set (Point → F)))) = 13 := by
  rw [no_cut,after_cut]
  have h : Stages.size (affineSpan F (Set.range direct)) + 1 = 13 :=
    tight.oneLess.trans direct_rank
  have w : Stages.size (affineSpan F (Set.range lifted)) + 1 = 14 :=
    reset.oneLess.trans lifted_rank
  omega

#print axioms direct_rank
#print axioms lifted_rank
#print axioms after_cut
#print axioms single_gap
#print axioms power_gap
end Tables
