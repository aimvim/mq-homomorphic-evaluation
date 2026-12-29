import Separation
/-! Minimum first-stage costs and a quadratic decoder that preserves
the range of the translated norm on every old-key input. -/
set_option autoImplicit false
noncomputable section
namespace Tables
open Module

theorem flat_injective : Function.Injective flat := by
  intro a b h
  have zv := congrFun h 0
  have x := congrFun h e₁
  have y := congrFun h e₂
  have z := congrFun h e₃
  simp [flat,e₁,e₂,e₃] at zv x y z
  exact Prod.ext (by grind) (Prod.ext (by grind) (Prod.ext (by grind) (by grind)))

theorem shift_injective : Function.Injective shift := by
  intro z w h
  rw [expansion,expansion] at h
  have e := flat_injective h
  have nz : (2 : F) ≠ 0 := by decide
  simp [coords] at e
  exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))

theorem four :
    Stages.size (affineSpan F (Set.range shift)) = 4 := by
  have he : affineSpan F (Set.range shift) = AffineSubspace.map translate ⊤ := by
    apply AffineSubspace.coe_injective
    rw [hull_eq]
    ext x
    rw [SetLike.mem_coe,AffineSubspace.mem_map]
    simp [translate]
  have inj : Function.Injective mulPart := by
    intro a b h
    apply flat_injective
    ext y
    have hv := congrFun h y
    simp [mulPart] at hv
    simp [flat]
    linear_combination hv
  rw [he,Stages.size,AffineSubspace.map_direction,AffineSubspace.direction_top,
    Submodule.map_top]
  change finrank F mulPart.range = 4
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Param,Module.finrank_prod,Module.finrank_self]

theorem three_per_block {k m : ℕ} (code : (Fin m → Point) → (Fin k → F))
    (dec : (Fin k → F) → Fin m → Point → F)
    (ok : ∀ z i, dec (code z) i = shift (z i)) : 3*m ≤ k := by
  have inj : Function.Injective code := by
    intro z w e
    funext i
    apply shift_injective
    rw [← ok,← ok,e]
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,Point,F,Fintype.card_prod,ZMod.card] at bound
  change ((5:ℕ)^3)^m ≤ 5^k at bound
  rw [← pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp bound

def bridge (v r : Point) := shift (v-r)

theorem bridge_eval (z r : Point) : bridge (z+r) r = shift z := by simp [bridge]

theorem bridge_image (v : Point) : Set.range (bridge v) = Set.range shift := by
  ext f
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨v-r,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨v-z,by simp [bridge]⟩

theorem bridge_next (v : Point) :
    Stages.size (affineSpan F (square '' Set.range (bridge v))) = 12 := by
  rw [bridge_image]
  exact single_gap.1

theorem bridge_quadratic (v r y : Point) :
    bridge v r y =
      (y.1 - v.1 + r.1)^2 + (y.2.1 - v.2.1 + r.2.1)^2 +
      (y.2.2 - v.2.2 + r.2.2)^2 := by
  simp [bridge,shift,q]
  ring

/-! A nonlinear permutation that preserves the quadratic form
2*(u*v+w*x)+t^2. It is only used for an independent uniform pad. -/
section Shear
variable {K : Type} [Field K]
abbrev Vec5 (K : Type) := K × K × K × K × K

def shear (a : K) (s : Vec5 K) : Vec5 K :=
  let (u,w,v,x,t) := s
  (u,w,v+a*t*w,x-a*t*u,t)
def quad5 (s : Vec5 K) :=
  let (u,w,v,x,t) := s
  2*(u*v+w*x)+t^2

theorem shear_inverse (a : K) (s : Vec5 K) :
    shear (-a) (shear a s) = s := by
  rcases s with ⟨u,w,v,x,t⟩
  simp [shear]

def shearPerm (a : K) : Equiv.Perm (Vec5 K) where
  toFun := shear a
  invFun := shear (-a)
  left_inv := shear_inverse a
  right_inv := by intro s; simpa using shear_inverse (-a) s

theorem preserves (a : K) (s : Vec5 K) : quad5 (shear a s) = quad5 s := by
  rcases s with ⟨u,w,v,x,t⟩
  dsimp only [shear,quad5]
  ring

theorem shifted_shear (a : K) (r u w v x t : K) (c : Vec5 K) :
    quad5 (c + shear a (u,w,v,x,t)) + r =
      quad5 c + quad5 (u,w,v,x,t) + r +
      2 * (c.1*(v+a*t*w)+c.2.2.1*u+c.2.1*(x-a*t*u)+c.2.2.2.1*w+c.2.2.2.2*t) := by
  rcases c with ⟨i,j,k,l,m⟩
  simp [quad5,shear]
  ring
end Shear

#print axioms four
#print axioms three_per_block
#print axioms bridge_next
#print axioms bridge_quadratic
#print axioms shearPerm
#print axioms shifted_shear
end Tables
