import Stages

/-! Local correctness against all polynomial keys implies correctness
on the entire formal input space for quadratic transitions with a
surjective linear part in the mask. -/
set_option autoImplicit false
noncomputable section
namespace QuadraticImage
open Module AffineSubspace

variable {K U V S : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup S] [Module K S]

def curve (t : K) (v a b c d : V) :=
  v + t • a + (t^2) • b + (t^3) • c + (t^4) • d

theorem lowTerms [NeZero (12 : K)] [NeZero (24 : K)]
    (A : AffineSubspace K V) (v a b c d : V)
    (h : ∀ t : K, curve t v a b c d ∈ A) :
    a ∈ A.direction ∧ b ∈ A.direction := by
  have hv : v ∈ A := by simpa [curve] using h 0
  let p := fun t : K => curve t v a b c d
  have diff (x y : K) : p x - p y ∈ A.direction :=
    vsub_mem_direction (h x) (h y)
  have even (x : K) : (p x - v) + (p (-x) - v) ∈ A.direction :=
    A.direction.add_mem (vsub_mem_direction (h x) hv) (vsub_mem_direction (h (-x)) hv)
  have s : (12 : K) • a = (8 : K) • (p 1 - p (-1)) - (p 2 - p (-2)) := by
    simp only [p,curve]
    module
  have w : (24 : K) • b =
      (16 : K) • ((p 1 - v) + (p (-1) - v)) - ((p 2 - v) + (p (-2) - v)) := by
    simp only [p,curve]
    module
  have m : (12 : K) • a ∈ A.direction := by
    rw [s]
    exact A.direction.sub_mem (A.direction.smul_mem _ (diff _ _)) (diff _ _)
  have n : (24 : K) • b ∈ A.direction := by
    rw [w]
    exact A.direction.sub_mem (A.direction.smul_mem _ (even _)) (even _)
  constructor
  · simpa only [inv_smul_smul₀ (NeZero.ne (12 : K))]
      using A.direction.smul_mem (12 : K)⁻¹ m
  · simpa only [inv_smul_smul₀ (NeZero.ne (24 : K))]
      using A.direction.smul_mem (24 : K)⁻¹ n

/-- A line restriction of an affine-quadratic map. Only the displayed
scaling identity for the homogeneous term is needed. -/
theorem complete [NeZero (12 : K)] [NeZero (24 : K)]
    (A : AffineSubspace K V) (f : U → V) (c : V)
    (ell : U →ₗ[K] V) (B : U →ₗ[K] U →ₗ[K] V)
    (hf : ∀ x, f x = c + ell x + B x x)
    (L : S →ₗ[K] U) (sur : Function.Surjective L)
    (Q : S → U) (hq : ∀ (t : K) (s : S), Q (t • s) = (t^2) • Q s)
    (h : ∀ s, f (L s + Q s) ∈ A) :
    ∀ u, f u ∈ A := by
  have q0 : Q 0 = 0 := by simpa using hq 0 0
  have hc : c ∈ A := by simpa [q0,hf] using h 0
  have low (s : S) : ell (L s) ∈ A.direction ∧
      ell (Q s) + B (L s) (L s) ∈ A.direction := by
    apply lowTerms A c _ _ (B (L s) (Q s) + B (Q s) (L s)) (B (Q s) (Q s))
    intro t
    have e : curve t c (ell (L s)) (ell (Q s) + B (L s) (L s))
        (B (L s) (Q s) + B (Q s) (L s)) (B (Q s) (Q s)) =
        f (L (t • s) + Q (t • s)) := by
      rw [hf,hq,map_smul]
      simp only [curve,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
      module
    rw [e]
    exact h _
  have el (u : U) : ell u ∈ A.direction := by
    obtain ⟨s,rfl⟩ := sur u
    exact (low s).1
  intro u
  obtain ⟨s,rfl⟩ := sur u
  have z := A.direction.sub_mem (low s).2 (el (Q s))
  rw [add_sub_cancel_left] at z
  rw [hf,add_assoc,add_comm]
  exact vadd_mem_of_mem_direction (A.direction.add_mem (low s).1 z) hc

theorem sameHull [NeZero (12 : K)] [NeZero (24 : K)]
    (f : U → V) (c : V) (ell : U →ₗ[K] V) (B : U →ₗ[K] U →ₗ[K] V)
    (hf : ∀ x, f x = c + ell x + B x x)
    (L : S →ₗ[K] U) (sur : Function.Surjective L)
    (Q : S → U) (hq : ∀ (t : K) (s : S), Q (t • s) = (t^2) • Q s) :
    affineSpan K (Set.range (fun s => f (L s + Q s))) =
      affineSpan K (Set.range f) := by
  apply le_antisymm
  · apply affineSpan_mono
    rintro _ ⟨s,rfl⟩
    exact ⟨_,rfl⟩
  · apply affineSpan_le.mpr
    rintro _ ⟨x,rfl⟩
    apply complete _ f c ell B hf L sur Q hq _ x
    intro s
    exact subset_affineSpan K _ ⟨s,rfl⟩

#print axioms lowTerms
#print axioms complete
#print axioms sameHull
end QuadraticImage
