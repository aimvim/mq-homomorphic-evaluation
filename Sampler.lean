import QuadraticImage

/-! A quadratic image has the same affine hull on a small test set.
The test set contains zero, a spanning list, its negatives and pair sums. -/
set_option autoImplicit false
noncomputable section
namespace Sampler
open Module Submodule
variable {K U V I : Type} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

def points (e : I → U) : Set U :=
  {x | x = 0 ∨ (∃ i, x = e i) ∨ (∃ i, x = -e i) ∨ (∃ i j, i ≠ j ∧ x = e i + e j)}

theorem testing [NeZero (2 : K)] (e : I → U) (gen : span K (Set.range e) = ⊤)
    (c : V) (l : U →ₗ[K] V) (B : U →ₗ[K] U →ₗ[K] V)
    (f : U → V) (decomp : ∀ x, f x = c + l x + B x x)
    (A : AffineSubspace K V) (h : ∀ x ∈ points e, f x ∈ A) : ∀ u, f u ∈ A := by
  have hc : c ∈ A := by simpa [decomp] using h 0 (.inl rfl)
  have base (i : I) : f (e i) ∈ A := h _ (.inr (.inl ⟨i,rfl⟩))
  have neg (i : I) : f (-e i) ∈ A := h _ (.inr (.inr (.inl ⟨i,rfl⟩)))
  have diff {x y : V} (hx : x ∈ A) (hy : y ∈ A) : x-y ∈ A.direction :=
    AffineSubspace.vsub_mem_direction hx hy
  have twice (v : V) (hv : (2 : K) • v ∈ A.direction) : v ∈ A.direction := by
    simpa only [inv_smul_smul₀ (NeZero.ne (2 : K))] using
      A.direction.smul_mem (2 : K)⁻¹ hv
  have he (i : I) : l (e i) ∈ A.direction := by
    apply twice
    have eq : (2 : K) • l (e i) = f (e i)-f (-e i) := by
      simp only [decomp,map_neg,LinearMap.neg_apply]
      module
    rw [eq]
    exact diff (base i) (neg i)
  have linear (x : U) : l x ∈ A.direction := by
    have inc : span K (Set.range e) ≤ A.direction.comap l := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact he i
    exact inc (by rw [gen]; exact mem_top)
  have pair (i j : I) : B (e i) (e j) + B (e j) (e i) ∈ A.direction := by
    by_cases s : i = j
    · subst j
      have eq : B (e i) (e i) = f (e i)-c-l (e i) := by rw [decomp]; abel
      rw [eq]
      have h₁ := A.direction.sub_mem (diff (base i) hc) (he i)
      exact A.direction.add_mem h₁ h₁
    · have t := h _ (.inr (.inr (.inr ⟨i,j,s,rfl⟩)))
      have eq : B (e i) (e j) + B (e j) (e i) =
          (f (e i+e j)-f (e i)) - (f (e j)-c) := by
        simp only [decomp,map_add,LinearMap.add_apply]
        abel
      rw [eq]
      exact A.direction.sub_mem (diff t (base i)) (diff (base j) hc)
  have bil (x y : U) : B x y + B y x ∈ A.direction := by
    have hx : x ∈ span K (Set.range e) := by rw [gen]; exact mem_top
    have hy : y ∈ span K (Set.range e) := by rw [gen]; exact mem_top
    induction hx,hy using span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      exact pair _ _
    | zero_left y _ => simp
    | zero_right x _ => simp
    | add_left x y z _ _ _ hx hy =>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm]
      exact A.direction.add_mem hx hy
    | add_right x y z _ _ _ hy hz =>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm]
      exact A.direction.add_mem hy hz
    | smul_left t x y _ _ hxy =>
      simp only [map_smul,LinearMap.smul_apply,← smul_add]
      exact A.direction.smul_mem _ hxy
    | smul_right t x y _ _ hxy =>
      simp only [map_smul,LinearMap.smul_apply,← smul_add]
      exact A.direction.smul_mem _ hxy
  intro u
  have quad := twice (B u u) (by rw [two_smul]; exact bil u u)
  rw [decomp,add_assoc,add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (A.direction.add_mem (linear u) quad) hc

theorem image_hull [NeZero (2 : K)] (e : I → U) (gen : span K (Set.range e) = ⊤)
    (c : V) (l : U →ₗ[K] V) (B : U →ₗ[K] U →ₗ[K] V)
    (f : U → V) (decomp : ∀ x, f x = c + l x + B x x) :
    affineSpan K (f '' points e) = affineSpan K (Set.range f) := by
  apply le_antisymm
  · apply affineSpan_mono
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  · apply affineSpan_le.mpr
    rintro _ ⟨u,rfl⟩
    exact testing e gen c l B f decomp (affineSpan K (f '' points e))
      (fun x hx => subset_affineSpan K (f '' points e) ⟨x,hx,rfl⟩) u

#print axioms image_hull
end Sampler
