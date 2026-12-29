import Blocks
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-! Concrete function spaces over the five-element field. -/
set_option autoImplicit false
noncomputable section
namespace Tables
open Module Submodule Products
instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev Point := F × F × F
abbrev Param := F × F × F × F

def q (x : Point) : F := x.1^2 + x.2.1^2 + x.2.2^2
def shift (z y : Point) := q (y - z)
def flat (a : Param) (y : Point) :=
  q y + a.1 * y.1 + a.2.1 * y.2.1 + a.2.2.1 * y.2.2 + a.2.2.2

def direct (z y : Point) := (shift z y)^2
def lifted (a : Param) (y : Point) := (flat a y)^2
def coords (z : Point) : Param := (-2*z.1, -2*z.2.1, -2*z.2.2, q z)

theorem expansion (z : Point) : shift z = flat (coords z) := by
  funext y
  simp [shift,flat,q,coords]
  ring

def mulPart : Param →ₗ[F] (Point → F) where
  toFun a := fun y => a.1*y.1 + a.2.1*y.2.1 + a.2.2.1*y.2.2 + a.2.2.2
  map_add' a b := by ext y; simp; ring
  map_smul' c a := by ext y; simp; ring

def translate : Param →ᵃ[F] (Point → F) :=
  AffineMap.mk' flat mulPart 0 (by intro a; ext y; simp [flat,mulPart]; ring)

theorem shift_zero : shift 0 = q := by funext y; simp [shift]

def e₁ : Point := (1,0,0)
def e₂ : Point := (0,1,0)
def e₃ : Point := (0,0,1)

theorem hull_eq :
    (affineSpan F (Set.range shift) : Set (Point → F)) = Set.range flat := by
  let A := affineSpan F (Set.range shift)
  apply Set.Subset.antisymm
  · have leq : A ≤ AffineSubspace.map translate ⊤ := by
      apply affineSpan_le.mpr
      rintro _ ⟨z,rfl⟩
      exact AffineSubspace.mem_map.mpr ⟨coords z,by simp,(expansion z).symm⟩
    intro x hx
    obtain ⟨w,_,eq⟩ := AffineSubspace.mem_map.mp (leq hx)
    exact ⟨w,eq⟩
  · rintro _ ⟨a,rfl⟩
    have hh (z : Point) : shift z ∈ A := subset_affineSpan F _ ⟨z,rfl⟩
    have h0 : q ∈ A := shift_zero ▸ hh 0
    have pair (z w : Point) : shift z - shift w ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (hh z) (hh w)
    have unit : (fun _ : Point => (1 : F)) ∈ A.direction := by
      have v : (fun _ : Point => (1 : F)) =
          (2 : F)⁻¹ • ((shift e₁ - shift 0) + (shift (-e₁) - shift 0)) := by
        ext y
        simp [shift,q,e₁]
        have t : (2 : F) ≠ 0 := by decide
        field_simp
        ring
      rw [v]
      exact A.direction.smul_mem _ (A.direction.add_mem (pair _ _) (pair _ _))
    have terms (z : Point) : (4 : F)⁻¹ • (shift (-z) - shift z) ∈ A.direction :=
      A.direction.smul_mem _ (pair _ _)
    have v : flat a =
        (a.1 • ((4 : F)⁻¹ • (shift (-e₁) - shift e₁)) +
        a.2.1 • ((4 : F)⁻¹ • (shift (-e₂) - shift e₂)) +
        a.2.2.1 • ((4 : F)⁻¹ • (shift (-e₃) - shift e₃)) +
        a.2.2.2 • (fun _ : Point => (1 : F))) + q := by
      ext y
      simp [flat,shift,q,e₁,e₂,e₃]
      have t : (4 : F) ≠ 0 := by decide
      field_simp
      ring
    rw [v]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (A.direction.add_mem (A.direction.add_mem (A.direction.add_mem
        (A.direction.smul_mem _ (terms _)) (A.direction.smul_mem _ (terms _)))
        (A.direction.smul_mem _ (terms _))) (A.direction.smul_mem _ unit)) h0

def basis14 (y : Point) : Fin 14 → F :=
  ![q y ^ 2, q y*y.1, q y*y.2.1, q y*y.2.2,
    y.1^2, y.2.1^2, y.2.2^2, y.1*y.2.1, y.1*y.2.2, y.2.1*y.2.2,
    y.1, y.2.1, y.2.2, 1]

def coefficients (a : Param) : Fin 14 → F :=
  let u := a.1
  let v := a.2.1
  let w := a.2.2.1
  let c := a.2.2.2
  ![1, 2*u, 2*v, 2*w, 2*c+u^2, 2*c+v^2, 2*c+w^2,
     2*u*v, 2*u*w, 2*v*w, 2*c*u, 2*c*v, 2*c*w, c^2]

def basis13 (y : Point) : Fin 13 → F :=
  ![q y ^ 2, q y*y.1, q y*y.2.1, q y*y.2.2, y.1^2-y.2.2^2, y.2.1^2-y.2.2^2,
    y.1*y.2.1, y.1*y.2.2, y.2.1*y.2.2, y.1, y.2.1, y.2.2, 1]

def coeff13 (z : Point) : Fin 13 → F :=
  let c := coefficients (coords z)
  ![c 0,c 1,c 2,c 3,c 4,c 5,c 7,c 8,c 9,c 10,c 11,c 12,c 13]

theorem trace_zero (z : Point) :
    coefficients (coords z) 4 + coefficients (coords z) 5 + coefficients (coords z) 6 = 0 := by
  have h : (5 : F) = 0 := by decide
  simp [coefficients,coords,q]
  linear_combination 2*(z.1^2+z.2.1^2+z.2.2^2)*h

set_option maxHeartbeats 1500000 in
theorem full_formula (a : Param) (y : Point) :
    lifted a y = ∑ i, coefficients a i * basis14 y i := by
  simp [Fin.sum_univ_succ,coefficients,basis14,lifted,flat,q]
  ring

set_option maxHeartbeats 1500000 in
theorem reduced_formula (z y : Point) :
    direct z y = ∑ i, coeff13 z i * basis13 y i := by
  have h := trace_zero z
  change shift z y ^ 2 = _
  rw [expansion]
  change lifted (coords z) y = _
  rw [full_formula]
  simp [Fin.sum_univ_succ,coeff13,basis13,basis14]
  linear_combination y.2.2^2 * h

variable {I : Type}
theorem upper {n : ℕ} (f : I → Point → F) (c : I → Fin n → F) (b : Point → Fin n → F)
    (h : ∀ z y, f z y = ∑ i, c z i * b y i) :
    Products.rank (Set.range f) ≤ n := by
  let e := fun i y => b y i
  have sub : span F (Set.range f) ≤ span F (Set.range e) := by
    apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    rw [SetLike.mem_coe,mem_span_range_iff_exists_fun]
    refine ⟨c z,?_⟩
    ext x
    simpa [e,Finset.sum_apply] using (h z x).symm
  refine (Submodule.finrank_mono sub).trans ?_
  simpa only [Fintype.card_fin,Set.finrank] using finrank_range_le_card (R := F) e

theorem lower [Finite I] {n : ℕ} (f : I → Point → F)
    (xs : Fin n → I) (ys : Fin n → Point)
    (inv : Matrix (Fin n) (Fin n) F)
    (ok : Matrix.of (fun i j => f (xs i) (ys j)) * inv = 1) :
    n ≤ Products.rank (Set.range f) := by
  let A := Matrix.of f
  have h : (A.submatrix xs ys * inv).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_submatrix_le A xs ys)
  change A.submatrix xs ys * inv = 1 at ok
  rw [ok,Matrix.rank_one,Fintype.card_fin,← Matrix.finrank_span_range_row] at h
  exact h

#print axioms hull_eq
#print axioms reduced_formula
#print axioms full_formula
#print axioms lower
end Tables
