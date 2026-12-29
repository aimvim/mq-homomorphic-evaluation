import Mathlib.LinearAlgebra.AffineSpace.Dimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open Module AffineSubspace

/-! Exact affine-state propagation. All public labels are coordinates
of a single ambient vector. Unused wires may be padded with zeros. -/
set_option autoImplicit false
noncomputable section
namespace Stages

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
abbrev Space (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  AffineSubspace K V
def size (A : Space K V) : ℕ := finrank K A.direction

def reach {k : ℕ} (D : (Fin k → K) →ᵃ[K] V) : Space K V :=
  AffineSubspace.map D ⊤

theorem reach_mem {k : ℕ} (D : (Fin k → K) →ᵃ[K] V) (x : V) :
    x ∈ reach D ↔ ∃ z, D z = x := by
  simp [reach, AffineSubspace.mem_map]

theorem reach_small {k : ℕ} (D : (Fin k → K) →ᵃ[K] V) : size (reach D) ≤ k := by
  rw [size,reach,map_direction,direction_top,Submodule.map_top]
  simpa [Module.finrank_pi] using LinearMap.finrank_range_le D.linear

theorem size_le [FiniteDimensional K V] {A B : Space K V} (h : A ≤ B) :
    size A ≤ size B := Submodule.finrank_mono (direction_le h)

/-- A basis of the direction subspace gives an optimal decoder. -/
theorem realize [FiniteDimensional K V] (A : Space K V) (hne : (A : Set V).Nonempty) :
    ∃ D : (Fin (size A) → K) →ᵃ[K] V, reach D = A := by
  obtain ⟨a,ha⟩ := hne
  let B := (Module.finBasis K A.direction).equivFun
  let L : (Fin (size A) → K) →ₗ[K] V := A.direction.subtype.comp B.symm.toLinearMap
  let D : (Fin (size A) → K) →ᵃ[K] V :=
    AffineMap.mk' (fun x => L x + a) L 0 (by intro x; simp)
  refine ⟨D,?_⟩
  ext x
  rw [reach_mem]
  constructor
  · rintro ⟨z,rfl⟩
    exact vadd_mem_of_mem_direction (B.symm z).property ha
  · intro hx
    let u : A.direction := ⟨x-a, vsub_mem_direction hx ha⟩
    refine ⟨B u,?_⟩
    change (B.symm (B u)).val + a = x
    rw [B.symm_apply_apply]
    exact sub_add_cancel x a

def close (A : Space K V) (g : V → V) := affineSpan K (g '' (A : Set V))

theorem close_mono {A B : Space K V} (g : V → V) (h : A ≤ B) :
    close A g ≤ close B g := affineSpan_mono K (Set.image_mono h)

theorem close_le {A B : Space K V} {g : V → V} :
    close A g ≤ B ↔ ∀ x ∈ A, g x ∈ B := by
  rw [close,affineSpan_le,Set.image_subset_iff]
  rfl

theorem close_point {A : Space K V} (g : V → V) {a : V} (ha : a ∈ A) :
    g a ∈ close A g := subset_affineSpan K _ ⟨a,ha,rfl⟩

variable (A₀ : Space K V) (g : ℕ → V → V)

def canonical : ℕ → Space K V
  | 0 => A₀
  | i+1 => close (canonical i) (g i)

def feasible (B : ℕ → Space K V) : Prop :=
  A₀ ≤ B 0 ∧ ∀ i, ∀ x ∈ B i, g i x ∈ B (i+1)

theorem below {B : ℕ → Space K V} (h : feasible A₀ g B) (i : ℕ) :
    canonical A₀ g i ≤ B i := by
  induction i with
  | zero => exact h.1
  | succ i ih =>
    rw [canonical]
    exact (close_mono (g i) ih).trans (close_le.mpr (h.2 i))

theorem nonempty (h : (A₀ : Set V).Nonempty) (i : ℕ) :
    ((canonical A₀ g i) : Set V).Nonempty := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨g i x,close_point _ hx⟩

def works (w : ℕ → ℕ) :=
  ∃ D : (i : ℕ) → (Fin (w i) → K) →ᵃ[K] V,
       feasible A₀ g (fun i => reach (D i))

/-- One sequence of decoders minimizes every stage simultaneously. -/
theorem optimum [FiniteDimensional K V] (hne : (A₀ : Set V).Nonempty) :
    IsLeast {w : ℕ → ℕ | works A₀ g w} (fun i => size (canonical A₀ g i)) := by
  constructor
  · choose D eq using fun i => realize (canonical A₀ g i) (nonempty A₀ g hne i)
    refine ⟨D,?_⟩
    simp only [eq]
    exact ⟨le_refl _,fun i _ h => close_point (g i) h⟩
  · rintro w ⟨D,h⟩ i
    exact (size_le (below A₀ g h i)).trans (reach_small (D i))

/-- If a new state is chosen without enforcing all affine combinations,
it need only contain actual images. Their hull can be smaller later. -/
theorem omit_boundary (A : Space K V) (g h : V → V) :
    close A (h ∘ g) ≤ close (close A g) h := by
  rw [close_le]
  exact fun _ hx => close_point h (close_point g hx)

theorem coordinates {k : ℕ} {U : Type} (D : (Fin k → K) →ᵃ[K] V)
    (x : U → V) (hx : ∀ u, x u ∈ reach D) :
    ∃ phi : U → Fin k → K, ∀ u, D (phi u) = x u := by
  exact Classical.axiomOfChoice (fun u => (reach_mem D (x u)).mp (hx u))

#print axioms realize
#print axioms below
#print axioms optimum
#print axioms omit_boundary
#print axioms coordinates
end Stages
