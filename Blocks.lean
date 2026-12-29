import Products
/-! Multiplication across disjoint labels with optional affine closure. -/
set_option autoImplicit false
noncomputable section
namespace Products
open Module Submodule
variable {K X : Type} [Field K]

theorem closeSpan (S : Set (X → K)) :
    span K (affineSpan K S : Set (X → K)) = span K S := by
  apply le_antisymm
  · have h : affineSpan K S ≤ (span K S).toAffineSubspace :=
      affineSpan_le.mpr (fun _ hx => Submodule.mem_toAffineSubspace.mpr (subset_span hx))
    exact span_le.mpr fun _ hx => Submodule.mem_toAffineSubspace.mp (h hx)
  · exact span_mono (subset_affineSpan K S)

theorem closeNormal {S : Set (X → K)} (h : normal S) :
    normal ((affineSpan K S) : Set (X → K)) := by
  obtain ⟨l,hl⟩ := h
  let T : AffineSubspace K (X → K) :=
    (AffineSubspace.mk' (1 : K) (⊥ : Submodule K K)).comap l.toAffineMap
  have t (x : X → K) : x ∈ T ↔ l x = 1 := by
    simp [T,AffineSubspace.mem_comap,AffineSubspace.mem_mk',vsub_eq_sub,sub_eq_zero]
  have u : affineSpan K S ≤ T := affineSpan_le.mpr fun x hx => (t x).mpr (hl x hx)
  exact ⟨l, fun x hx => (t x).mp (u hx)⟩

structure Block (K : Type) [Field K] where
  label : Type
  finite : Finite label
  rows : Set (label → K)
  ne : rows.Nonempty
  norm : normal rows

attribute [instance] Block.finite
namespace Block

def dim (b : Block K) := rank b.rows
def cost (b : Block K) := Stages.size (affineSpan K b.rows)

theorem oneLess (b : Block K) : b.cost + 1 = b.dim := width b.ne b.norm

def close (b : Block K) : Block K where
  label := b.label
  finite := b.finite
  rows := affineSpan K b.rows
  ne := b.ne.mono (subset_affineSpan K _)
  norm := closeNormal b.norm

theorem dimClose (b : Block K) : b.close.dim = b.dim := by
  change finrank K (span K (affineSpan K b.rows : Set (b.label → K))) = _
  rw [closeSpan]
  rfl

def merge (a b : Block K) : Block K where
  label := a.label × b.label
  finite := inferInstance
  rows := boxes a.rows b.rows
  ne := by
    obtain ⟨u,hu⟩ := a.ne
    obtain ⟨v,hv⟩ := b.ne
    exact ⟨_,u,hu,v,hv,rfl⟩
  norm := normProd a.norm b.norm

theorem dimMerge (a b : Block K) : (a.merge b).dim = a.dim * b.dim :=
  tensorRank a.rows b.rows

inductive Tree
  | leaf
  | fork (l r : Tree)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

def compose (b : Block K) : Tree → Block K
  | .leaf => b.close
  | .fork l r => ((compose b l).merge (compose b r)).close

theorem exactTree (b : Block K) (t : Tree) :
    (b.compose t).cost + 1 = b.dim ^ t.leaves := by
  rw [oneLess]
  induction t with
  | leaf => simp [compose,Tree.leaves,dimClose]
  | fork l r hl hr => rw [compose,dimClose,dimMerge,hl,hr,Tree.leaves,pow_add]

#print axioms dimMerge
#print axioms dimClose
#print axioms exactTree
end Block
end Products
