import BiasMinors

/-! The joint affine hull at the leaves, in one shared chart. -/
set_option autoImplicit false
noncomputable section
namespace Bias
open Tables Module Submodule

theorem covers (t : F) : span F (Set.range (reduced t)) = ⊤ := by
  obtain ⟨N,hn⟩ := all_bias t
  let A := Matrix.of (fun i => reduced t (sample i))
  have le : 13 ≤ A.rank := by
    have h := Matrix.rank_mul_le_left A N
    change A * N = 1 at hn
    rwa [hn,Matrix.rank_one,Fintype.card_fin] at h
  have incl : span F (Set.range A.row) ≤ span F (Set.range (reduced t)) :=
    span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨sample i,rfl⟩)
  apply eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [Module.finrank_pi,Fintype.card_fin]
  apply le.trans
  rw [← Matrix.finrank_span_range_row]
  exact Submodule.finrank_mono incl

theorem slice (t : F) :
    (affineSpan F (Set.range (reduced t)) : Set (Fin 13 → F)) =
    Shared.normalized F 0 := by
  refine Shared.one_slice (covers t) (Set.range_nonempty _) 0 ?_
  rintro _ ⟨z,rfl⟩
  exact normalized t z

abbrev Label (I : Type) := Bool ⊕ I × Fin 12
variable {I : Type}
def pack (t : F) (z : I → Point) : Label I → F
  | .inl false => 1
  | .inl true => t
  | .inr (i,j) => reduced t (z i) j.succ

def leaves (I : Type) : Set (Label I → F) := {v | ∃ t z, pack t z = v}

theorem coordinate [DecidableEq I] (i : I) (j : Fin 12) :
    (fun x : Label I => if x = Sum.inr (i,j) then (1:F) else 0) ∈
    span F (leaves I) := by
  classical
  let L : (Fin 13 → F) →ₗ[F] (Label I → F) :=
    { toFun := fun v x => match x with
        | .inl false => v 0
        | .inl true => 0
        | .inr (k,l) => if k = i then v l.succ else v 0 * reduced 0 0 l.succ
      map_add' := by
        intro u v
        ext x
        rcases x with ((_ | _) | ⟨k,l⟩)
        all_goals simp [add_mul]
        split <;> simp
      map_smul' := by
        intro a v
        ext x
        rcases x with ((_ | _) | ⟨k,l⟩)
        all_goals simp [mul_assoc] }
  have inc : span F (Set.range (reduced 0)) ≤ (span F (leaves I)).comap L := by
    apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply subset_span
    refine ⟨0,fun k => if k = i then z else 0,?_⟩
    ext x
    rcases x with ((_ | _) | ⟨k,l⟩)
    all_goals simp [L,pack,normalized]
    split <;> simp
  rw [covers] at inc
  have h : L (Pi.single j.succ 1) ∈ span F (leaves I) := inc mem_top
  have eq : L (Pi.single j.succ 1) =
      (fun x : Label I => if x = Sum.inr (i,j) then (1:F) else 0) := by
    ext x
    rcases x with ((_ | _) | ⟨k,l⟩)
    all_goals simp [L,Pi.single_apply]
    split_ifs <;> grind
  rwa [eq] at h

variable [Fintype I]
theorem spans : span F (leaves I) = ⊤ := by
  classical
  let M := span F (leaves I)
  have tail (f : Label I → F) (l : f (.inl false) = 0) (r : f (.inl true) = 0) : f ∈ M := by
    let v (a : I × Fin 12) := fun x : Label I => if x = Sum.inr a then (1:F) else 0
    have e : f = ∑ a, f (.inr a) • v a := by
      ext x
      rcases x with ((_ | _) | a)
      all_goals simp [v,Finset.sum_apply,l,r]
    rw [e]
    exact M.sum_mem (fun a _ => M.smul_mem _ (coordinate _ _))
  apply eq_top_iff.mpr
  intro f _
  let g : Label I → F :=
    f (.inl false) • pack 0 0 + f (.inl true) • (pack 1 0 - pack 0 0)
  have one (t : F) : pack t 0 ∈ M := subset_span ⟨t,0,rfl⟩
  have hg : g ∈ M := M.add_mem (M.smul_mem _ (one _)) (M.smul_mem _ (M.sub_mem (one _) (one _)))
  have sub : f-g ∈ M := tail _ (by simp [g,pack]) (by simp [g,pack])
  simpa using M.add_mem sub hg

theorem leaf_shape :
    (affineSpan F (leaves I) : Set (Label I → F)) =
    Shared.normalized F (.inl false) := by
  refine Shared.one_slice spans ⟨_,0,0,rfl⟩ _ ?_
  rintro _ ⟨t,z,rfl⟩
  rfl

theorem leaf_width : Stages.size (affineSpan F (leaves I)) = Fintype.card I * 12 + 1 := by
  have h : Products.normal (leaves I) := by
    refine ⟨LinearMap.proj (.inl false),?_⟩
    rintro _ ⟨t,z,rfl⟩
    rfl
  have e := Products.width (S:=leaves I) ⟨_,0,0,rfl⟩ h
  rw [Products.rank,spans,finrank_top,Module.finrank_pi] at e
  simp only [Label,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at e
  omega

#print axioms slice
#print axioms leaf_shape
#print axioms leaf_width
end Bias
