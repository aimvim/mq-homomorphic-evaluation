import Stages

/-! Exact tensorization for block functions and normalization of affine widths. -/
set_option autoImplicit false
noncomputable section
namespace Products
open Module Submodule
variable {K X Y I J : Type} [Field K]

def outer (u : X → K) (v : Y → K) (p : X × Y) := u p.1 * v p.2

def boxes (S : Set (X → K)) (T : Set (Y → K)) : Set (X × Y → K) :=
  {f | ∃ u ∈ S, ∃ v ∈ T, outer u v = f}

theorem outerLI [Fintype I] [Fintype J] {u : I → X → K} {v : J → Y → K}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) :
    LinearIndependent K (fun ij : I × J => outer (u ij.1) (v ij.2)) := by
  rw [Fintype.linearIndependent_iff] at *
  intro w h p
  have z (y : Y) (i : I) : ∑ j, w (i,j) * v j y = 0 := by
    apply hu (fun i => ∑ j, w (i,j) * v j y) _ i
    ext x
    have e := congrFun h (x,y)
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,outer,Pi.zero_apply] at e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.sum_mul]
    rw [← e]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  apply hv (fun j => w (p.1,j)) _ p.2
  ext y
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using z y p.1

theorem inBox {S : Set (X → K)} {T : Set (Y → K)} {u : X → K} {v : Y → K}
    (hu : u ∈ span K S) (hv : v ∈ span K T) :
    outer u v ∈ span K (boxes S T) := by
  induction hu,hv using span_induction₂ with
  | mem_mem u v hu hv => exact subset_span ⟨u,hu,v,hv,rfl⟩
  | zero_left y _ =>
    have e : outer (0 : X → K) y = 0 := by ext; simp [outer]
    rw [e]
    exact Submodule.zero_mem _
  | zero_right x _ =>
    have e : outer x (0 : Y → K) = 0 := by ext; simp [outer]
    rw [e]
    exact Submodule.zero_mem _
  | add_left u v w _ _ _ hu hv =>
    have e : outer (u+v) w = outer u w + outer v w := by ext; simp [outer,add_mul]
    rw [e]
    exact Submodule.add_mem _ hu hv
  | add_right u v w _ _ _ hv hw =>
    have e : outer u (v+w) = outer u v + outer u w := by ext; simp [outer,mul_add]
    rw [e]
    exact Submodule.add_mem _ hv hw
  | smul_left a u v _ _ h =>
    have e : outer (a • u) v = a • outer u v := by ext; simp [outer,mul_assoc]
    rw [e]
    exact Submodule.smul_mem _ _ h
  | smul_right a u v _ _ h =>
    have e : outer u (a • v) = a • outer u v := by ext; simp [outer,mul_left_comm]
    rw [e]
    exact Submodule.smul_mem _ _ h

theorem boxes_span_mono {S S' : Set (X → K)} {T T' : Set (Y → K)}
    (hs : span K S ≤ span K S') (ht : span K T ≤ span K T') :
    span K (boxes S T) ≤ span K (boxes S' T') := by
  apply span_le.mpr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact inBox (hs (subset_span hu)) (ht (subset_span hv))

def rank (S : Set (X → K)) := finrank K (span K S)

theorem tensorRank [Finite X] [Finite Y] (S : Set (X → K)) (T : Set (Y → K)) :
    rank (boxes S T) = rank S * rank T := by
  let A := span K S
  let B := span K T
  let u := A.subtype ∘ (finBasis K A)
  let v := B.subtype ∘ (finBasis K B)
  have eu : span K (Set.range u) = A := by
    unfold u
    rw [Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]
  have ev : span K (Set.range v) = B := by
    unfold v
    rw [Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]
  have hug : LinearIndependent K u :=
    (finBasis K A).linearIndependent.map' A.subtype (ker_subtype _)
  have hvg : LinearIndependent K v :=
    (finBasis K B).linearIndependent.map' B.subtype (ker_subtype _)
  have eq : span K (boxes S T) = span K (boxes (Set.range u) (Set.range v)) :=
    le_antisymm (boxes_span_mono eu.ge ev.ge) (boxes_span_mono eu.le ev.le)
  have family : boxes (Set.range u) (Set.range v) =
      Set.range (fun p : Fin (finrank K A) × Fin (finrank K B) =>
        outer (u p.1) (v p.2)) := by
    ext f
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  unfold rank
  rw [eq,family,finrank_span_eq_card (outerLI hug hvg),Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]

def normal (S : Set (X → K)) := ∃ l : (X → K) →ₗ[K] K, ∀ x ∈ S, l x = 1

def pairTest (a : (X → K) →ₗ[K] K) (b : (Y → K) →ₗ[K] K) :
    (X × Y → K) →ₗ[K] K where
  toFun f := a (fun x => b (fun y => f (x,y)))
  map_add' f g := by
    have h : (fun x => b (fun y => (f+g) (x,y))) =
        (fun x => b (fun y => f (x,y))) + fun x => b (fun y => g (x,y)) := by
      ext x
      exact map_add b (fun y => f (x,y)) (fun y => g (x,y))
    rw [h,map_add]
  map_smul' c f := by
    have h : (fun x => b (fun y => (c • f) (x,y))) =
        c • fun x => b (fun y => f (x,y)) := by
      ext x
      exact map_smul b c (fun y => f (x,y))
    rw [h,map_smul]
    rfl

theorem normProd {S : Set (X → K)} {T : Set (Y → K)} (hs : normal S)
    (ht : normal T) : normal (boxes S T) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  refine ⟨pairTest a b,?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  change a (fun x => b (u x • v)) = 1
  simp only [map_smul,hb _ hv,smul_eq_mul,mul_one]
  exact ha _ hu

theorem width [Finite X] {S : Set (X → K)} (hne : S.Nonempty) (h : normal S) :
    Stages.size (affineSpan K S) + 1 = rank S := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨l,hl⟩ := h
  let T := vectorSpan K S
  have t : T ≤ span K S := by
    unfold T
    rw [vectorSpan_eq_span_vsub_set_right K ha]
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.sub_mem _ (subset_span hx) (subset_span ha)
  have e : span K S = T ⊔ K ∙ a := by
    refine le_antisymm ?_ (sup_le t ((span_singleton_le_iff_mem _ _).mpr (subset_span ha)))
    apply span_le.mpr
    intro u hu
    have z : u-a ∈ T := by
      unfold T
      rw [vectorSpan_eq_span_vsub_set_right K ha]
      exact subset_span ⟨u,hu,rfl⟩
    exact mem_sup.mpr ⟨_,z,_,mem_span_singleton_self a,sub_add_cancel _ _⟩
  have z : T ≤ l.ker := by
    unfold T
    rw [vectorSpan_eq_span_vsub_set_right K ha]
    apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change l (u-a) = 0
    rw [map_sub,hl u hu,hl a ha,sub_self]
  have h1 := hl a ha
  have na : a ≠ 0 := by intro e'; rw [e', map_zero] at h1; exact zero_ne_one h1
  have dis : Disjoint T (K ∙ a) := by
    apply disjoint_span_singleton.mpr
    intro h'
    have h0 := LinearMap.mem_ker.mp (z h')
    exact False.elim (one_ne_zero (h1.symm.trans h0))
  have f := finrank_sup_add_finrank_inf_eq T (K ∙ a)
  rw [dis.eq_bot,finrank_bot,Nat.add_zero,finrank_span_singleton na,← e] at f
  rw [Stages.size,direction_affineSpan]
  exact f.symm

#print axioms tensorRank
#print axioms normProd
#print axioms width
end Products
