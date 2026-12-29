import Products
import Mathlib.Data.Sym.Card
open Module Submodule Products

/-! A shared normalized vector and two independent private vectors per
pair. The joint product retains one copy of each shared quadratic monomial,
one copy of each mixed monomial per pair, and the private cross products. -/
set_option autoImplicit false
noncomputable section
namespace Shared

variable {K J Z U I B : Type} [Field K]

def square (x : J → K) : Sym2 J → K :=
  Sym2.lift ⟨fun i j => x i * x j, fun _ _ => mul_comm _ _⟩
@[simp] theorem square_eval (x : J → K) (i j : J) :
    square x s(i,j) = x i * x j := Sym2.lift_mk _ _ _

def normalized (K : Type) [Field K] (b : J) : Set (J → K) := {x | x b = 1}

theorem extend [NeZero (2:K)] (b : J) (x : J → K) :
    square x ∈ span K (square '' normalized K b) := by
  let M := span K (square '' normalized K b)
  have inc (t : J → K) (h : t b = 1) : square t ∈ M :=
    subset_span ⟨t,h,rfl⟩
  by_cases h : x b = 0
  · let w : J → K := fun _ => 1
    have pos := inc (w+x) (by simp [w,h])
    have neg := inc (w-x) (by simp [w,h])
    have unit := inc w rfl
    have eq : (2:K) • square x = square (w+x) + square (w-x) - (2:K) • square w := by
      ext p
      induction p using Sym2.ind with
      | mk i j => simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,square_eval]; ring
    have mem : (2:K) • square x ∈ M := by
      rw [eq]
      exact M.sub_mem (M.add_mem pos neg) (M.smul_mem _ unit)
    simpa [inv_smul_smul₀ (NeZero.ne (2:K))] using M.smul_mem (2:K)⁻¹ mem
  · have v := inc ((x b)⁻¹ • x) (by simp [h])
    have eq : square x = (x b)^2 • square ((x b)⁻¹ • x) := by
      ext p
      induction p using Sym2.ind with
      | mk i j =>
        simp only [Pi.smul_apply,smul_eq_mul,square_eval]
        field_simp
    rw [eq]
    exact M.smul_mem _ v

theorem full [NeZero (2:K)] [Fintype J] (b : J) :
    span K (square '' normalized K b) = ⊤ := by
  classical
  let M := span K (square '' normalized K b)
  let e := Pi.basisFun K J
  apply eq_top_iff.mpr
  rw [← (Pi.basisFun K (Sym2 J)).span_eq]
  apply span_le.mpr
  rintro _ ⟨p,rfl⟩
  induction p using Sym2.ind with
  | mk i j =>
    by_cases hij : i = j
    · subst j
      have eq : (Pi.basisFun K (Sym2 J)) s(i,i) = square (e i) := by
        ext t
        induction t using Sym2.ind with
        | mk a b =>
          simp only [e,Pi.basisFun_apply,square_eval,Pi.single_apply,Sym2.eq_iff]
          split_ifs <;> simp_all
      rw [eq]
      exact extend b _
    · have eq : (Pi.basisFun K (Sym2 J)) s(i,j) =
          square (e i + e j) - square (e i) - square (e j) := by
        ext t
        induction t using Sym2.ind with
        | mk a b =>
          simp only [e,Pi.basisFun_apply,Pi.add_apply,Pi.sub_apply,square_eval,Pi.single_apply,
            Sym2.eq_iff]
          split_ifs <;> grind
      rw [eq]
      exact M.sub_mem (M.sub_mem (extend b _) (extend b _)) (extend b _)

def features (K : Type) [Field K] (b : J) (pick : Z → Sym2 J) : Set (Z → K) :=
  (LinearMap.funLeft K K pick) '' (square '' normalized K b)

theorem project [NeZero (2:K)] [Fintype J] (b : J) {pick : Z → Sym2 J}
    (hi : Function.Injective pick) : span K (features K b pick) = ⊤ := by
  rw [features,← map_span,full,Submodule.map_top,LinearMap.range_eq_top]
  exact hi.surjective_comp_right

theorem one_slice {S : Set (Z → K)} (hs : span K S = ⊤) (ne : S.Nonempty)
    (i : Z) (hn : ∀ x ∈ S, x i = 1) :
    (affineSpan K S : Set (Z → K)) = normalized K i := by
  obtain ⟨a,ha⟩ := ne
  apply Set.Subset.antisymm
  · let T : AffineSubspace K (Z → K) :=
      (AffineSubspace.mk' (1 : K) (⊥ : Submodule K K)).comap (LinearMap.proj i).toAffineMap
    have t (x : Z → K) : x ∈ T ↔ x i = 1 := by
      simp [T,AffineSubspace.mem_comap,AffineSubspace.mem_mk',vsub_eq_sub,sub_eq_zero]
    have h : affineSpan K S ≤ T := affineSpan_le.mpr fun x hx => (t x).mpr (hn x hx)
    exact fun x hx => (t x).mp (h hx)
  · let M := (affineSpan K S).direction
    have go (x : Z → K) (hx : x ∈ span K S) : x - x i • a ∈ M := by
      induction hx using span_induction with
      | mem x h =>
        rw [hn _ h,one_smul]
        exact AffineSubspace.vsub_mem_direction (subset_affineSpan K S h) (subset_affineSpan K S ha)
      | zero => simp
      | add x y _ _ l r =>
        rw [Pi.add_apply,add_smul,add_sub_add_comm]
        exact M.add_mem l r
      | smul b x _ h =>
        rw [Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sub]
        exact M.smul_mem b h
    intro f hf
    have h := go f (by rw [hs]; exact mem_top)
    change f i = 1 at hf
    rw [hf,one_smul] at h
    have v := AffineSubspace.vadd_mem_of_mem_direction h (subset_affineSpan K S ha)
    simpa [vadd_eq_add] using v

theorem shape [NeZero (2:K)] [Fintype J] (b : J) {pick : Z → Sym2 J}
    (hi : Function.Injective pick) (c : Z) (hc : pick c = s(b,b)) :
    (affineSpan K (features K b pick) : Set (Z → K)) = normalized K c := by
  refine one_slice (project b hi) ⟨_,_,⟨fun _ => 1,rfl,rfl⟩,rfl⟩ c ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change x b = 1 at hx
  change square x (pick c) = 1
  rw [hc,square_eval,hx,one_mul]

theorem exact [NeZero (2:K)] [Fintype J] [Fintype Z] (b : J) {pick : Z → Sym2 J}
    (hi : Function.Injective pick) (c : Z) (hc : pick c = s(b,b)) :
    Stages.size (affineSpan K (features K b pick)) + 1 = Fintype.card Z := by
  have hne : (features K b pick).Nonempty :=
    ⟨_,_,⟨fun _ => 1,rfl,rfl⟩,rfl⟩
  have hn : normal (features K b pick) := by
    refine ⟨LinearMap.proj c,?_⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change x b = 1 at hx
    change square x (pick c) = 1
    rw [hc,square_eval,hx,one_mul]
  rw [width hne hn,Products.rank,project b hi,finrank_top,Module.finrank_pi]

abbrev Input (U I B : Type) := U ⊕ (I × Bool × B)
abbrev Local (U B : Type) := (U × Bool × B) ⊕ (B × B)
abbrev Output (U I B : Type) := Sym2 U ⊕ (I × Local U B)

def pick : Output U I B → Sym2 (Input U I B)
  | .inl p => Sym2.map Sum.inl p
  | .inr (i,.inl (u,t,a)) => s(Sum.inl u,Sum.inr (i,t,a))
  | .inr (i,.inr (a,b)) => s(Sum.inr (i,false,a),Sum.inr (i,true,b))

theorem unique : Function.Injective (pick (U:=U) (I:=I) (B:=B)) := by
  rintro (p|⟨i,⟨u,t,a⟩|⟨a,b⟩⟩) (q|⟨j,⟨v,r,c⟩|⟨c,d⟩⟩)
  all_goals
    have rep (v : Sym2 U) : ∃ a b, v = s(a,b) := by
      induction v using Sym2.ind with | mk a b => exact ⟨a,b,rfl⟩
    try obtain ⟨l,m,rfl⟩ := rep p
    try obtain ⟨k,n,rfl⟩ := rep q
    clear rep
  all_goals simp only [pick,Sym2.map_mk,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq]
  all_goals grind

theorem joint [NeZero (2:K)] [Fintype U] [Fintype I] [Fintype B] (b : U) :
    Stages.size (affineSpan K (features K (Sum.inl b : Input U I B) pick)) + 1 =
      (Fintype.card U + 1).choose 2 +
        Fintype.card I * (Fintype.card U * (2 * Fintype.card B) +
          Fintype.card B * Fintype.card B) := by
  rw [exact _ unique (Sum.inl s(b,b)) (by simp [pick])]
  simp only [Output,Local,Fintype.card_sum,Sym2.card,Fintype.card_prod,Fintype.card_bool]

theorem joint_shape [NeZero (2:K)] [Fintype U] [Fintype I] [Fintype B] (b : U) :
    (affineSpan K (features K (Sum.inl b : Input U I B) pick) :
      Set (Output U I B → K)) = normalized K (Sum.inl s(b,b)) :=
  shape _ unique _ (by simp [pick])

#print axioms joint_shape
#print axioms full
#print axioms exact
#print axioms joint
end Shared
