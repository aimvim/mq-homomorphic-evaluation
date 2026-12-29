import Stages

/-! The least dimension of an affine encoding of a vector-valued quadratic.
There is no restriction on the decoder in the lower bound. The upper
bound uses a linear section, hence its decoder is still quadratic. -/
set_option autoImplicit false
noncomputable section
namespace Periods
open Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable (c : W) (L : V →ₗ[K] W) (B : V →ₗ[K] V →ₗ[K] W)

def value (x : V) := c + L x + B x x
def test : V →ₗ[K] W × (V →ₗ[K] W) := L.prod (B + B.flip)

theorem period (two : (2 : K) ≠ 0) (h : V) :
    (∀ x, value c L B (x+h) = value c L B x) ↔ h ∈ (test L B).ker := by
  have aux (x : V) : value c L B (x+h) - value c L B x =
      (L h + B h h) + (B h x + B x h) := by
    simp only [value,map_add,LinearMap.add_apply]
    abel
  rw [LinearMap.mem_ker]
  change _ ↔ (L h, (B + B.flip) h) = (0,0)
  constructor
  · intro eq
    have z : L h + B h h = 0 := by
      have e := aux 0
      rw [eq,sub_self] at e
      simpa using e.symm
    have cross (x : V) : B h x + B x h = 0 := by
      simpa [z,eq] using (aux x).symm
    have vanish : B h h = 0 := by
      have e : (2:K) • B h h = 0 := by rw [two_smul]; exact cross h
      exact (smul_eq_zero.mp e).resolve_left two
    refine Prod.ext ?_ ?_
    · exact (show L h = 0 by simpa [vanish] using z)
    · exact LinearMap.ext cross
  · intro eq x
    have z : L h = 0 := congrArg Prod.fst eq
    have cross (t : V) : B h t + B t h = 0 :=
      DFunLike.congr_fun (show (B + B.flip) h = 0 from congrArg Prod.snd eq) t
    have vanish : B h h = 0 := by
      have e : (2:K) • B h h = 0 := by rw [two_smul]; exact cross h
      exact (smul_eq_zero.mp e).resolve_left two
    apply sub_eq_zero.mp
    rw [aux,cross,z,vanish,add_zero,add_zero]

variable [FiniteDimensional K V]

theorem lower (two : (2 : K) ≠ 0) {k : ℕ} (E : V →ₗ[K] (Fin k → K))
    (D : (Fin k → K) → W) (ok : ∀ x, D (E x) = value c L B x) :
    finrank K (test L B).range ≤ k := by
  have sub : E.ker ≤ (test L B).ker := by
    intro h hh
    rw [← period c L B two h]
    intro x
    rw [← ok,← ok,map_add,LinearMap.mem_ker.mp hh,add_zero]
  have le := Submodule.finrank_mono sub
  have small : finrank K E.range ≤ k := by
    simpa [Module.finrank_pi] using E.range.finrank_le
  have h₁ := E.finrank_range_add_finrank_ker
  have h₂ := (test L B).finrank_range_add_finrank_ker
  omega

theorem factor (two : (2 : K) ≠ 0) :
    let r := finrank K (test L B).range
    ∃ (E : V →ₗ[K] (Fin r → K)) (S : (Fin r → K) →ₗ[K] V),
      (∀ y, E (S y) = y) ∧ (∀ x, value c L B (S (E x)) = value c L B x) := by
  let T := test L B
  let F := (finBasis K T.range).equivFun
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have right (z : T.range) : T.rangeRestrict (R z) = z := DFunLike.congr_fun hR z
  refine ⟨F.toLinearMap.comp T.rangeRestrict,R.comp F.symm.toLinearMap,?_,?_⟩
  · intro y
    change F (T.rangeRestrict (R (F.symm y))) = y
    rw [right,F.apply_symm_apply]
  · intro x
    change value c L B (R (F.symm (F (T.rangeRestrict x)))) = value c L B x
    rw [F.symm_apply_apply]
    have h : R (T.rangeRestrict x) - x ∈ T.ker := by
      rw [← T.ker_rangeRestrict,LinearMap.mem_ker,map_sub,right,sub_self]
    simpa using (period c L B two _).mpr h x

#print axioms period
#print axioms lower
#print axioms factor
end Periods
