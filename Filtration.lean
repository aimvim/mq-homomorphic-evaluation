import Stages

/-! A scalar action on successive quotients determines all the kernel
up to the first vanishing level. No splitting of the filtration is needed. -/
set_option autoImplicit false
noncomputable section
namespace Filtration
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (T : V →ₗ[K] V) (F : ℕ → Submodule K V) (r : ℕ)

/-- Applied in the text with F i equal to the degree-j multiples of Q^i. -/
theorem exact_kernel (start : F 0 = ⊤)
    (advance : ∀ i, i < r → ∃ c : K, c ≠ 0 ∧ ∀ x ∈ F i, T x - c • x ∈ F (i+1))
    (stop : F r ≤ T.ker) : T.ker = F r := by
  refine le_antisymm ?_ stop
  intro x hx
  have all (m : ℕ) (le : m ≤ r) : x ∈ F m := by
    induction m with
    | zero => rw [start]; exact Submodule.mem_top
    | succ m ih =>
      obtain ⟨c,hc,good⟩ := advance m le
      have hz := good x (ih (Nat.le_of_succ_le le))
      rw [LinearMap.mem_ker.mp hx,zero_sub,Submodule.neg_mem_iff] at hz
      simpa [inv_smul_smul₀ hc] using (F (m+1)).smul_mem c⁻¹ hz
  exact all r (le_refl _)

theorem rank_formula [FiniteDimensional K V] (start : F 0 = ⊤)
    (advance : ∀ i, i < r → ∃ c : K, c ≠ 0 ∧ ∀ x ∈ F i, T x - c • x ∈ F (i+1))
    (stop : F r ≤ T.ker) :
    finrank K T.range + finrank K (F r) = finrank K V := by
  rw [← exact_kernel T F r start advance stop,T.finrank_range_add_finrank_ker]

#print axioms exact_kernel
#print axioms rank_formula
end Filtration
