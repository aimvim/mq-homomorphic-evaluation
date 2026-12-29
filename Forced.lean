import Blocks

/-! With surjective pads, honest images propagate through arbitrary
decoders. A final affine decoder has to contain their entire affine hull. -/
set_option autoImplicit false
noncomputable section
namespace Forced

variable {K V T S U W : Type} [Field K]

theorem pad_range [AddCommGroup U] (P : S → U) (onto : Function.Surjective P)
    (v : U) (D : U → V) :
    Set.range (fun s => D (v - P s)) = Set.range D := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨s,h⟩ := onto (v-u)
    exact ⟨s,by simp [h]⟩

theorem include_step [AddCommGroup U] (P : S → U) (onto : Function.Surjective P)
    (v : U) (D : U → V) (phi : T → U) (old : T → W) (g : W → V)
    (h : ∀ t, D (phi t) = g (old t)) :
    g '' Set.range old ⊆ Set.range (fun s => D (v-P s)) := by
  rw [pad_range P onto]
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  exact ⟨phi t,h t⟩

def actual (a : Set V) (g : ℕ → V → V) : ℕ → Set V
  | 0 => a
  | n+1 => g n '' actual a g n

theorem contains (a : Set V) (g : ℕ → V → V) (X : ℕ → Set V)
    (start : a ⊆ X 0) (step : ∀ n, g n '' X n ⊆ X (n+1)) (i : ℕ) :
    actual a g i ⊆ X i := by
  induction i with
  | zero => exact start
  | succ i h => exact Set.Subset.trans (Set.image_mono h) (step i)

theorem last [AddCommGroup V] [Module K V] [FiniteDimensional K V] (a : Set V) (g : ℕ → V → V) (X : ℕ → Set V)
    (start : a ⊆ X 0) (step : ∀ n, g n '' X n ⊆ X (n+1)) (i k : ℕ)
    (D : (Fin k → K) →ᵃ[K] V) (out : X i ⊆ Set.range D) :
    Stages.size (affineSpan K (actual a g i)) ≤ k := by
  refine le_trans (Stages.size_le ?_) (Stages.reach_small D)
  apply affineSpan_le.mpr
  intro x hx
  rw [SetLike.mem_coe,Stages.reach_mem]
  exact out (contains a g X start step i hx)

theorem apply_switch [AddCommGroup U] (P : S → U) (D : U → V)
    (phi : T → U) (old : T → W) (g : W → V)
    (h : ∀ t, D (phi t) = g (old t)) (t : T) (s : S) :
    D ((phi t + P s) - P s) = g (old t) := by simp [h]

#print axioms apply_switch
#print axioms include_step
#print axioms last
end Forced
