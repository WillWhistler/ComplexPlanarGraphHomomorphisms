module

public import SymPlGH.Core.MixedProbeCableRange

/-!
# The carried multiplication reader

In the own rectangle, multiplication by the output atom keeps
only the vacuum label. This turns right multiplication after
the passage into left multiplication before the passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open ChannelProjection (entries)
open scoped Matrix Classical

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
  (A : Matrix (I×D) (D×I) ℂ)

/-- Preservation of the whole probe-current support implies
preservation of each matrix coefficient of that passage. -/
theorem mixedProbeBlock_mem_of_cableImage (B : Matrix (I×D) (D×I) ℂ)
    (S : Submodule ℂ ((I×I) → ℂ))
    (image : (mixedProbePassage A B *ᵥ ·) '' (probeCurrent (D := D) S : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ S})
    (X : Matrix I I ℂ) (inCurrent : entries X ∈ S) (i j : D) :
    entries (mixedProbeBlock A B i j X) ∈ S := by
  let v : D×(I×I) → ℂ := fun p => if p.1 = i then entries X p.2 else 0
  have source : v ∈ probeCurrent (D := D) S := by
    intro k
    change (fun p => if k = i then entries X p else 0) ∈ S
    by_cases eq : k = i
    · simpa only [eq,ite_true] using inCurrent
    · simp only [eq,ite_false]
      exact S.zero_mem
  have read : (mixedProbePassage A B *ᵥ v) ∈ {v | ∀ j, (fun p => v (p,j)) ∈ S} := by
    rw [← image]
    exact ⟨v,source,rfl⟩
  have component : (fun p => (mixedProbePassage A B *ᵥ v) (p,j)) = entries (mixedProbeBlock A B i j X) := by
    funext ⟨u,w⟩
    exact mixedProbePassage_mulVec_single A B i j X u w
  exact component ▸ read j

omit [Fintype D] in
/-- Under the atom permutation, left multiplication reads the
matching relabelled line in exactly the original coordinates. -/
theorem permutedAtom_left_mul [DecidableEq I]
    (P : D → Matrix I I ℂ)
    (products : ∀ a b, P a * P b = if a = b then P a else 0)
    (W : Matrix I I ℂ) (iso : Wᴴ*W=1)
    (σ : Equiv.Perm D) (carried : ∀ a, W * P a * Wᴴ = P (σ a)) (a b : D) :
    P a * (W * P b) = if a = σ b then W * P b else 0 := by
  have ref : W * P b = P (σ b) * W := by
    rw [← carried,Matrix.mul_assoc _ Wᴴ W,iso,Matrix.mul_one]
  rw [ref,← Matrix.mul_assoc,products]
  by_cases same : a = σ b
  · simp only [same,ite_true]
  · rw [ite_eq_right same,ite_eq_right same,Matrix.zero_mul]

end SymPlGH.CopyPartition
