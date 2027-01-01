module

public import SymPlGH.Problem.BoundarySeamAddressing

/-! # Relabel the target addresses of an interval placement -/

@[expose] public section

noncomputable section

namespace SymPlGH.BoundarySeamPlacement

variable {a b c : ℕ} {V W X Y : Type}

/-- The seam placement with its target addresses relabelled. -/
def mapTarget (D : BoundarySeamPlacement a b c V W X) (address : X ≃ Y) :
    BoundarySeamPlacement a b c V W Y where
  left := D.left.trans address.toEmbedding
  right := D.right.trans address.toEmbedding
  meets x y := by
    change address (D.left x) = address (D.right y) ↔ _
    rw [address.injective.eq_iff,D.meets]
  covers y := by
    obtain ⟨x,rfl⟩ := address.surjective y
    rcases D.covers x with ⟨p,read⟩ | ⟨q,read⟩
    · exact Or.inl ⟨p,congrArg address read⟩
    · exact Or.inr ⟨q,congrArg address read⟩

/-- Relabelling the target of a seam placement composes its vertex map with the relabelling. -/
theorem mapTarget_vertices (D : BoundarySeamPlacement a b c V W X) (address : X ≃ Y)
    (z : Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W))) :
    (D.mapTarget address).vertices z = address (D.vertices z) := by
  change (D.mapTarget address).address z = address (D.address z)
  rcases z with i | (j | (p | q))
  · refine Fin.addCases (m := a) (n := c) (fun _ => ?_) (fun _ => ?_) i <;>
      simp only [BoundarySeamPlacement.address,Fin.addCases_left,Fin.addCases_right] <;> rfl
  · rfl
  · rfl
  · rfl

end SymPlGH.BoundarySeamPlacement
