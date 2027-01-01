module

public import SymPlGH.Problem.Marked.MarkedSeamWordOrigins
public import SymPlGH.Problem.Marked.MarkedSeamVertexCounts

/-!
# Count the retained mark word entries of a marked seam
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r}

def FieldedInput.markLength (input : FieldedInput P) (v : ShoreVertices input.graph.val) : ℕ :=
  (v.elim input.leftMarks (fun _ => [])).length + (v.elim (fun _ => []) input.rightMarks).length

/-- The number of field entries on all original vertices. Lists of
length zero contribute zero, including at isolated sites. -/
def FieldedInput.markCount (input : FieldedInput P) : ℕ := ∑ v, input.markLength v

/-- An incidence equivalence preserves the mark count. -/
theorem FieldedIncidenceEquiv.markCount {I J : FieldedInput P} (E : FieldedIncidenceEquiv I J) :
    J.markCount = I.markCount := by
  unfold FieldedInput.markCount
  rw [← E.incidence.vertex.sum_comp J.markLength]
  apply Finset.sum_congr rfl
  intro v _
  simp only [FieldedInput.markLength,← E.leftWord v,← E.rightWord v]

namespace ResidueBoundaryGadget

variable {a b c : ℕ} {R : ResiduePalette P}
    {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool} (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
