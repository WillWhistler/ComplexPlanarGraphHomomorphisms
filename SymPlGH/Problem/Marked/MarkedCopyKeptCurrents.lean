module

public import SymPlGH.Problem.Marked.MarkedCopyClosure
public import SymPlGH.Problem.Marked.MarkedOrderedReindex

/-!
# Exterior currents after closing a marked COPY centre

The retained ports keep their complete incidence degrees and
mark lists. The only vertex merge is in the identified interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin (a+(b+1)) → Bool} (G : ResidueBoundaryGadget R word)
  (side : Bool) (typedTail : ∀ j : Fin (b+1), word (Fin.natAdd a j) = side)

set_option backward.isDefEq.respectTransparency false in
/-- Each port of the unchanged prefix keeps its original current. -/
theorem gatherMarkedCopy_keptCurrent (i : Fin a) :
    (G.gatherMarkedCopy side typedTail).portCurrent (Fin.castAdd 1 i) =
      G.portCurrent (Fin.castAdd (b+1) i) := by
  let H := G.gatherMarkedCopy side typedTail
  let O := G.copyGatherOccurrence side typedTail
  let v : G.CopyGatherVertex := .inl (Fin.castAdd 1 i)
  let new := O.vertexNumber v
  let old := G.ports (Fin.castAdd (b+1) i)
  have same : shoreSide new = shoreSide old := by
    change shoreSide (H.ports (Fin.castAdd 1 i)) = shoreSide (G.ports (Fin.castAdd (b+1) i))
    rw [H.typed,G.typed]
    exact Fin.append_left _ _ _
  obtain ⟨leftRows,rightRows⟩ := Prod.mk.inj (G.copyGatherRows_kept i)
  change G.copyGatherLeftRows v = Sum.elim G.input.leftMarks (fun _ => []) old at leftRows
  change G.copyGatherRightRows v = Sum.elim (fun _ => []) G.input.rightMarks old at rightRows
  have left : Sum.elim H.input.leftMarks (fun _ => []) new = Sum.elim G.input.leftMarks (fun _ => []) old := by
    rcases fresh : new with x | x
    · have inverse : O.vertexNumber.symm (.inl x) = v := by
        rw [← fresh]
        exact O.vertexNumber.symm_apply_apply v
      change G.copyGatherLeftRows (O.vertexNumber.symm (.inl x)) = _
      rw [inverse,leftRows]
    · rcases previous : old with p | p
      · simp only [fresh,previous,shoreSide,Sum.elim_inr,Sum.elim_inl,Bool.true_eq_false] at same
      · rfl
  have right : Sum.elim (fun _ => []) H.input.rightMarks new = Sum.elim (fun _ => []) G.input.rightMarks old := by
    rcases fresh : new with x | x
    · rcases previous : old with p | p
      · rfl
      · simp only [fresh,previous,shoreSide,Sum.elim_inr,Sum.elim_inl,Bool.false_eq_true] at same
    · have inverse : O.vertexNumber.symm (.inr x) = v := by
        rw [← fresh]
        exact O.vertexNumber.symm_apply_apply v
      change G.copyGatherRightRows (O.vertexNumber.symm (.inr x)) = _
      rw [inverse,rightRows]
  change R.vertexCurrent H.input (H.ports (Fin.castAdd 1 i)) = R.vertexCurrent G.input old
  unfold ResiduePalette.vertexCurrent
  have keptLeft : Sum.elim H.input.leftMarks (fun _ => []) (H.ports (Fin.castAdd 1 i)) =
      Sum.elim G.input.leftMarks (fun _ => []) old := left
  have keptRight : Sum.elim (fun _ => []) H.input.rightMarks (H.ports (Fin.castAdd 1 i)) =
      Sum.elim (fun _ => []) G.input.rightMarks old := right
  rw [G.gatherMarkedCopy_degree_kept side typedTail i,keptLeft,keptRight]

/-- Making the neutral centre private leaves the currents at the
retained exterior positions unchanged. -/
theorem closeMarkedCopy_keptCurrent (neutral : G.CopyGatherNeutral side) (i : Fin a) :
    (G.closeMarkedCopy side typedTail neutral).portCurrent i = G.portCurrent (Fin.castAdd (b+1) i) := by
  unfold closeMarkedCopy
  rw [castMarkedWord_current]
  exact G.gatherMarkedCopy_keptCurrent side typedTail i

end SymPlGH.TwoSorted.ResidueBoundaryGadget
