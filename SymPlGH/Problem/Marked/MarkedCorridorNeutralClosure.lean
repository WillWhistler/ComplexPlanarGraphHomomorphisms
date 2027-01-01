module

public import SymPlGH.Problem.Marked.MarkedCorridorFamily
public import SymPlGH.Problem.Marked.MarkedCopyClosureValue

/-!
# Read the final neutral frontier of an ordered corridor

An aggregate current of zero allows the last interval to be
gathered and summed as one COPY root. The exposed prefix is the
complete ordered carrier row of the compiled family.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace ResidueBoundaryGadget

/-- A gadget whose port currents sum to a neutral current gives a neutral copy gathering. -/
theorem copyGatherNeutral_of_portCurrentSum {word : Fin (a+(b+1)) → Bool}
    (G : ResidueBoundaryGadget R word) (side : Bool)
    (neutral : R.CurrentNeutral side (∑ j : Fin (b+1), G.portCurrent (Fin.natAdd a j))) :
    G.CopyGatherNeutral side := by
  let curr := fun j : Fin (b+1) => G.portCurrent (Fin.natAdd a j)
  cases side
  · have add :
        (∑ j, curr j).1 = ∑ j, (curr j).1 :=
      map_sum (AddMonoidHom.fst (ZMod R.leftOrder) (ZMod R.rightOrder)) curr Finset.univ
    change (∑ j, curr j).1 = 0 at neutral
    rw [add] at neutral
    simpa only [CopyGatherNeutral,Bool.false_eq_true,ite_false,G.copy_gather_input_degree,
      copyGatherInputLeftRows,orderedPortVertexEquiv_inl,curr,portCurrent,ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt] using neutral
  · have add :
        (∑ j, curr j).2 = ∑ j, (curr j).2 :=
      map_sum (AddMonoidHom.snd (ZMod R.leftOrder) (ZMod R.rightOrder)) curr Finset.univ
    change (∑ j, curr j).2 = 0 at neutral
    rw [add] at neutral
    simpa only [CopyGatherNeutral,ite_true,G.copy_gather_input_degree,
      copyGatherInputRightRows,orderedPortVertexEquiv_inl,curr,portCurrent,ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt] using neutral

end ResidueBoundaryGadget

namespace MarkedCorridorFamily

variable {outside : Fin a → Bool} {seam : Fin (b+1) → Bool}
  {current : Fin (a+(b+1)) → R.PortCurrent}

end MarkedCorridorFamily
end SymPlGH.TwoSorted
