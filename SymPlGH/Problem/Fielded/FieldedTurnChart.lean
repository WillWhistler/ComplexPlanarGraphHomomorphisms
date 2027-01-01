module

public import SymPlGH.Problem.Fielded.FieldedOccurrenceChart
public import SymPlGH.Problem.Native.NativeRectangularSeams

/-!
# A chart through a turn of the rectangular cut

The underlying marked graph stays fixed. Reversing the contour
changes only the old index read at each port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {u : Fin a → Bool} {v : Fin b → Bool} (G : ResidueBoundaryGadget R (operatorContour u v))
    {V E : Type} {K : PlanarHom.MultiGraph V E} {tag : V → Bool}
    {left : V → List (Fin P.leftFields.length)} {right : V → List (Fin P.rightFields.length)}
    (C : FieldedOccurrenceChart G.input K tag left right)

/-- The occurrence chart through a turn of the cut. -/
def turnOccurrenceChart : FieldedOccurrenceChart G.turnOperatorCut.input K tag left right :=
  C.castInput G.turnOperatorCut_input.symm

/-- The turn occurrence chart sends port `i` of the turned cut to the vertex the original chart
    assigns to the reversed port of the gadget. -/
theorem turnOccurrenceChart_port (i : Fin (b+a)) :
    (G.turnOccurrenceChart C).incidence.vertex (G.turnOperatorCut.ports i) =
      C.incidence.vertex (G.ports (Fin.cast (Nat.add_comm b a) i).rev) :=
  C.castInput_vertex G.turnOperatorCut_input.symm _ _ (G.turnOperatorCut_portNumber i).symm

end SymPlGH.TwoSorted.ResidueBoundaryGadget
