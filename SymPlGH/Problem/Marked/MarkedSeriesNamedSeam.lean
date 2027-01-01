module

public import SymPlGH.Problem.Marked.MarkedNamedSeam
public import SymPlGH.Problem.Native.NativeRectangularSeams
public import SymPlGH.Problem.Fielded.FieldedSocketTransport

/-!
# The named physical seam of the placed rectangular series
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPiece
open PlanarCounting.Statement (toPlanarHomGraph)

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

private abbrev graph (F : FieldedInput P) :=
  toPlanarHomGraph (F.graph.val.toGraph (Classical.choose F.graph.property))

private theorem matchShore (j : Fin b) :
    operatorContour u v (Fin.natAdd a j) = operatorContour w v (Fin.natAdd c j) := by
  simp only [operatorContour,Fin.append_right]

private theorem legal_series : G.gadget.MarkedSeamLaw H.gadget.turnOperatorCut :=
  G.gadget.markedSeamLaw_of_portCurrents H.gadget.turnOperatorCut (by
    intro j
    have side : operatorContour u v (Fin.natAdd a j) = v j := Fin.append_right _ _ _
    rw [side,H.gadget.turnOperatorCut_exitCurrent]
    have balanced := R.currentNeutral_add (v j) (G.exit j) (H.entry j)
    convert balanced using 1
    abel)

private abbrev original := G.gadget.joinMarkedSeam H.gadget.turnOperatorCut
  (matchShore (u := u) (v := v) (w := w)) (legal_series G H)

private abbrev named := G.gadget.markedSeamNamedGraph H.gadget.turnOperatorCut

end SymPlGH.TwoSorted.MarkedRectangularOperator
