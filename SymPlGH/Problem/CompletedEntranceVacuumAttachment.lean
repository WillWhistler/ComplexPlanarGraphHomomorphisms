module

public import SymPlGH.Problem.Entrance.EntranceVacuumCollarPlacement
public import SymPlGH.Problem.Entrance.EntranceVacuumPayments

/-!
# Attach the two selected paid vacuum sources at the comparison plate

Each source keeps its own marked graph and shares just its two
literal input vertices with the completed owner. The two source
drawings and the original exterior ribbons are pairwise disjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing
open PlanarCounting.Statement (toPlanarHomGraph)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C) (x : D.Label)

abbrev CompletedEntranceVacuumAttachment.vacuum := (D.paidPacketVacuum x).placed.gadget
open CompletedEntranceVacuumAttachment

/-- The marked field graph of the selected, paid packet vacuum. -/
abbrev paidVacuumGraph :=
  toPlanarHomGraph ((vacuum D x).input.graph.val.toGraph (Classical.choose (vacuum D x).input.graph.property))

/-- Its two actual marked output ports. -/
abbrev paidVacuumPorts := (vacuum D x).ports

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph Kasteleyn Set unitInterval
open PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} {J : EntranceCompletion DL DR state}

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} {strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)} {e : E}
  {row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e))}
  {apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip}
  {width : E × Bool → ℕ} {arity : state.arity = width (e,true)+width (e,false)}

/-- The selected vacuum sources are physically at the original two
input cuts, with no intersections beyond their marked contacts. -/
structure PlacedBankVacua (owner : PlacedComparisonOnOriginalStrips J strip e row apart width arity) where
  rightSource : PlaneDrawing (DR.paidVacuumGraph J.rightLabel)
  leftSource : PlaneDrawing (DL.paidVacuumGraph J.leftLabel)
  rightSockets : ∀ i, rightSource.point (DR.paidVacuumPorts J.rightLabel i) =
      owner.drawing.point (J.completedRightPort i)
  leftSockets : ∀ i, leftSource.point (DL.paidVacuumPorts J.leftLabel i) = owner.drawing.point (J.completedLeftPort i)
  rightMeet : rightSource.support ∩ owner.drawing.support = range (owner.drawing.point ∘ J.completedRightPort)
  leftMeet : leftSource.support ∩ owner.drawing.support = range (owner.drawing.point ∘ J.completedLeftPort)
  rightApart : Disjoint rightSource.support (fineRibbonDrawing strip apart width).support
  leftApart : Disjoint leftSource.support (fineRibbonDrawing strip apart width).support
  separate : Disjoint leftSource.support rightSource.support

/-- The owner and its two marked sources occupy this local support. -/
def PlacedBankVacua.support {owner : PlacedComparisonOnOriginalStrips J strip e row apart width arity}
    (bank : PlacedBankVacua owner) : Set Plane :=
  (bank.rightSource.support ∪ bank.leftSource.support) ∪ owner.drawing.support

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
