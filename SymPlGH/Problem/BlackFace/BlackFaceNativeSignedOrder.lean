module

public import SymPlGH.Problem.NativeSeam.NativeSeamPieceReindex
public import SymPlGH.Problem.BlackFace.BlackFaceNativeMeasuredSocket

/-!
# Align an original signed checkerboard coupon

The two original ends have the compiled two-cycle. Reflecting its
actual marked drawing to fit the measured cut preserves the marks,
the current of each address, and the right-to-left table on the
same named ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.CirclePoleChart PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationWheel
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

local notation "Rows" => checkerboardNativeRotationRows input success seed
local notation "Wire" => CheckerboardNativeWire input success
local notation "Extra" => checkerboardNativeRibbonExtra input success
local notation "one[" x "]" => (fun _ : Fin 1 => x)

variable (e : PublicNegativeEdge input success)

private abbrev signedDart (side : Bool) :=
  variableRibbonBoundary Extra (.inl (e,side),true)

/-- The compiled signed row is the exact swapped pair of original
native darts, with no change to either signed-wire address. -/
theorem checkerboardNativeSignedSocket_next (b : Bool) :
    (Rows).rotation (checkerboardNativeSocketDart input success seed (.inr (.inl e)) b) =
      checkerboardNativeSocketDart input success seed (.inr (.inl e)) (!b) := by
  let chart := publicCheckerboardWireChart input success
  have base : checkerboardRailBaseRotation input success (.inl (e,b),true) = (.inl (e,!b),true) := by
    apply chart.injective
    change chart (chart.symm (publicCheckerboardRotation input success (chart (.inl (e,b),true)))) = _
    rw [Equiv.apply_symm_apply,publicCheckerboardWireChart_coupon,publicCheckerboardRotation_coupon,
      publicCheckerboardWireChart_coupon]
  have step : (checkerboardNativeRibbonSystem input success).left (signedDart input success e b) =
      signedDart input success e (!b) := by
    change variableRibbonBoundary Extra (checkerboardRailBaseRotation input success (.inl (e,b),true)) = _
    exact congrArg (variableRibbonBoundary Extra) base
  rw [checkerboardNativeRotationRows_rotation]
  change checkerboardNativeDirectedRotation input success
    (checkerboardRibbonDirectedDart input success (signedDart input success e b)) =
      checkerboardRibbonDirectedDart input success (signedDart input success e (!b))
  rw [checkerboardNativeDirectedRotation_ribbon,step]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {right_grade left_grade : R.PortCurrent}
    (edge : MarkedRectangularOperator R one[true] one[false] one[right_grade] one[left_grade])

abbrev BlackFaceNativeSignedOrder.piece := checkerboardNativeSignedPiece input success seed e right_grade left_grade edge
open BlackFaceNativeSignedOrder

/-- Its original printed position reads the compiled cyclic
successor literally at both signed sockets. -/
theorem checkerboardNativeSignedPiece_order_next (i : Fin (piece input success seed e edge).width) :
    checkerboardNativeSocketDart input success seed (.inr (.inl e))
        ((piece input success seed e edge).order (finRotate (piece input success seed e edge).width i)) =
      (Rows).rotation (checkerboardNativeSocketDart input success seed (.inr (.inl e))
        ((piece input success seed e edge).order i)) := by
  rw [checkerboardNativeSignedSocket_next]
  change checkerboardNativeSocketDart input success seed (.inr (.inl e)) (finTwoEquiv (finRotate 2 i)) =
    checkerboardNativeSocketDart input success seed (.inr (.inl e)) (!(finTwoEquiv i))
  fin_cases i <;> rfl

/-- The false address is the physical right input; the true
address is the physical left output. The current at each is
the original gadget's current. -/
theorem checkerboardNativeSignedPiece_socketCurrent (b : Bool) :
    (piece input success seed e edge).socketCurrent b = edge.gadget.portCurrent (finTwoEquiv.symm b) := by
  unfold piece NativeOrderedRailPiece.socketCurrent checkerboardNativeSignedPiece NativeOrderedRailPiece.nameSockets
  exact ResidueBoundaryGadget.castMarkedWord_current _ edge.gadget _

variable {d : PolygonalDrawing (graph (checkerboardNativeRotationRows input success seed))}
    {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge (CheckerboardNativeWire input success)) → Plane}
    {F : ∀ a, D.EndpointFan positive a (rays a)}

end SymPlGH.Record
