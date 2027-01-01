module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRecovery
public import SymPlGH.Problem.Native.NativeRailQueryValue
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum

/-!
# Exact query for an addressed checkerboard rail realization

The selected trace is one additional coupon on the exposed word.
Each other coupon is read at the exact interior wire assignment of
the numbered diagram. Private rail colours can be summed before
the common colour assignment when the actual placement supplies
the indicated local factorization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Complexity.Structured
open scoped BigOperators Classical

variable {l r d : ℕ} (P : Presentation l r)
variable (leftMenu rightMenu : CheckerboardLocalScaleMenu P.field.toValueCodecPresentation)
variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K) (signedScale productScale traceScale : P.field.K)
variable (input : SeededCheckerboardInput P)

abbrev BlackFaceRailQuery.graph := input.source.graph
open BlackFaceRailQuery
abbrev BlackFaceRailQuery.shape := publicCheckerboardShape (graph P input) input.success input.seed
abbrev BlackFaceRailQuery.Placed := CheckerboardNativePlacement P leftMenu rightMenu basis primal dual leftPhase rightPhase signed
  signedScale productScale traceScale input

/-- Colour the selected ordered cut and all other paired wires. -/
abbrev CheckerboardRailColours :=
  (PublicCheckerboardBoundary (graph P input) input.success input.seed → Domain d) ×
    (PublicCheckerboardInteriorWire (graph P input) input.success input.seed → Domain d)

/-- The selected closing patch and each literal installed table. -/
abbrev CheckerboardRailCoupons := Unit ⊕ Fin (shape P input).vertexCount

variable (placed : Placed P leftMenu rightMenu basis primal dual leftPhase rightPhase signed signedScale productScale traceScale input)

abbrev BlackFaceRailQuery.exterior := publicCheckerboardDiagram (graph P input) input.success input.seed placed.table
abbrev BlackFaceRailQuery.numbering := publicCheckerboardPairedWires (graph P input) input.success input.seed placed.table
abbrev BlackFaceRailQuery.trace := checkerboardSelectedScaledTrace (graph P input) input.success basis input.seed productScale traceScale

/-- The rail read of a piece of the placement under a rail colouring. -/
def CheckerboardNativePlacement.railRead (colours : CheckerboardRailColours (d := d) P input)
    (piece : CheckerboardRailCoupons P input) : P.field.K :=
  piece.elim (fun _ => trace P basis productScale traceScale input colours.1)
    (fun v => let D := exterior P leftMenu rightMenu basis primal dual leftPhase rightPhase signed signedScale productScale traceScale input placed
      let W := numbering P leftMenu rightMenu basis primal dual leftPhase rightPhase signed signedScale productScale traceScale input placed
      D.signature v (D.vertexAssignment (W.assignment colours.2 colours.1) v))

local notation "RailRead" => CheckerboardNativePlacement.railRead P leftMenu rightMenu basis primal dual
  leftPhase rightPhase signed signedScale productScale traceScale input placed

variable (R : ResiduePalette P) (layout : NativeRailPlacement.Certified R)

local notation "Colours" => CheckerboardRailColours (d := d) P input
local notation "Coupons" => CheckerboardRailCoupons P input

end SymPlGH.Record
