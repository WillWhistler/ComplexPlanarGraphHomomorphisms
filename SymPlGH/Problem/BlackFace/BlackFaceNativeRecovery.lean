module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteScaleWriter

/-!
# A placed checkerboard exterior with the certified site ledger

The read certificate uses the actual numbered local tensors and
their signed arms. The closing value is the contraction with the
chosen ordered product and counit. The public decoder uses the
site scales printed from those same original rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Classical

variable {l r d : ℕ} (P : Presentation l r)
abbrev F_blackFaceNativeRecovery := P.field.toValueCodecPresentation
private abbrev V := valueBitEncoding (F_blackFaceNativeRecovery P)
abbrev BlackFaceNativeRecovery.Inputs := SeededCheckerboardInput P
open BlackFaceNativeRecovery
variable (leftMenu rightMenu : CheckerboardLocalScaleMenu (F_blackFaceNativeRecovery P))

def leftScaleRecord (input : Inputs P) (v : Fin input.source.graph.val.leftVertices) :
    CheckerboardSiteScaleRecord (F_blackFaceNativeRecovery P).K :=
  checkerboardControlScaleRecord leftMenu (checkerboardPrintedSiteRow input.source.graph (.inl v),(input.source.leftMarks v).map Fin.val)

def rightScaleRecord (input : Inputs P) (v : Fin input.source.graph.val.rightVertices) :
    CheckerboardSiteScaleRecord (F_blackFaceNativeRecovery P).K :=
  checkerboardControlScaleRecord rightMenu (checkerboardPrintedSiteRow input.source.graph (.inr v),(input.source.rightMarks v).map Fin.val)

/-- The scale computed from the original marks and actual arm word. -/
def checkerboardWrittenSiteScale (input : Inputs P) : PublicBlockVertex input.source.graph → (F_blackFaceNativeRecovery P).K :=
  checkerboardSiteScaleFromRows P (leftScaleRecord P leftMenu) (rightScaleRecord P rightMenu) input

/-- The original mark word and printed site row at one of the
declared vertices of the source. -/
def checkerboardSourceSiteControl (input : Inputs P) (v : PublicBlockVertex input.source.graph) : CheckerboardSiteControl :=
  (checkerboardPrintedSiteRow input.source.graph v,
    v.elim (fun x => (input.source.leftMarks x).map Fin.val) (fun y => (input.source.rightMarks y).map Fin.val))

/-- Select the fixed charged reader and split menu of the shore. -/
def checkerboardSourceSiteMenu (input : Inputs P) (v : PublicBlockVertex input.source.graph) : CheckerboardLocalScaleMenu (F_blackFaceNativeRecovery P) :=
  v.elim (fun _ => leftMenu) (fun _ => rightMenu)

variable (basis : Domain d ≃ Fin l × Fin l) (primal dual : Fin l → Fin r → P.field.K)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K)
variable (signedScale productScale traceScale : P.field.K)
variable (input : Inputs P)

abbrev BlackFaceNativeRecovery.graph := input.source.graph
abbrev BlackFaceNativeRecovery.shape := publicCheckerboardShape (graph P input) input.success input.seed
abbrev BlackFaceNativeRecovery.choice := PublicCheckerboardChoice (graph P input) input.success input.seed l r
abbrev BlackFaceNativeRecovery.colours := PublicBlockAssignment (graph P input) l r
abbrev Edges_blackFaceNativeRecovery := PublicNegativeEdge (graph P input) input.success
abbrev BlackFaceNativeRecovery.neg := computedPublicNegativeEdge (graph P input) input.success
abbrev BlackFaceNativeRecovery.traces := checkerboardUnopenedScaledTrace (graph P input) basis input.seed productScale traceScale
abbrev BlackFaceNativeRecovery.diag (tbl : ∀ v : Fin (shape P input).vertexCount, Signature P.field.K d ((shape P input).arity v)) :=
  publicCheckerboardDiagram (graph P input) input.success input.seed tbl

/-- The supplied placement is on the exact raw writer shape.
Its local equations refer to the printed arm, leaf and trace
positions and to the computed ledger for each original site. -/
structure CheckerboardNativePlacement where
  table : ∀ v : Fin (shape P input).vertexCount, Signature P.field.K d ((shape P input).arity v)
  coupon : ∀ v : Fin (shape P input).vertexCount, choice P input v → Signature P.field.K d ((shape P input).arity v)
  leftPin : colours P input → Edges_blackFaceNativeRecovery P input → Domain d
  rightPin : colours P input → Edges_blackFaceNativeRecovery P input → Domain d
  signedTable : Edges_blackFaceNativeRecovery P input → Domain d → Domain d → P.field.K
  expand : ∀ v pins, letI := publicCheckerboardChoiceFintype (graph P input) input.success input.seed l r v;
    table v pins = ∑ c : choice P input v, coupon v c pins
  localRead : ExteriorLocalCouponReads (diag P input table) (publicCheckerboardTraceWidth (graph P input) input.seed)
    (publicCheckerboardPairedWires (graph P input) input.success input.seed table) (choice P input)
    (publicCheckerboardColourChoices (graph P input) input.success input.seed l r) coupon
    (publicCheckerboardLeafSite (graph P input) input.success input.seed)
    (publicNegativeEdgeLeft input.source (neg P input)) (publicNegativeEdgeRight input.source (neg P input))
    (fun sigma v => (show P.field.K from checkerboardWrittenSiteScale P leftMenu rightMenu input v) *
      checkerboardPublicMoment input.source leftPhase rightPhase sigma v)
    leftPin rightPin (checkerboardPlacedLeaf input.source input.success input.seed basis primal dual) signedTable
    (traces P basis productScale traceScale input) (publicCheckerboardVertexIndex (graph P input) input.success input.seed).symm
  signedRead : ∀ sigma e, signedTable e (leftPin sigma e) (rightPin sigma e) =
    signedScale * checkerboardNegativeEdgeValue input.source (neg P input) signed sigma e

abbrev BlackFaceNativeRecovery.Placed := CheckerboardNativePlacement P leftMenu rightMenu basis primal dual leftPhase rightPhase
  signed signedScale productScale traceScale

namespace CheckerboardNativePlacement

/-- Close the actual selected boundary against its ordered patch. -/
def closedValue (placed : Placed P leftMenu rightMenu basis primal dual leftPhase rightPhase signed signedScale productScale traceScale input) : P.field.K :=
  ∑ pins : PublicCheckerboardBoundary (graph P input) input.success input.seed → Domain d,
    checkerboardSelectedScaledTrace (graph P input) input.success basis input.seed productScale traceScale pins *
      (diag P input placed.table).evaluate pins

variable (normalizer : P.field.K)
variable (primalRead : ∀ x y, normalizer * primal x y = P.block x y)
variable (dualRead : ∀ x y, normalizer * dual x y * P.block x y = 1)
variable (squareGauge : ∀ x y, leftPhase x * rightPhase y * signed x y = P.block x y ^ 2)

end CheckerboardNativePlacement

variable (normalizer : P.field.K)
variable (primalRead : ∀ x y, normalizer * primal x y = P.block x y)
variable (dualRead : ∀ x y, normalizer * dual x y * P.block x y = 1)
variable (squareGauge : ∀ x y, leftPhase x * rightPhase y * signed x y = P.block x y ^ 2)

variable {Q : Type} {queryBits : BitEncoding Q} (oracle : Q → (F_blackFaceNativeRecovery P).K)
variable (compile : Program (Inputs P) Q (seededCheckerboardInputBits P) queryBits)
variable (placement : ∀ input, Placed P leftMenu rightMenu basis primal dual leftPhase rightPhase signed signedScale productScale traceScale input)
variable (placedRead : ∀ input, oracle (compile.run input) = (placement input).closedValue)
variable (siteLive : ∀ input v, checkerboardWrittenSiteScale P leftMenu rightMenu input v ≠ 0)
variable (signedLive : signedScale ≠ 0) (productLive : productScale ≠ 0) (traceLive : traceScale ≠ 0)

end SymPlGH.Record
