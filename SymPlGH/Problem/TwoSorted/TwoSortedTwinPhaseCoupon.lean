module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedScalar
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# The phase coupon realized by a fixed parallel bundle

On a block whose quotient entries have one common power, that power of
the physical expanded block gives the phase coupon up to a fixed
nonzero scalar. The query uses the same number of copies at each marked
occurrence and divides by the product of the marked scalars.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The phase coupon entry: the left and right phases raised to the coupon exponent. -/
def phaseCoupon (a : Fin l) (b : Fin r) : field.K :=
  D.leftPhase a ^ D.couponExponent * D.rightPhase b ^ D.couponExponent

/-- The edge table of a flagged input: the phase coupon on flagged edges and the original block
    otherwise. -/
def couponEdgeTable (input : FlaggedPlaneInput) (e : Fin input.val.1.val.edges.length)
    (a : Fin l) (b : Fin r) : field.K :=
  if input.flag e then D.phaseCoupon a b else D.originalPresentation.block a b

/-- The value of a flagged input with the coupon edge tables. -/
def couponValue (input : FlaggedPlaneInput) : field.K :=
  edgeTableValue input.val.1.val (Classical.choose input.val.1.property) (D.couponEdgeTable input)

private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
