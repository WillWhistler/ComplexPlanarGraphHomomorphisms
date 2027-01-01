module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.White.WhiteBigonProjectedInstructions
public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

/-!
# Read a projected host's full product-factor tapes

Binary product instructions concatenate the ordered factor
lists. A literal strip and its entire placed child stay one
factor. Every factor is a subtree of the same addressed tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_projectedHostFactorTapes := natBitEncoding
abbrev B_projectedHostFactorTapes := boolBitEncoding
abbrev U_projectedHostFactorTapes := unitBitEncoding
abbrev ProjectedHostFactorTapes.Choices := listBitEncoding U_projectedHostFactorTapes
open ProjectedHostFactorTapes
abbrev ProjectedHostFactorTapes.Leaf := optionBitEncoding projectedHostLeafBits
abbrev ProjectedHostFactorTapes.Token := projectedHostTokenBits
abbrev ProjectedHostFactorTapes.Tape := listBitEncoding Token
abbrev ProjectedHostFactorTapes.Factors := listBitEncoding Tape
abbrev ProjectedHostFactorTapes.Packed := List ProjectedHostToken × List (List ProjectedHostToken)
abbrev State_projectedHostFactorTapes := prodBitEncoding Tape Factors
abbrev ProjectedHostFactorTapes.Stack := listBitEncoding State_projectedHostFactorTapes
abbrev Input_projectedHostFactorTapes := prodBitEncoding Stack Token
abbrev ProjectedHostFactorTapes.LeafData := prodBitEncoding Leaf Choices
abbrev ProjectedHostFactorTapes.StripData := prodBitEncoding N_projectedHostFactorTapes Choices
abbrev ProductData := prodBitEncoding U_projectedHostFactorTapes Choices

def tokenKind (leaf strip product : Bool) : Program ProjectedHostToken Bool Token B_projectedHostFactorTapes :=
  twoWaySumProgram (constant LeafData B_projectedHostFactorTapes leaf) (twoWaySumProgram (constant StripData B_projectedHostFactorTapes strip)
      (constant ProductData B_projectedHostFactorTapes product))

def factorStepProgram : Program (List Packed × ProjectedHostToken) (List Packed) Input_projectedHostFactorTapes Stack := by
  let stack := projectFirst Stack Token
  let token := projectSecond Stack Token
  let literal := (singletonFramedList Token).comp token
  let pick (i : ℕ) := (selectFramedListGetD State_projectedHostFactorTapes ([],[])).comp ((constant Input_projectedHostFactorTapes N_projectedHostFactorTapes i).fanout stack)
  let finish := (Program.identity Tape).fanout (singletonFramedList Tape)
  let child := pick 0
  let first := pick 1
  let oldTape := (projectFirst Tape Factors).comp child
  let firstTape := (projectFirst Tape Factors).comp first
  let paste := appendFramedList Token
  let unary := finish.comp (paste.comp (oldTape.fanout literal))
  let binaryTape := paste.comp ((paste.comp (firstTape.fanout oldTape)).fanout literal)
  let binaryFactors := (appendFramedList Tape).comp (((projectSecond Tape Factors).comp first).fanout
    ((projectSecond Tape Factors).comp child))
  let binary := binaryTape.fanout binaryFactors
  let push (row : Program (List Packed × ProjectedHostToken) Packed Input_projectedHostFactorTapes State_projectedHostFactorTapes) (popped : ℕ) :=
    (consFramedList State_projectedHostFactorTapes).comp (row.fanout ((dropPrefixFramedList State_projectedHostFactorTapes popped).comp stack))
  let found (need : ℕ) := lessThan.comp ((constant Input_projectedHostFactorTapes N_projectedHostFactorTapes need).fanout ((lengthFramedList State_projectedHostFactorTapes).comp stack))
  let update (row : Program (List Packed × ProjectedHostToken) Packed Input_projectedHostFactorTapes State_projectedHostFactorTapes) (i : ℕ) :=
    (selectByBool Stack).comp ((found i).fanout ((push row (i+1)).fanout stack))
  let operate := (selectByBool Stack).comp (((tokenKind false true false).comp token).fanout
    ((update unary 0).fanout (update binary 1)))
  exact (selectByBool Stack).comp (((tokenKind true false false).comp token).fanout
    ((push (finish.comp literal) 0).fanout operate))

/-- Read the literal full factor tapes in order in polynomial
time. The retained stack is paid by the framed source tape. -/
def projectedHostFactorTapesProgram : Program (List ProjectedHostToken) (List (List ProjectedHostToken)) Tape Factors :=
  (projectSecond Tape Factors).comp ((selectFramedListGetD State_projectedHostFactorTapes ([],[])).comp
    ((constant Tape N_projectedHostFactorTapes 0).fanout (cappedRecordStackProgram Token State_projectedHostFactorTapes factorStepProgram (2*(8+2)) (2+1))))

end SymPlGH.Record
