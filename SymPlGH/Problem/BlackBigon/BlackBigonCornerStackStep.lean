module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStack
public import SymPlGH.Problem.Projected.ProjectedHostCornerReopening
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Write one exact corner path frame on the two partial tapes

The frame reads the original parent and, for a product, its
entire placed sibling. Its output keeps the original parent
choices and allocates two new visits when the parent is a strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackBigonCornerStackStep := natBitEncoding
abbrev B_blackBigonCornerStackStep := boolBitEncoding
abbrev U_blackBigonCornerStackStep := unitBitEncoding
abbrev BlackBigonCornerStackStep.Tape := listBitEncoding projectedHostTokenBits
open BlackBigonCornerStackStep
abbrev BlackBigonCornerStackStep.Hints := listBitEncoding U_blackBigonCornerStackStep
abbrev BlackBigonCornerStackStep.Leaf := prodBitEncoding (optionBitEncoding projectedHostLeafBits) Hints
abbrev BlackBigonCornerStackStep.Unary := prodBitEncoding N_blackBigonCornerStackStep Hints
abbrev BlackBigonCornerStackStep.Binary := prodBitEncoding U_blackBigonCornerStackStep Hints
abbrev BlackBigonCornerStackStep.Product := prodBitEncoding B_blackBigonCornerStackStep (prodBitEncoding Tape Hints)
abbrev BlackBigonCornerStackStep.Visit := prodBitEncoding N_blackBigonCornerStackStep N_blackBigonCornerStackStep
abbrev BlackBigonCornerStackStep.Visits := listBitEncoding Visit
abbrev BlackBigonCornerStackStep.Arcs := prodBitEncoding Tape Tape

/-- A frame of a corner path: a hole or a strip visit. -/
abbrev BlackBigonStackFrame := (ℕ × List Unit) ⊕ (Bool × (List ProjectedHostToken × List Unit))
/-- The bit encoding of `BlackBigonStackFrame`, as the sum of `Unary` and `Product`. -/
abbrev blackBigonStackFrameBits : BitEncoding BlackBigonStackFrame := sumBitEncoding Unary Product

/-- The state of the corner path writer: a counter and the two partial tapes. -/
abbrev BlackBigonStackState := ℕ × ((List ProjectedHostToken × List ProjectedHostToken) × List (ℕ × ℕ))
/-- The bit encoding of `BlackBigonStackState`. -/
abbrev blackBigonStackStateBits : BitEncoding BlackBigonStackState := prodBitEncoding N_blackBigonCornerStackStep (prodBitEncoding Arcs Visits)

abbrev State_blackBigonCornerStackStep := blackBigonStackStateBits

def stackParentHintsProgram : Program ProjectedHostToken (List Unit) projectedHostTokenBits Hints :=
  twoWaySumProgram (projectSecond (optionBitEncoding projectedHostLeafBits) Hints)
    (twoWaySumProgram (projectSecond N_blackBigonCornerStackStep Hints) (projectSecond U_blackBigonCornerStackStep Hints))

/-- Copy the original sibling and all the original parent hints. -/
def blackBigonStackFrameProgram :
    Program (List ProjectedHostToken × ProjectedHostPositionedStep) BlackBigonStackFrame
      (prodBitEncoding Tape projectedHostPositionedStepBits) blackBigonStackFrameBits := by
  let sibling := prodBitEncoding B_blackBigonCornerStackStep projectedHostWindowBits
  let kind := sumBitEncoding N_blackBigonCornerStackStep sibling
  let source := projectFirst Tape projectedHostPositionedStepBits
  let positioned := projectSecond Tape projectedHostPositionedStepBits
  let index := (projectFirst N_blackBigonCornerStackStep kind).comp positioned
  let operator := (selectFramedListGetD projectedHostTokenBits (.inl (none,[]))).comp (index.fanout source)
  let hints := stackParentHintsProgram.comp operator
  let row := (projectSecond N_blackBigonCornerStackStep kind).comp positioned
  let address := (twoWaySumProgram (Program.identity N_blackBigonCornerStackStep) (constant sibling N_blackBigonCornerStackStep 0)).comp row
  let ends := (twoWaySumProgram (constant N_blackBigonCornerStackStep sibling (false,0,0)) (Program.identity sibling)).comp row
  let isUnary := (twoWaySumProgram (constant N_blackBigonCornerStackStep B_blackBigonCornerStackStep true) (constant sibling B_blackBigonCornerStackStep false)).comp row
  let side := (projectFirst B_blackBigonCornerStackStep projectedHostWindowBits).comp ends
  let span := (projectSecond B_blackBigonCornerStackStep projectedHostWindowBits).comp ends
  let atSibling := projectedHostWindowProgram.comp (span.fanout source)
  let unary := (sumInl Unary Product).comp (address.fanout hints)
  let binary := (sumInr Unary Product).comp (side.fanout (atSibling.fanout hints))
  exact (selectByBool blackBigonStackFrameBits).comp (isUnary.fanout (unary.fanout binary))

/-- Write one frame on the two partial tapes. -/
def blackBigonStackStateStep (state : BlackBigonStackState) : BlackBigonStackFrame → BlackBigonStackState
  | .inl (address,hints) =>
    let fresh := state.1+2*state.2.2.length
    (state.1,(state.2.1.1 ++ [.inr (.inl (fresh,hints))],
      state.2.1.2 ++ [.inr (.inl (fresh+1,hints))]),state.2.2 ++ [(address,fresh)])
  | .inr (right,sibling,hints) =>
    if right then (state.1,(sibling ++ state.2.1.1 ++ [.inr (.inr ((),hints))],state.2.1.2),state.2.2)
    else (state.1,(state.2.1.1,state.2.1.2 ++ sibling ++ [.inr (.inr ((),hints))]),state.2.2)

abbrev BlackBigonCornerStackStep.Frame := blackBigonStackFrameBits
abbrev Input_blackBigonCornerStackStep := prodBitEncoding State_blackBigonCornerStackStep Frame

/-- The processed frame writes only its two original-order
operands and the source request for its new cut, if any. -/
def blackBigonStackStateStepProgram : Program (BlackBigonStackState × BlackBigonStackFrame) BlackBigonStackState Input_blackBigonCornerStackStep
    State_blackBigonCornerStackStep := by
  let state := projectFirst State_blackBigonCornerStackStep Frame
  let first := (projectFirst N_blackBigonCornerStackStep (prodBitEncoding Arcs Visits)).comp state
  let before := (projectSecond N_blackBigonCornerStackStep (prodBitEncoding Arcs Visits)).comp state
  let arcs := (projectFirst Arcs Visits).comp before
  let requests := (projectSecond Arcs Visits).comp before
  let left := (projectFirst Tape Tape).comp arcs
  let right := (projectSecond Tape Tape).comp arcs
  let frame := projectSecond State_blackBigonCornerStackStep Frame
  let unary := (twoWaySumProgram (Program.identity Unary) (constant Product Unary (0,[]))).comp frame
  let address := (projectFirst N_blackBigonCornerStackStep Hints).comp unary
  let unaryHints := (projectSecond N_blackBigonCornerStackStep Hints).comp unary
  let two := constant Input_blackBigonCornerStackStep N_blackBigonCornerStackStep 2
  let fresh := add.comp (first.fanout (multiplication.comp (two.fanout ((lengthFramedList Visit).comp requests))))
  let freshAfter := successor.comp fresh
  let writeUnary := (sumInr Leaf (sumBitEncoding Unary Binary)).comp (sumInl Unary Binary)
  let emit (whereAt : Program (BlackBigonStackState × BlackBigonStackFrame) ℕ Input_blackBigonCornerStackStep N_blackBigonCornerStackStep) :=
    (singletonFramedList projectedHostTokenBits).comp (writeUnary.comp (whereAt.fanout unaryHints))
  let append := appendFramedList projectedHostTokenBits
  let newLeft := append.comp (left.fanout (emit fresh))
  let newRight := append.comp (right.fanout (emit freshAfter))
  let newVisit := (singletonFramedList Visit).comp (address.fanout fresh)
  let newRequests := (appendFramedList Visit).comp (requests.fanout newVisit)
  let stripe := first.fanout ((newLeft.fanout newRight).fanout newRequests)
  let product := (twoWaySumProgram (constant Unary Product (false,[],[])) (Program.identity Product)).comp frame
  let side := (projectFirst B_blackBigonCornerStackStep (prodBitEncoding Tape Hints)).comp product
  let operand := (projectSecond B_blackBigonCornerStackStep (prodBitEncoding Tape Hints)).comp product
  let sibling := (projectFirst Tape Hints).comp operand
  let binaryHints := (projectSecond Tape Hints).comp operand
  let writeBinary := (sumInr Leaf (sumBitEncoding Unary Binary)).comp (sumInr Unary Binary)
  let token := (singletonFramedList projectedHostTokenBits).comp
    (writeBinary.comp ((constant Input_blackBigonCornerStackStep U_blackBigonCornerStackStep ()).fanout binaryHints))
  let join (a b : Program (BlackBigonStackState × BlackBigonStackFrame) (List ProjectedHostToken) Input_blackBigonCornerStackStep Tape) :=
    append.comp ((append.comp (a.fanout b)).fanout token)
  let atLeft := (join sibling left).fanout right
  let atRight := left.fanout (join right sibling)
  let updated := (selectByBool Arcs).comp (side.fanout (atLeft.fanout atRight))
  let pair := first.fanout (updated.fanout requests)
  let isUnary := (twoWaySumProgram (constant Unary B_blackBigonCornerStackStep true) (constant Product B_blackBigonCornerStackStep false)).comp frame
  exact (selectByBool State_blackBigonCornerStackStep).comp (isUnary.fanout (stripe.fanout pair))

set_option maxRecDepth 2350 in
/-- The stack state step program performs one black-bigon stack state step. -/
theorem blackBigonStackStateStepProgram_run (state : BlackBigonStackState) (frame : BlackBigonStackFrame) :
    blackBigonStackStateStepProgram.run (state,frame) = blackBigonStackStateStep state frame := by
  rcases frame with ⟨address,hints⟩ | ⟨side,sibling,hints⟩
  · rfl
  · cases side <;> rfl

end SymPlGH.Record
