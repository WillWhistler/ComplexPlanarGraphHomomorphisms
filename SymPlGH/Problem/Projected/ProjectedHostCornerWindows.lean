module

public import SymPlGH.Problem.Projected.ProjectedHostCornerProgram
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# Read whole siblings at a projected host corner

Each step keeps the enclosing node at its original postorder
position. A product sibling is read as one complete window of
the same tape. At a unary node the whole registered strip is
read at its unchanged address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The start and the width of a subtree in the framed postorder. -/
abbrev ProjectedHostWindow := ℕ × ℕ

/-- The original parent instruction index, with the strip
address or the selected side and whole sibling window. -/
abbrev ProjectedHostPositionedStep := ℕ × (ℕ ⊕ (Bool × ProjectedHostWindow))

/-- The bit encoding of `ProjectedHostWindow`, as pairs of `natBitEncoding` and `natBitEncoding`. -/
abbrev projectedHostWindowBits : BitEncoding ProjectedHostWindow :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- The bit encoding of `ProjectedHostPositionedStep`. -/
abbrev projectedHostPositionedStepBits : BitEncoding ProjectedHostPositionedStep :=
  prodBitEncoding natBitEncoding (sumBitEncoding natBitEncoding
    (prodBitEncoding boolBitEncoding projectedHostWindowBits))

/-- One step down from a host window: the child window and the positioned step taken. -/
def ProjectedHostCornerStep.descend (window : ProjectedHostWindow) :
    ProjectedHostCornerStep → ProjectedHostWindow × ProjectedHostPositionedStep
  | .inl strip => ((window.1,window.2-1),(window.1+window.2-1,.inl strip))
  | .inr (right,width) =>
    let sibling := min width (window.2-1)
    let child := window.2-1-sibling
    let next := if right then window.1+sibling else window.1
    let other := if right then window.1 else window.1+child
    ((next,child),(window.1+window.2-1,.inr (right,other,sibling)))

abbrev N_projectedHostCornerWindows := natBitEncoding
abbrev B_projectedHostCornerWindows := boolBitEncoding
abbrev W_projectedHostCornerWindows := projectedHostWindowBits
abbrev ProjectedHostCornerWindows.S := projectedHostCornerStepBits
open ProjectedHostCornerWindows
abbrev F_projectedHostCornerWindows := projectedHostPositionedStepBits
abbrev ProjectedHostCornerWindows.Sibling := prodBitEncoding B_projectedHostCornerWindows W_projectedHostCornerWindows
private abbrev Frame := sumBitEncoding N_projectedHostCornerWindows Sibling
abbrev Input_projectedHostCornerWindows := prodBitEncoding W_projectedHostCornerWindows S

/-- Read the next child address together with the untouched
operation and the width of its whole sibling. -/
def projectedHostCornerDescendProgram :
    Program (ProjectedHostWindow × ProjectedHostCornerStep) (ProjectedHostWindow × ProjectedHostPositionedStep)
      Input_projectedHostCornerWindows (prodBitEncoding W_projectedHostCornerWindows F_projectedHostCornerWindows) := by
  let span := projectFirst W_projectedHostCornerWindows S
  let frame := projectSecond W_projectedHostCornerWindows S
  let start := (projectFirst N_projectedHostCornerWindows N_projectedHostCornerWindows).comp span
  let width := (projectSecond N_projectedHostCornerWindows N_projectedHostCornerWindows).comp span
  let one := constant Input_projectedHostCornerWindows N_projectedHostCornerWindows 1
  let innerWidth := subtract.comp (width.fanout one)
  let op := subtract.comp ((add.comp (start.fanout width)).fanout one)
  let strip := (twoWaySumProgram (Program.identity N_projectedHostCornerWindows) (constant (prodBitEncoding B_projectedHostCornerWindows N_projectedHostCornerWindows) N_projectedHostCornerWindows 0)).comp frame
  let unary := (start.fanout innerWidth).fanout (op.fanout ((sumInl N_projectedHostCornerWindows Sibling).comp strip))
  let factor := (twoWaySumProgram (constant N_projectedHostCornerWindows (prodBitEncoding B_projectedHostCornerWindows N_projectedHostCornerWindows) (false,0))
    (Program.identity (prodBitEncoding B_projectedHostCornerWindows N_projectedHostCornerWindows))).comp frame
  let right := (projectFirst B_projectedHostCornerWindows N_projectedHostCornerWindows).comp factor
  let otherWidth := minNatural.comp (((projectSecond B_projectedHostCornerWindows N_projectedHostCornerWindows).comp factor).fanout innerWidth)
  let childWidth := subtract.comp (innerWidth.fanout otherWidth)
  let rightStart := add.comp (start.fanout otherWidth)
  let leftStart := add.comp (start.fanout childWidth)
  let next := (selectByBool N_projectedHostCornerWindows).comp (right.fanout (rightStart.fanout start))
  let other := (selectByBool N_projectedHostCornerWindows).comp (right.fanout (start.fanout leftStart))
  let parent := op.fanout ((sumInr N_projectedHostCornerWindows Sibling).comp (right.fanout (other.fanout otherWidth)))
  let product := (next.fanout childWidth).fanout parent
  let binary := (twoWaySumProgram (constant N_projectedHostCornerWindows B_projectedHostCornerWindows false) (constant (prodBitEncoding B_projectedHostCornerWindows N_projectedHostCornerWindows) B_projectedHostCornerWindows true)).comp frame
  exact (selectByBool (prodBitEncoding W_projectedHostCornerWindows F_projectedHostCornerWindows)).comp (binary.fanout (product.fanout unary))

/-- A sibling window is copied directly from the framed tape. -/
def projectedHostWindowProgram :
    Program (ProjectedHostWindow × List ProjectedHostToken) (List ProjectedHostToken)
      (prodBitEncoding W_projectedHostCornerWindows (listBitEncoding projectedHostTokenBits)) (listBitEncoding projectedHostTokenBits) := by
  let tape := listBitEncoding projectedHostTokenBits
  let span := projectFirst W_projectedHostCornerWindows tape
  let start := (projectFirst N_projectedHostCornerWindows N_projectedHostCornerWindows).comp span
  let width := (projectSecond N_projectedHostCornerWindows N_projectedHostCornerWindows).comp span
  let suffix := (dropVariableFramedList projectedHostTokenBits).comp (start.fanout (projectSecond W_projectedHostCornerWindows tape))
  exact (takeFramedList projectedHostTokenBits).comp (width.fanout suffix)

namespace ProjectedHostCornerContext

/-- The complete unmodified siblings in traversal order. -/
def siblings : ProjectedHostCornerContext → List ProjectedHostTree
  | .hole _ => []
  | .strip _ _ below => below.siblings
  | .leftFactor _ below right => right :: below.siblings
  | .rightFactor _ left below => left :: below.siblings

/-- A positioned step has its original parent on the tape at the recorded position. -/
def OriginalParent (tape : List ProjectedHostToken) (step : ProjectedHostPositionedStep) : Prop :=
  match step.2 with
  | .inl address => ∃ choices, tape[step.1]? = some (.inr (.inl (address,choices)))
  | .inr _ => ∃ choices, tape[step.1]? = some (.inr (.inr ((),choices)))

end ProjectedHostCornerContext
end SymPlGH.Record
