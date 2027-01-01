module

public import SymPlGH.Problem.AddressedPostorderBound
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Natural

/-!
# Take a measured window of an addressed postorder row

A complete referenced tape within the window stays at its original
owner address. A boundary through an entry copies only its measured
subinterval. The scan uses the original expanded offsets even when
two owners have identical tapes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.AddressedPostorder

open SymPlGH SymPlGH.Complexity.Structured

variable {Symbol : Type}

variable (symbolBits : BitEncoding Symbol)

abbrev AddressedPostorderWindow.N := natBitEncoding
open AddressedPostorderWindow
abbrev AddressedPostorderWindow.B := boolBitEncoding
local notation "Instruction" => sumBitEncoding symbolBits N
local notation "Row" => listBitEncoding Instruction
local notation "Tape" => listBitEncoding symbolBits
local notation "History" => listBitEncoding Tape
abbrev AddressedPostorderWindow.Bounds := prodBitEncoding N N
local notation "Context" => prodBitEncoding History (prodBitEncoding Row Bounds)
local notation "Entry" => prodBitEncoding N Instruction
local notation "Request" => prodBitEncoding Context Entry

def windowEntryProgram :
    Program ((List (List Symbol) × (List (Symbol ⊕ ℕ) × (ℕ × ℕ))) × (ℕ × (Symbol ⊕ ℕ)))
      (List (Symbol ⊕ ℕ)) Request Row := by
  let ctx := projectFirst Context Entry
  let source := (projectFirst History (prodBitEncoding Row Bounds)).comp ctx
  let input := (projectSecond History (prodBitEncoding Row Bounds)).comp ctx
  let row := (projectFirst Row Bounds).comp input
  let bounds := (projectSecond Row Bounds).comp input
  let start := (projectFirst N N).comp bounds
  let stop := (projectSecond N N).comp bounds
  let pair := projectSecond Context Entry
  let index := (projectFirst N Instruction).comp pair
  let entry := (projectSecond N Instruction).comp pair
  let single := (singletonFramedList Instruction).comp entry
  let preceding := (takeFramedList Instruction).comp (index.fanout row)
  let expand := resolveRowProgram symbolBits
  let offset := (lengthFramedList symbolBits).comp (expand.comp (source.fanout preceding))
  let tape := expand.comp (source.fanout single)
  let width := (lengthFramedList symbolBits).comp tape
  let lo := subtract.comp (start.fanout offset)
  let hi := subtract.comp (stop.fanout offset)
  let clipped := (dropVariableFramedList symbolBits).comp (lo.fanout
      ((takeFramedList symbolBits).comp (hi.fanout tape)))
  let literal := (mapFramedList (sumInl symbolBits N)).comp clipped
  let zero := constant Request N 0
  let whole := (lessThan.comp (offset.fanout start)).fanout
    ((lessThan.comp (stop.fanout (add.comp (offset.fanout width)))).fanout (lessThan.comp (zero.fanout width)))
  let keep := (ofFiniteDomain (prodBitEncoding B (prodBitEncoding B B)) B
    (fun x => !x.1 && !x.2.1 && x.2.2)).comp whole
  exact (selectByBool Row).comp (keep.fanout (single.fanout literal))

/-- Compute source offsets from the same table as the decoded row. -/
def windowRowProgram :
    Program (List (List Symbol) × (List (Symbol ⊕ ℕ) × (ℕ × ℕ))) (List (Symbol ⊕ ℕ)) Context Row :=
  let row := (projectFirst Row Bounds).comp (projectSecond History (prodBitEncoding Row Bounds))
  (flattenFramedList Instruction).comp ((indexedRetainedWordRow (windowEntryProgram symbolBits)).comp
    ((Program.identity Context).fanout row))

end SymPlGH.Record.AddressedPostorder
