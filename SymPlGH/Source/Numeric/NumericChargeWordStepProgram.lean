module

public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# One source-paid symbolic tree-charge word step

At a nonroot vertex, the recovered parent-edge word is the child
words in reverse physical child order, followed by the vertex letter.
The capped variant takes its word budget from a physically framed
marker row, so even malformed dependency tables have polynomially
bounded output at this step.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericChargeWordStepProgram.N := natBitEncoding
open NumericChargeWordStepProgram
abbrev NumericChargeWordStepProgram.LN := listBitEncoding N
abbrev NumericChargeWordStepProgram.LLN := listBitEncoding LN
abbrev NumericChargeWordStepProgram.Row := (List (List ℕ) × List ℕ) × ℕ
abbrev NumericChargeWordStepProgram.RowEncoding :=
  prodBitEncoding (prodBitEncoding LLN LN) N

/-- Substitute already computed child words in reverse physical
child order, then append the current vertex letter. -/
noncomputable def numericChargeWordStepProgram :
    Program Row (List ℕ) RowEncoding LN := by
  let tableAndChildren : Program _ _ RowEncoding
      (prodBitEncoding LLN LN) :=
    projectFirst (prodBitEncoding LLN LN) N
  let table : Program _ _ RowEncoding LLN :=
    (projectFirst LLN LN).comp tableAndChildren
  let children : Program _ _ RowEncoding LN :=
    (projectSecond LLN LN).comp tableAndChildren
  let vertex : Program _ _ RowEncoding N :=
    projectSecond (prodBitEncoding LLN LN) N
  let reverseChildren : Program _ _ RowEncoding LN :=
    (reverseFramedList N).comp children
  let childWords : Program _ _ RowEncoding LLN :=
    (gatherFramedList LN []).comp
      (table.fanout reverseChildren)
  let joined : Program _ _ RowEncoding LN :=
    (flattenFramedList N).comp childWords
  exact (appendSingletonFramedList N).comp
    (joined.fanout vertex)

/-- The step program concatenates the words of the reversed children and appends the vertex. -/
@[simp] theorem numericChargeWordStepProgram_run
    (table : List (List ℕ)) (children : List ℕ)
    (vertex : ℕ) :
    numericChargeWordStepProgram.run
      ((table, children), vertex) =
    ((children.reverse.map fun child =>
      table[child]?.getD []).flatten) ++ [vertex] := by
  simp [numericChargeWordStepProgram]

/-- Restrict each symbolic word to the length of a supplied physical
marker row. The cap is source paid, even if the numeric tables are
malformed or repeat child identifiers. -/
noncomputable def numericChargeWordStepCappedProgram :
    Program (Row × List ℕ) (List ℕ)
      (prodBitEncoding RowEncoding LN) LN := by
  let row : Program _ _ (prodBitEncoding RowEncoding LN)
      RowEncoding :=
    projectFirst RowEncoding LN
  let markers : Program _ _ (prodBitEncoding RowEncoding LN)
      LN :=
    projectSecond RowEncoding LN
  let word : Program _ _ (prodBitEncoding RowEncoding LN)
      LN :=
    numericChargeWordStepProgram.comp row
  let cap : Program _ _ (prodBitEncoding RowEncoding LN)
      N :=
    (lengthFramedList N).comp markers
  exact (takeFramedList N).comp (cap.fanout word)

/-- The capped step program truncates the step result to the marker count. -/
@[simp] theorem numericChargeWordStepCappedProgram_run
    (table : List (List ℕ)) (children : List ℕ)
    (vertex : ℕ) (markers : List ℕ) :
    numericChargeWordStepCappedProgram.run
      (((table, children), vertex), markers) =
    (((children.reverse.map fun child =>
      table[child]?.getD []).flatten) ++ [vertex]).take
        markers.length := by
  simp [numericChargeWordStepCappedProgram]

end SymPlGH.Source
