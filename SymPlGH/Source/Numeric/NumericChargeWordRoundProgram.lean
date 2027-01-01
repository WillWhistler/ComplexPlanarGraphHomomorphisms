module

public import SymPlGH.Source.Numeric.NumericChargeWordStepProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant

/-!
# One source-paid simultaneous symbolic charge-word round

The retained numeric word table, root identifier and physical marker
row are shared across all public dart rows. Each nonroot row performs
one capped child-word substitution; a root row prints the empty word.
The output word count is the number of supplied rows, and every word
has at most as many letters as the marker row has frames.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericChargeWordRoundProgram.N := natBitEncoding
open NumericChargeWordRoundProgram
abbrev NumericChargeWordRoundProgram.LN := listBitEncoding N
abbrev NumericChargeWordRoundProgram.LLN := listBitEncoding LN
abbrev NumericChargeWordRoundProgram.Row := List ℕ × ℕ
abbrev NumericChargeWordRoundProgram.RowEncoding := prodBitEncoding LN N
abbrev NumericChargeWordRoundProgram.Fixed := (List (List ℕ) × ℕ) × List ℕ
abbrev NumericChargeWordRoundProgram.FixedEncoding :=
  prodBitEncoding (prodBitEncoding LLN N) LN
abbrev NumericChargeWordRoundProgram.ClientEncoding :=
  prodBitEncoding FixedEncoding RowEncoding

/-- One root-aware capped word update from a physical child-ID row. -/
noncomputable def numericChargeWordRootedClient :
    Program (Fixed × Row) (List ℕ) ClientEncoding LN := by
  let fixed : Program _ _ ClientEncoding FixedEncoding :=
    projectFirst FixedEncoding RowEncoding
  let row : Program _ _ ClientEncoding RowEncoding :=
    projectSecond FixedEncoding RowEncoding
  let tableAndRoot : Program _ _ ClientEncoding
      (prodBitEncoding LLN N) :=
    (projectFirst (prodBitEncoding LLN N) LN).comp fixed
  let table : Program _ _ ClientEncoding LLN :=
    (projectFirst LLN N).comp tableAndRoot
  let root : Program _ _ ClientEncoding N :=
    (projectSecond LLN N).comp tableAndRoot
  let markers : Program _ _ ClientEncoding LN :=
    (projectSecond (prodBitEncoding LLN N) LN).comp fixed
  let children : Program _ _ ClientEncoding LN :=
    (projectFirst LN N).comp row
  let vertex : Program _ _ ClientEncoding N :=
    (projectSecond LN N).comp row
  let word : Program _ _ ClientEncoding LN :=
    numericChargeWordStepCappedProgram.comp
      (((table.fanout children).fanout vertex).fanout markers)
  let isRoot : Program _ _ ClientEncoding boolBitEncoding :=
    equal.comp (vertex.fanout root)
  let empty : Program _ _ ClientEncoding LN :=
    constant ClientEncoding LN []
  exact (selectByBool LN).comp
    (isRoot.fanout (empty.fanout word))

/-- The client writes the empty word at the root; at any other vertex it writes the words of the
    children in reverse order followed by the vertex, truncated to the marker count. -/
@[simp] theorem numericChargeWordRootedClient_run
    (table : List (List ℕ)) (root : ℕ)
    (markers children : List ℕ) (vertex : ℕ) :
    numericChargeWordRootedClient.run
      (((table, root), markers), (children, vertex)) =
    if vertex = root then [] else
      (((children.reverse.map fun child =>
        table[child]?.getD []).flatten) ++ [vertex]).take
          markers.length := by
  simp [numericChargeWordRootedClient]

/-- Update every public dart row while retaining the complete source
table and the physical cap markers. -/
noncomputable def numericChargeWordRoundProgram :
    Program (Fixed × List Row) (List (List ℕ))
      (prodBitEncoding FixedEncoding
        (listBitEncoding RowEncoding)) LLN :=
  retainedWordRow numericChargeWordRootedClient

/-- One round gives the root an empty word and every other row the reversed children's words
    followed by its vertex, truncated to the marker count. -/
@[simp] theorem numericChargeWordRoundProgram_run
    (table : List (List ℕ)) (root : ℕ)
    (markers : List ℕ) (rows : List Row) :
    numericChargeWordRoundProgram.run
      (((table, root), markers), rows) =
    rows.map fun row =>
      if row.2 = root then [] else
        (((row.1.reverse.map fun child =>
          table[child]?.getD []).flatten) ++ [row.2]).take
            markers.length := by
  simp [numericChargeWordRoundProgram]

end SymPlGH.Source
