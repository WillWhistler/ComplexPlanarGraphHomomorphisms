module

public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# Costed selected-dart child lookup

The four source fields are the physical pairing row, vertex-ID row,
selected parent-dart row, and root ID. At one public dart the program
checks whether the opposite vertex selected this dart as its parent
edge. It is total on malformed rows and uses the standard-TM2 list
selector and binary equality programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity

abbrev NumericSelectedChild.N := natBitEncoding
open NumericSelectedChild
abbrev NumericSelectedChild.LN := listBitEncoding N
abbrev NumericSelectedChild.Rows := (List ℕ × List ℕ) × (List ℕ × ℕ)
abbrev NumericSelectedChild.RowsEncoding :=
  prodBitEncoding (prodBitEncoding LN LN)
    (prodBitEncoding LN N)
abbrev NumericSelectedChild.InputEncoding := prodBitEncoding RowsEncoding N

/-- Total numeric selection from the three physical tables. -/
def numericSelectedChildAt
    (input : Rows × ℕ) : Option ℕ :=
  let paired := input.1.1.1.getD input.2 0
  let child := input.1.1.2.getD paired 0
  if child ≠ input.1.2.2 ∧
      input.1.2.1.getD child 0 = input.2
    then some child else none

/-- Standard-TM2 program for one selected child, with all numeric
lookups paid by the physical source lists. -/
noncomputable def numericSelectedChildAtProgram :
    Program (Rows × ℕ) (Option ℕ)
      InputEncoding (optionBitEncoding N) := by
  let context : Program _ _ InputEncoding RowsEncoding :=
    projectFirst RowsEncoding N
  let dart : Program _ _ InputEncoding N :=
    projectSecond RowsEncoding N
  let pair_rows : Program _ _ InputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN)
      (prodBitEncoding LN N)).comp context
  let rootRows : Program _ _ InputEncoding
      (prodBitEncoding LN N) :=
    (projectSecond (prodBitEncoding LN LN)
      (prodBitEncoding LN N)).comp context
  let pairings : Program _ _ InputEncoding LN :=
    (projectFirst LN LN).comp pair_rows
  let vertexIds : Program _ _ InputEncoding LN :=
    (projectSecond LN LN).comp pair_rows
  let selectedDarts : Program _ _ InputEncoding LN :=
    (projectFirst LN N).comp rootRows
  let root : Program _ _ InputEncoding N :=
    (projectSecond LN N).comp rootRows
  let paired : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (dart.fanout pairings)
  let child : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (paired.fanout vertexIds)
  let selected : Program _ _ InputEncoding N :=
    (selectFramedListGetD N 0).comp
      (child.fanout selectedDarts)
  let notEqual : Program Bool Bool
      boolBitEncoding boolBitEncoding :=
    ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not
  let isNonroot : Program _ _ InputEncoding boolBitEncoding :=
    notEqual.comp (equal.comp (child.fanout root))
  let isSelected : Program _ _ InputEncoding boolBitEncoding :=
    equal.comp (selected.fanout dart)
  let both : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding (fun pair => pair.1 && pair.2)
  let accepted : Program _ _ InputEncoding boolBitEncoding :=
    both.comp (isNonroot.fanout isSelected)
  let present : Program _ _ InputEncoding
      (optionBitEncoding N) :=
    (optionSome N).comp child
  let absent : Program _ _ InputEncoding
      (optionBitEncoding N) :=
    constant InputEncoding (optionBitEncoding N) none
  exact (selectByBool (optionBitEncoding N)).comp
    (accepted.fanout (present.fanout absent))

/-- The program computes the selected child at the given dart. -/
@[simp] theorem numericSelectedChildAtProgram_run
    (rows : Rows) (dart : ℕ) :
    numericSelectedChildAtProgram.run (rows, dart) =
      numericSelectedChildAt (rows, dart) := by
  rcases rows with ⟨⟨pairings, vertexIds⟩,
    ⟨selectedDarts, root⟩⟩
  simp [numericSelectedChildAtProgram, numericSelectedChildAt,
    Bool.and_eq_true]

/-- Scan a physically framed row of darts against the retained
source tables, emitting selected child identifiers in row order. -/
noncomputable def numericSelectedChildrenOnRowProgram :
    Program (Rows × List ℕ) (List ℕ)
      (prodBitEncoding RowsEncoding LN) LN :=
  (compactOptionFramedList N 0).comp
    (retainedWordRow numericSelectedChildAtProgram)

/-- The program lists the selected children at the darts of the row, skipping darts without one. -/
@[simp] theorem numericSelectedChildrenOnRowProgram_run
    (rows : Rows) (darts : List ℕ) :
    numericSelectedChildrenOnRowProgram.run (rows, darts) =
      darts.filterMap fun dart => numericSelectedChildAt
        (rows, dart) := by
  simp [numericSelectedChildrenOnRowProgram,
    List.filterMap_map]

end SymPlGH.Complexity.Structured
