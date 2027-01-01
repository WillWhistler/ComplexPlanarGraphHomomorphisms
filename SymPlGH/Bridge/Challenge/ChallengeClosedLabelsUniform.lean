module

public import SymPlGH.Bridge.Challenge.ChallengeClosedPortTableUniform
public import SymPlGH.Complexity.Structured.Constant

/-!
# A uniform machine for the closed diagram's vertex labels

Each raw row contributes its palette label together with a fixed side tag.
The program projects labels from flat row bytes, pairs them with a constant
Boolean, maps over each side, and appends the two lists. Exact flat-code
encoding equality yields one TM2 on all dependent raw codes.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedLabelsUniform

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open ClosedPortTableUniform

/-- The bit encoding of `Bool × ℕ`, as pairs of `boolBitEncoding` and `natBitEncoding`. -/
def labelEncoding : BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding

/-- The program computing the label of a flat row on a side. -/
noncomputable def flatRowProgram (side : Bool) :
    Program FlatRow (Bool × ℕ)
      flatRowEncoding labelEncoding :=
  (constant flatRowEncoding boolBitEncoding side).fanout
    (projectFirst natBitEncoding
      (listBitEncoding natBitEncoding))

/-- The program computing the labels of the rows of a side. -/
noncomputable def flatSideProgram (side : Bool) :
    Program (List FlatRow) (List (Bool × ℕ))
      (listBitEncoding flatRowEncoding)
      (listBitEncoding labelEncoding) :=
  mapFramedList (flatRowProgram side)

/-- The program computing the labels of the rows of both sides, left first. -/
noncomputable def flatSidesProgram :
    Program (List FlatRow × List FlatRow)
      (List (Bool × ℕ))
      flatSidesEncoding
      (listBitEncoding labelEncoding) :=
  (appendFramedList labelEncoding).comp
    (Program.parallel (flatSideProgram false)
      (flatSideProgram true))

/-- The polynomial-time program sending `(flattenCode code)` to `closedRawLabelRows code`. -/
noncomputable def flatCodeProgram :
    Program (ℕ × (List FlatRow × List FlatRow))
      (List (Bool × ℕ))
      flatCodeEncoding
      (listBitEncoding labelEncoding) :=
  flatSidesProgram.comp
    (projectSecond natBitEncoding flatSidesEncoding)

private theorem flatRowProgram_flattenRow {e : ℕ}
    (side : Bool) (row : Row e) :
    (flatRowProgram side).run (flattenRow row) =
      (side, row.label) := by
  rfl

/-- The label program computes the vertex label rows of the closed shape from the flattened code. -/
theorem flatCodeProgram_run (code : RawCode) :
    flatCodeProgram.run (flattenCode code) =
      closedRawLabelRows code := by
  change (code.left.map flattenRow).map
      (fun row => (flatRowProgram false).run row) ++
    (code.right.map flattenRow).map
      (fun row => (flatRowProgram true).run row) =
    closedRawLabelRows code
  simp [closedRawLabelRows, List.map_map,
    Function.comp_def, flatRowProgram_flattenRow]

/-- One standard TM2 computes the complete ordered side-tag and palette
label list from arbitrary dependent `RawCode` inputs. -/
noncomputable def program :
    Program RawCode (List (Bool × ℕ))
      rawCodeBitEncoding
      (listBitEncoding labelEncoding) where
  run := closedRawLabelRows
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := closedRawLabelRows)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := closedRawLabelRows)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.polytime

end SymPlGH.Bridge.ClosedLabelsUniform
