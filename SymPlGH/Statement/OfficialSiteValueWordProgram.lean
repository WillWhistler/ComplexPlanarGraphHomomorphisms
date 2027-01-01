module

public import SymPlGH.Statement.FixedPaletteTupleValueProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.EncodingTransport

/-!
# Official local field values from a physical assignment word

The input pays for the complete raw code and a framed numeric edge-label
word. Each vertex scans its physical ports, reads the indicated edge
labels, and looks up the fixed palette value. On a well-formed official
code and a typed assignment word, the result is the exact ordered list
of local field values. The producer is total on malformed source words.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev OfficialSiteValueWordProgram.N := natBitEncoding
open OfficialSiteValueWordProgram
abbrev OfficialSiteValueWordProgram.LN := listBitEncoding N
abbrev OfficialSiteValueWordProgram.R := numericRowBitEncoding
abbrev OfficialSiteValueWordProgram.LR := listBitEncoding R
noncomputable abbrev OfficialSiteValueWordProgram.FV (P : Presentation d) :=
  listBitEncoding P.bitEncoding

/-- Read the edge labels at a physical row's ordered ports. -/
def numericRowPortValues (assignment : List ℕ)
    (row : NumericRow) : List ℕ :=
  row.2.map fun port => assignment[port]?.getD 0

/-- Source-paid port scan with a retained assignment word. -/
noncomputable def numericRowPortValuesProgram :
    Program (List ℕ × NumericRow) (List ℕ)
      (prodBitEncoding LN R) LN := by
  let assignment : Program _ (List ℕ)
      (prodBitEncoding LN R) LN := projectFirst LN R
  let row : Program _ NumericRow
      (prodBitEncoding LN R) R := projectSecond LN R
  let ports : Program _ (List ℕ)
      (prodBitEncoding LN R) LN :=
    (projectSecond N LN).comp row
  let readPort : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding LN N) N :=
    (selectFramedListGetD N 0).comp (swapProduct LN N)
  exact (retainedWordRow readPort).comp
    (assignment.fanout ports)

/-- Running `numericRowPortValuesProgram` on `(assignment, row)` returns `numericRowPortValues
    assignment row`. -/
@[simp] theorem numericRowPortValuesProgram_run
    (assignment : List ℕ) (row : NumericRow) :
    numericRowPortValuesProgram.run (assignment, row) =
      numericRowPortValues assignment row := by
  simp [numericRowPortValuesProgram, numericRowPortValues]

/-- One physical row's field value using the fixed palette table. -/
noncomputable def Presentation.numericRowSiteValueProgram
    (side : List (Signature P.K d)) :
    Program (List ℕ × NumericRow) P.K
      (prodBitEncoding LN R) P.bitEncoding := by
  let row : Program _ NumericRow (prodBitEncoding LN R) R :=
    projectSecond LN R
  let label : Program _ ℕ (prodBitEncoding LN R) N :=
    (projectFirst N LN).comp row
  exact (P.paletteTupleValueProgram side).comp
    (label.fanout numericRowPortValuesProgram)

/-- Running `P.numericRowSiteValueProgram` on `(assignment, row)` returns
    `(P.paletteTupleValueProgram side).run (row.1, numericRowPortValues assignment row)`. -/
@[simp] theorem Presentation.numericRowSiteValueProgram_run
    (side : List (Signature P.K d))
    (assignment : List ℕ) (row : NumericRow) :
    (P.numericRowSiteValueProgram side).run (assignment, row) =
      (P.paletteTupleValueProgram side).run
        (row.1, numericRowPortValues assignment row) := by
  simp [numericRowSiteValueProgram]

/-- Ordered site values on one physical shore. -/
noncomputable def Presentation.numericSideSiteValuesProgram
    (side : List (Signature P.K d)) :
    Program (List ℕ × List NumericRow) (List P.K)
      (prodBitEncoding LN LR) (FV P) :=
  retainedWordRow (P.numericRowSiteValueProgram side)

/-- The side values program returns, for each row, the palette tuple value of its label at the
    assigned values of its ports. -/
@[simp] theorem Presentation.numericSideSiteValuesProgram_run
    (side : List (Signature P.K d))
    (assignment : List ℕ) (rows : List NumericRow) :
    (P.numericSideSiteValuesProgram side).run
      (assignment, rows) =
      rows.map fun row =>
        (P.paletteTupleValueProgram side).run
          (row.1, numericRowPortValues assignment row) := by
  simp [numericSideSiteValuesProgram]

/-- Both physical shores, retaining their official left-then-right
order. -/
noncomputable def Presentation.numericCodeSiteValuesProgram :
    Program (NumericCode × List ℕ) (List P.K)
      (prodBitEncoding numericCodeBitEncoding LN) (FV P) := by
  let In := prodBitEncoding numericCodeBitEncoding LN
  let code : Program _ NumericCode In numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding LN
  let assignment : Program _ (List ℕ) In LN :=
    projectSecond numericCodeBitEncoding LN
  let leftRows : Program _ (List NumericRow) In LR :=
    (numericSideProgram false).comp code
  let rightRows : Program _ (List NumericRow) In LR :=
    (numericSideProgram true).comp code
  let left : Program _ (List P.K) In (FV P) :=
    (P.numericSideSiteValuesProgram P.palette.left).comp
      (assignment.fanout leftRows)
  let right : Program _ (List P.K) In (FV P) :=
    (P.numericSideSiteValuesProgram P.palette.right).comp
      (assignment.fanout rightRows)
  exact (appendFramedList P.bitEncoding).comp
    (left.fanout right)

/-- The code values program lists the left and then right site values. -/
@[simp] theorem Presentation.numericCodeSiteValuesProgram_run
    (code : NumericCode) (assignment : List ℕ) :
    P.numericCodeSiteValuesProgram.run (code, assignment) =
      ((code.2.1.map fun row =>
        (P.numericRowSiteValueProgram P.palette.left).run
          (assignment, row)) ++
       (code.2.2.map fun row =>
        (P.numericRowSiteValueProgram P.palette.right).run
          (assignment, row))) := by
  simp [numericCodeSiteValuesProgram, numericSideProgram]

/-- The uniform TM2 printer on the official raw-code bytes and a
physical edge-label word. -/
noncomputable def Presentation.rawCodeSiteValuesProgram :
    Program (RawCode × List ℕ) (List P.K)
      (prodBitEncoding rawCodeBitEncoding LN) (FV P) where
  run := fun input =>
    P.numericCodeSiteValuesProgram.run
      (input.1.toNumeric, input.2)
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := fun input : RawCode × List ℕ =>
        (input.1.toNumeric, input.2))
      (function := fun input : RawCode × List ℕ =>
        P.numericCodeSiteValuesProgram.run
          (input.1.toNumeric, input.2))
      (by
        intro input
        rcases input with ⟨code, labels⟩
        change productFirstFrame
            (numericCodeBitEncoding.encode code.toNumeric) ++
            LN.encode labels =
          productFirstFrame (rawCodeBitEncoding.encode code) ++
            LN.encode labels
        rw [rawCode_toNumeric_encode])
      (fun _ => rfl)
      P.numericCodeSiteValuesProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := fun input : RawCode × List ℕ =>
        (input.1.toNumeric, input.2))
      (function := fun input : RawCode × List ℕ =>
        P.numericCodeSiteValuesProgram.run
          (input.1.toNumeric, input.2))
      (by
        intro input
        rcases input with ⟨code, labels⟩
        change productFirstFrame
            (numericCodeBitEncoding.encode code.toNumeric) ++
            LN.encode labels =
          productFirstFrame (rawCodeBitEncoding.encode code) ++
            LN.encode labels
        rw [rawCode_toNumeric_encode])
      (fun _ => rfl)
      P.numericCodeSiteValuesProgram.polytime

/-- Running `P.rawCodeSiteValuesProgram` on `(code, assignment)` returns
    `P.numericCodeSiteValuesProgram.run (code.toNumeric, assignment)`. -/
@[simp] theorem Presentation.rawCodeSiteValuesProgram_run
    (code : RawCode) (assignment : List ℕ) :
    P.rawCodeSiteValuesProgram.run (code, assignment) =
      P.numericCodeSiteValuesProgram.run
        (code.toNumeric, assignment) := rfl

end SymPlGH.Statement
