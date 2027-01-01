module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrinted
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderFold
public import SymPlGH.Bridge.Challenge.ChallengeClosedPortTableUniform
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical incidence-row degrees and copy gadgets

The public raw incidence code contains one framed left row per
variable and one framed port per occurrence. These machines count
each row's physical port frames in unary, then apply the uniform
fixed-palette copy-spider printer to every row. Empty rows print the
isolated-variable one-port seed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

abbrev BooleanCSPFixedCopyIncidencePrinter.N := natBitEncoding
open BooleanCSPFixedCopyIncidencePrinter
abbrev BooleanCSPFixedCopyIncidencePrinter.U := unaryNatBitEncoding
abbrev BooleanCSPFixedCopyIncidencePrinter.NL := listBitEncoding N
abbrev BooleanCSPFixedCopyIncidencePrinter.UNL := listBitEncoding U
abbrev FR := flatRowEncoding
abbrev FRS := listBitEncoding FR

/-- Read one incidence row's physically framed occurrence count. -/
noncomputable def flatCopyRowDegreeProgram :
    Program FlatRow ℕ FR U :=
  (framedListLengthUnary N).comp (projectSecond N NL)

/-- The row degree program returns the number of ports of a row. -/
@[simp] theorem flatCopyRowDegreeProgram_run (row : FlatRow) :
    flatCopyRowDegreeProgram.run row = row.2.length := rfl

/-- Print all local occurrence degrees in variable-row order. -/
noncomputable def flatCopyRowsDegreesProgram :
    Program (List FlatRow) (List ℕ) FRS UNL :=
  mapFramedList flatCopyRowDegreeProgram

/-- The rows degrees program lists the number of ports of each row. -/
@[simp] theorem flatCopyRowsDegreesProgram_run
    (rows : List FlatRow) :
    flatCopyRowsDegreesProgram.run rows =
      rows.map fun row => row.2.length := by
  simp [flatCopyRowsDegreesProgram]

/-- Extract the source-paid left row list from the complete public
raw-code word. The dependent edge-index proofs carry no bytes. -/
noncomputable def rawCodeLeftFlatRowsProgram :
    Program RawCode (List FlatRow) rawCodeBitEncoding FRS where
  run code :=
    ((projectFirst FRS FRS).comp
      (projectSecond N flatSidesEncoding)).run
        (flattenCode code)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode =>
        ((projectFirst FRS FRS).comp
          (projectSecond N flatSidesEncoding)).run
            (flattenCode code))
      (raw := ((projectFirst FRS FRS).comp
        (projectSecond N flatSidesEncoding)).outputSize)
    · exact flattenCode_encode_eq
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode =>
        ((projectFirst FRS FRS).comp
          (projectSecond N flatSidesEncoding)).run
            (flattenCode code))
      (raw := ((projectFirst FRS FRS).comp
        (projectSecond N flatSidesEncoding)).polytime)
    · exact flattenCode_encode_eq
    · intro _; rfl

/-- The left rows program prints the flattened left rows of a raw code. -/
@[simp] theorem rawCodeLeftFlatRowsProgram_run (code : RawCode) :
    rawCodeLeftFlatRowsProgram.run code =
      code.left.map flattenRow := rfl

/-- Count every variable's occurrences directly from physical public
left-port rows, with a unary output count per variable. -/
noncomputable def rawCodeCopyDegreesProgram :
    Program RawCode (List ℕ) rawCodeBitEncoding UNL :=
  flatCopyRowsDegreesProgram.comp rawCodeLeftFlatRowsProgram

/-- The copy degrees program lists the number of ports of each left row. -/
@[simp] theorem rawCodeCopyDegreesProgram_run (code : RawCode) :
    rawCodeCopyDegreesProgram.run code =
      code.left.map fun row => row.ports.length := by
  simp [rawCodeCopyDegreesProgram, flattenRow,
    List.map_map, Function.comp_def]

variable {K : Type} [Field K]
    (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

/-- Print one complete fixed-palette copy-spider code per physically
stored variable row, in the public row order. -/
noncomputable def rawCodeCopySpidersProgram :
    Program RawCode (List (PositiveAnyWidthGadget K 2))
      rawCodeBitEncoding
      (listBitEncoding
        (positiveAnyWidthGadgetBitEncoding signatureEncoding)) :=
  (mapFramedList
    (unaryPrintedSpiderProgram palette resource
      signatureEncoding)).comp rawCodeCopyDegreesProgram

/-- The spiders program lists the copy spider of each left row. -/
@[simp] theorem rawCodeCopySpidersProgram_run (code : RawCode) :
    (rawCodeCopySpidersProgram palette resource
      signatureEncoding).run code =
      code.left.map fun row =>
        printedSpiderState palette resource row.ports.length := by
  simp only [rawCodeCopySpidersProgram, Program.comp_run,
    mapFramedList_run, rawCodeCopyDegreesProgram_run,
    List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro row _
  exact unaryPrintedSpiderProgram_run palette resource
    signatureEncoding row.ports.length

end SymPlGH.Bridge
