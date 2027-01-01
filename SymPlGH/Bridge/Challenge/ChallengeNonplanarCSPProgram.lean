module

public import SymPlGH.Bridge.Challenge.ChallengeNonplanarCSP
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard machine for the fixed-language CSP code

The proof-free numeric row representation has the same bytes as a
dependent public Holant row after erasing `Fin` bounds. A fixed natural
constant shifts the right-shore signature labels, then two framed lists
are appended. The first endpoint uses the compact binary variable-count
representation; a unary count requires the source-paid edge incidence
certificate and is handled separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Reinterpret the proof-free numeric row as a CSP occurrence. -/
def numericCSPConstraint (row : NumericRow) : RawConstraint :=
  ⟨row.1, row.2⟩

/-- A numeric row and its CSP constraint have the same encoding. -/
@[simp] theorem numericCSPConstraint_encode (row : NumericRow) :
    RawConstraint.bitEncoding.encode (numericCSPConstraint row) =
      numericRowBitEncoding.encode row := rfl

/-- Right-shore relabelling by the fixed size of the left palette block. -/
def numericRightCSPConstraint (leftCount : ℕ)
    (row : NumericRow) : RawConstraint :=
  ⟨leftCount + row.1, row.2⟩

/-- Proof-free specification of the fixed-language CSP translation. -/
def numericCSPOfCode (leftCount : ℕ)
    (code : NumericCode) : RawInstance :=
  { variableCount := code.1
    constraints := code.2.1.map numericCSPConstraint ++
      code.2.2.map (numericRightCSPConstraint leftCount) }

/-- Erasing finite-index witnesses before or after the CSP translation
gives the same raw numeric record, including nullary rows. -/
theorem numericCSPOfCode_toNumeric
    {K : Type} {d : ℕ}
    (palette : Palette K d) (code : RawCode) :
    numericCSPOfCode palette.left.length code.toNumeric =
      rawCSPOfCode palette code := by
  apply RawInstance.ext
  · rfl
  · simp only [numericCSPOfCode, RawCode.toNumeric, rawCSPOfCode,
      List.map_map, Function.comp_def]
    congr 1

/-- A total binary-natural row program adds a fixed left-palette count
to the label and copies the complete ordered scope. -/
noncomputable def numericRightCSPRowProgram (leftCount : ℕ) :
    Program NumericRow NumericRow
      numericRowBitEncoding numericRowBitEncoding := by
  let label := projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)
  let scope := projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)
  let shifted := add.comp
    ((constant numericRowBitEncoding natBitEncoding leftCount).fanout label)
  exact (shifted.fanout scope).transport
    (fun row : NumericRow => (leftCount + row.1, row.2))
    (fun row => by rcases row with ⟨index, ports⟩; simp [shifted, label, scope])

/-- The right row program shifts the label by the number of left signatures. -/
@[simp] theorem numericRightCSPRowProgram_run
    (leftCount : ℕ) (row : NumericRow) :
    (numericRightCSPRowProgram leftCount).run row =
      (leftCount + row.1, row.2) := rfl

/-- The identity word machine changes only the semantic type from a
numeric row pair to a raw CSP constraint record. -/
noncomputable def numericLeftCSPConstraintProgram :
    Program NumericRow RawConstraint
      numericRowBitEncoding RawConstraint.bitEncoding := by
  let raw := Program.identity numericRowBitEncoding
  exact {
    run := numericCSPConstraint
    outputSize := PolynomialOutputSize.transport_encoding
      id numericCSPConstraint
      (fun _ => rfl)
      (fun row => (numericCSPConstraint_encode row).symm)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id numericCSPConstraint
      (fun _ => rfl)
      (fun row => (numericCSPConstraint_encode row).symm)
      raw.polytime }

/-- A right row is shifted by the fixed left-language block size, then
reinterpreted as a CSP occurrence with identical row bytes. -/
noncomputable def numericRightCSPConstraintProgram
    (leftCount : ℕ) :
    Program NumericRow RawConstraint
      numericRowBitEncoding RawConstraint.bitEncoding :=
  (numericLeftCSPConstraintProgram.comp
    (numericRightCSPRowProgram leftCount)).transport
      (numericRightCSPConstraint leftCount)
      (by intro row; rfl)

/-- The right constraint program computes the right CSP constraint. -/
@[simp] theorem numericRightCSPConstraintProgram_run
    (leftCount : ℕ) (row : NumericRow) :
    (numericRightCSPConstraintProgram leftCount).run row =
      numericRightCSPConstraint leftCount row := rfl

/-- The fixed-label numeric compiler runs on every numeric input code,
including malformed rows. Its output uses the compact binary variable
count and exact CSP constraint frames. -/
noncomputable def numericCSPOfCodeProgram (leftCount : ℕ) :
    Program NumericCode RawInstance
      numericCodeBitEncoding RawInstance.bitEncoding := by
  let left := (mapFramedList numericLeftCSPConstraintProgram).comp
    (numericSideProgram false)
  let right :=
    (mapFramedList (numericRightCSPConstraintProgram leftCount)).comp
      (numericSideProgram true)
  let constraints :=
    (appendFramedList RawConstraint.bitEncoding).comp
      (left.fanout right)
  let fields := numericCountProgram.fanout constraints
  have hrun (code : NumericCode) :
      fields.run code =
        (numericCSPOfCode leftCount code).serialise := by
    rcases code with ⟨count, ⟨leftRows, rightRows⟩⟩
    simp [fields, constraints, left, right,
      numericCSPOfCode, numericCountProgram, numericSideProgram,
      numericLeftCSPConstraintProgram]
    congr 1
  have hencode (code : NumericCode) :
      (prodBitEncoding natBitEncoding
        (listBitEncoding RawConstraint.bitEncoding)).encode
          (fields.run code) =
        RawInstance.bitEncoding.encode
          (numericCSPOfCode leftCount code) := by
    rw [hrun]
    rfl
  exact {
    run := numericCSPOfCode leftCount
    outputSize := PolynomialOutputSize.transport_encoding
      id (numericCSPOfCode leftCount)
      (fun _ => rfl) hencode fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (numericCSPOfCode leftCount)
      (fun _ => rfl) hencode fields.polytime }

/-- The numeric CSP program computes the numeric CSP of a code. -/
@[simp] theorem numericCSPOfCodeProgram_run
    (leftCount : ℕ) (code : NumericCode) :
    (numericCSPOfCodeProgram leftCount).run code =
      numericCSPOfCode leftCount code := rfl

/-- Transport the numeric compiler across byte-for-byte erasure of
dependent edge-index bounds. -/
noncomputable def rawCSPOfCodeProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program RawCode RawInstance
      rawCodeBitEncoding RawInstance.bitEncoding := by
  let raw := numericCSPOfCodeProgram palette.left.length
  have houtput (code : RawCode) :
      RawInstance.bitEncoding.encode (raw.run code.toNumeric) =
        RawInstance.bitEncoding.encode (rawCSPOfCode palette code) := by
    rw [numericCSPOfCodeProgram_run, numericCSPOfCode_toNumeric]
  exact {
    run := rawCSPOfCode palette
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric (rawCSPOfCode palette)
      rawCode_toNumeric_encode houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric (rawCSPOfCode palette)
      rawCode_toNumeric_encode houtput raw.polytime }

/-- The raw CSP program computes the CSP of a code. -/
@[simp] theorem rawCSPOfCodeProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d) (code : RawCode) :
    (rawCSPOfCodeProgram palette).run code =
      rawCSPOfCode palette code := rfl

/-- The official bitized planar input is parsed and translated to the
compact binary-count CSP code by an exact standard TM2 program. -/
noncomputable def officialPlanarToRawCSPProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) RawInstance
      (planeInputBitEncoding P) RawInstance.bitEncoding :=
  (rawCSPOfCodeProgram P.palette).comp (erasePlaneInputProgram P)

/-- The official planar-to-CSP program computes the CSP of the input code. -/
@[simp] theorem officialPlanarToRawCSPProgram_run
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (officialPlanarToRawCSPProgram P).run input =
      rawCSPOfCode P.palette input.val := rfl

/-- The CSP output carries its literal fixed-language validation proof;
the checked encoder erases that proof without changing any bits. -/
def officialPlanarToCheckedCSP
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    CheckedRawCSP (paletteCSP P.palette) :=
  ⟨rawCSPOfCode P.palette input.val,
    rawCSPOfCode_wellFormed P.palette input.val input.property.1⟩

/-- Proof-carrying public translator into the same compact CSP word. -/
noncomputable def officialPlanarToCheckedCSPProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P)
      (CheckedRawCSP (paletteCSP P.palette))
      (planeInputBitEncoding P)
      (RawInstance.checkedBitEncoding
        (paletteCSP P.palette).toIndexedArityFamily) := by
  let raw := officialPlanarToRawCSPProgram P
  have houtput (input : PlaneInput P) :
      RawInstance.bitEncoding.encode (raw.run input) =
        (RawInstance.checkedBitEncoding
          (paletteCSP P.palette).toIndexedArityFamily).encode
            (officialPlanarToCheckedCSP P input) := by
    rfl
  exact {
    run := officialPlanarToCheckedCSP P
    outputSize := PolynomialOutputSize.transport_encoding
      id (officialPlanarToCheckedCSP P)
      (fun _ => rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (officialPlanarToCheckedCSP P)
      (fun _ => rfl) houtput raw.polytime }

/-- The official planar-to-checked-CSP program computes the checked CSP. -/
@[simp] theorem officialPlanarToCheckedCSPProgram_run
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (officialPlanarToCheckedCSPProgram P).run input =
      officialPlanarToCheckedCSP P input := rfl

end SymPlGH.Bridge
