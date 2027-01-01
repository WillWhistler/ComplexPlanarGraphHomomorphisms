module

public import SymPlGH.Bridge.Challenge.ChallengeClosedSideLookupUniform
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawFormula
public import SymPlGH.Bridge.Numeric.NumericRawRightMajorNormalizationProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalBaseIncidencePrinter
public import SymPlGH.Statement.RawCodeRowwiseLabelPlane

/-!
# Reverse incidence extraction from a complete bipartite code

Each left row becomes a CSP variable. A right row becomes one CSP
constraint in the same order, with each edge replaced by the index
of its left row. The lookup is total on malformed numeric codes;
complete left incidence later proves that its result is the unique
owner. The source program reads the physical lists and uses the
costed owner lookup.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

abbrev N_booleanCSPCaiFuReverseIncidenceProgram := natBitEncoding
abbrev BooleanCSPCaiFuReverseIncidenceProgram.NL := listBitEncoding N_booleanCSPCaiFuReverseIncidenceProgram
open BooleanCSPCaiFuReverseIncidenceProgram
abbrev Row_booleanCSPCaiFuReverseIncidenceProgram := NumericRow
abbrev Rows_booleanCSPCaiFuReverseIncidenceProgram := listBitEncoding numericRowBitEncoding
private abbrev Fields := prodBitEncoding N_booleanCSPCaiFuReverseIncidenceProgram (listBitEncoding RawConstraint.bitEncoding)

/-- The numeric CSP whose variables are left rows and whose ordered
constraints are the right rows. Edge names are translated to their
physical left-row owners. -/
def caiFuReverseIncidence (raw : NumericCode) : RawInstance where
  variableCount := raw.2.1.length
  constraints := raw.2.2.map fun row =>
    { label := row.1
      scope := row.2.map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge raw.2.1 }

/-- Read a single right-row port through the paid left-owner lookup. -/
noncomputable def caiFuReversePortProgram :
    Program (List Row_booleanCSPCaiFuReverseIncidenceProgram × ℕ) ℕ
      (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram N_booleanCSPCaiFuReverseIncidenceProgram) N_booleanCSPCaiFuReverseIncidenceProgram :=
  ClosedSideLookupUniform.program.comp
    (swapProduct Rows_booleanCSPCaiFuReverseIncidenceProgram N_booleanCSPCaiFuReverseIncidenceProgram)

/-- The reverse port program looks up the left row owning an edge. -/
@[simp] theorem caiFuReversePortProgram_run
    (leftRows : List Row_booleanCSPCaiFuReverseIncidenceProgram) (edge : ℕ) :
    caiFuReversePortProgram.run (leftRows, edge) =
      ClosedSideLookupUniform.vertexLookup edge leftRows := rfl

/-- Keep the right-row label and translate its ordered port list. -/
noncomputable def caiFuReverseRightRowProgram :
    Program (List Row_booleanCSPCaiFuReverseIncidenceProgram × Row_booleanCSPCaiFuReverseIncidenceProgram) RawConstraint
      (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram numericRowBitEncoding)
      RawConstraint.bitEncoding := by
  let source := prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram numericRowBitEncoding
  let leftRows : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram) source Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    projectFirst Rows_booleanCSPCaiFuReverseIncidenceProgram numericRowBitEncoding
  let rightRow : Program _ Row_booleanCSPCaiFuReverseIncidenceProgram source numericRowBitEncoding :=
    projectSecond Rows_booleanCSPCaiFuReverseIncidenceProgram numericRowBitEncoding
  let label : Program _ ℕ source N_booleanCSPCaiFuReverseIncidenceProgram :=
    (projectFirst N_booleanCSPCaiFuReverseIncidenceProgram NL).comp rightRow
  let ports : Program _ (List ℕ) source NL :=
    (projectSecond N_booleanCSPCaiFuReverseIncidenceProgram NL).comp rightRow
  let translated : Program _ (List ℕ) source NL :=
    (retainedWordRow caiFuReversePortProgram).comp
      (leftRows.fanout ports)
  let fields := label.fanout translated
  let target : List Row_booleanCSPCaiFuReverseIncidenceProgram × Row_booleanCSPCaiFuReverseIncidenceProgram → RawConstraint := fun input =>
    { label := input.2.1
      scope := input.2.2.map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge input.1 }
  have hrun (input : List Row_booleanCSPCaiFuReverseIncidenceProgram × Row_booleanCSPCaiFuReverseIncidenceProgram) :
      fields.run input = (target input).serialise := by
    rcases input with ⟨leftRows, ⟨label, ports⟩⟩
    rfl
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding
      id target (fun _ => rfl)
      (fun input => by rw [hrun]; rfl) fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id target (fun _ => rfl)
      (fun input => by rw [hrun]; rfl) fields.polytime }

/-- The reverse right row program replaces each edge of a right row by its owning left row. -/
@[simp] theorem caiFuReverseRightRowProgram_run
    (leftRows : List Row_booleanCSPCaiFuReverseIncidenceProgram) (row : Row_booleanCSPCaiFuReverseIncidenceProgram) :
    caiFuReverseRightRowProgram.run (leftRows, row) =
      { label := row.1
        scope := row.2.map fun edge =>
          ClosedSideLookupUniform.vertexLookup edge leftRows } := rfl

/-- The complete reverse extraction is one standard-TM2 program.
The source's physical left-row frames pay for the unary CSP variable
count, including empty rows that represent isolated variables. -/
noncomputable def caiFuReverseIncidenceProgram :
    Program NumericCode RawInstance
      numericCodeBitEncoding RawInstance.complexityBitEncoding := by
  let leftRows : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    (projectFirst Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram).comp
      (projectSecond N_booleanCSPCaiFuReverseIncidenceProgram (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram))
  let rightRows : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    (projectSecond Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram).comp
      (projectSecond N_booleanCSPCaiFuReverseIncidenceProgram (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram))
  let variableCount : Program _ ℕ
      numericCodeBitEncoding unaryNatBitEncoding :=
    (framedListLengthUnary numericRowBitEncoding).comp leftRows
  let constraints : Program _ (List RawConstraint)
      numericCodeBitEncoding
      (listBitEncoding RawConstraint.bitEncoding) :=
    (retainedWordRow caiFuReverseRightRowProgram).comp
      (leftRows.fanout rightRows)
  let fields := variableCount.fanout constraints
  have hrun (raw : NumericCode) :
      fields.run raw = (caiFuReverseIncidence raw).serialise := by
    rcases raw with ⟨count, ⟨left, right⟩⟩
    simp [fields, variableCount, constraints, leftRows, rightRows,
      caiFuReverseIncidence, RawInstance.serialise]
  exact {
    run := caiFuReverseIncidence
    outputSize := PolynomialOutputSize.transport_encoding
      id caiFuReverseIncidence (fun _ => rfl)
      (fun raw => by rw [hrun]; rfl) fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id caiFuReverseIncidence (fun _ => rfl)
      (fun raw => by rw [hrun]; rfl) fields.polytime }

/-- The reverse incidence program computes the reverse incidence. -/
@[simp] theorem caiFuReverseIncidenceProgram_run (raw : NumericCode) :
    caiFuReverseIncidenceProgram.run raw =
      caiFuReverseIncidence raw := rfl

/-- The auxiliary incidence code has the same ordered ports and
edge count, with geometry-only zero labels on both shores. -/
def caiFuReverseNumericGeometry (raw : NumericCode) : NumericCode :=
  (raw.1,
    (raw.2.1.map fun row => (0, row.2),
      raw.2.2.map fun row => (0, row.2)))

/-- The polynomial-time program sending `raw` to `caiFuReverseNumericGeometry raw`. -/
noncomputable def caiFuReverseNumericGeometryProgram :
    Program NumericCode NumericCode
      numericCodeBitEncoding numericCodeBitEncoding := by
  let sides : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram × List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram) :=
    projectSecond N_booleanCSPCaiFuReverseIncidenceProgram (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram)
  let leftRows : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    (projectFirst Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram).comp sides
  let rightRows : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    (projectSecond Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram).comp sides
  let ports : Program (List Row_booleanCSPCaiFuReverseIncidenceProgram) (List (List ℕ))
      Rows_booleanCSPCaiFuReverseIncidenceProgram (listBitEncoding NL) :=
    mapFramedList (projectSecond N_booleanCSPCaiFuReverseIncidenceProgram NL)
  let left : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    zeroLabelPortRowsProgram.comp (ports.comp leftRows)
  let right : Program _ (List Row_booleanCSPCaiFuReverseIncidenceProgram)
      numericCodeBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram :=
    zeroLabelPortRowsProgram.comp (ports.comp rightRows)
  let count : Program _ ℕ numericCodeBitEncoding N_booleanCSPCaiFuReverseIncidenceProgram :=
    projectFirst N_booleanCSPCaiFuReverseIncidenceProgram (prodBitEncoding Rows_booleanCSPCaiFuReverseIncidenceProgram Rows_booleanCSPCaiFuReverseIncidenceProgram)
  let built := count.fanout (left.fanout right)
  exact built.transport caiFuReverseNumericGeometry
    (fun raw => by
      rcases raw with ⟨edgeCount, ⟨leftList, rightList⟩⟩
      simp [built, count, left, right, ports, leftRows, rightRows,
        sides, caiFuReverseNumericGeometry,
        zeroLabelPortRowsProgram_run])

/-- The reverse geometry program computes the reverse numeric geometry. -/
@[simp] theorem caiFuReverseNumericGeometryProgram_run
    (raw : NumericCode) :
    caiFuReverseNumericGeometryProgram.run raw =
      caiFuReverseNumericGeometry raw := rfl

/-- Both the extracted numeric CSP and its zero-labelled planar
geometry are printed by one source-paid machine. -/
noncomputable def caiFuReversePairNumericProgram :
    Program NumericCode (RawInstance × NumericCode)
      numericCodeBitEncoding
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding) :=
  caiFuReverseIncidenceProgram.fanout
    caiFuReverseNumericGeometryProgram

/-- First renumber edges in physical right-row order, then extract the
CSP and its geometry. This program is total on malformed numeric
codes; certification uses complete incidence. -/
noncomputable def caiFuReverseRightMajorPairNumericProgram :
    Program NumericCode (RawInstance × NumericCode)
      numericCodeBitEncoding
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding) :=
  caiFuReversePairNumericProgram.comp
    numericRawRightMajorCodeProgram

/-- The reverse numeric geometry of a raw code is the numeric form of the code with every row label
    set to zero. -/
theorem caiFuReverseNumericGeometry_typed (code : RawCode) :
    caiFuReverseNumericGeometry code.toNumeric =
      (code.mapRowLabels (fun _ => 0) (fun _ => 0)).toNumeric := by
  simp [caiFuReverseNumericGeometry, RawCode.toNumeric,
    RawCode.mapRowLabels, Row.mapLabel, Row.toNumeric,
    List.map_map, Function.comp_def]

/-- The total numeric writer agrees with the typed, value-preserving
right-major edge permutation on complete right incidence. -/
theorem caiFuReverseRightMajorPairNumericProgram_typed
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    caiFuReverseRightMajorPairNumericProgram.run code.toNumeric =
      (caiFuReverseIncidence
          (code.renameEdges
            (rawCodeRightMajorPermutation code hright)).toNumeric,
        ((code.renameEdges
          (rawCodeRightMajorPermutation code hright)).mapRowLabels
            (fun _ => 0) (fun _ => 0)).toNumeric) := by
  rw [caiFuReverseRightMajorPairNumericProgram,
    Program.comp_run,
    numericRawRightMajorCodeProgram_typed code hright]
  change (caiFuReverseIncidence _,
    caiFuReverseNumericGeometry _) = _
  rw [caiFuReverseNumericGeometry_typed]

/-- The physical raw-code writer erases only edge-bound proof fields
before running the numeric reverse-incidence machine. -/
noncomputable def caiFuReverseIncidenceRawProgram :
    Program RawCode RawInstance
      rawCodeBitEncoding RawInstance.complexityBitEncoding := by
  let numeric := caiFuReverseIncidenceProgram
  let target : RawCode → RawInstance :=
    fun code => caiFuReverseIncidence code.toNumeric
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric target rawCode_toNumeric_encode
      (fun _ => rfl) numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric target rawCode_toNumeric_encode
      (fun _ => rfl) numeric.polytime }

/-- The raw reverse incidence program computes the reverse incidence of the numeric form. -/
@[simp] theorem caiFuReverseIncidenceRawProgram_run (code : RawCode) :
    caiFuReverseIncidenceRawProgram.run code =
      caiFuReverseIncidence code.toNumeric := rfl

/-- On complete left incidence, the total numeric owner lookup is the
actual inverse of the physical left port enumeration. -/
theorem caiFuReverseOwner_eq_inverse
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (edge : Fin code.edgeCount) :
    ClosedSideLookupUniform.vertexLookup edge.val
        code.toNumeric.2.1 =
      ((sidePortEquiv code.left hleft).symm edge).1.val := by
  change ClosedSideLookupUniform.vertexLookup edge.val
      (code.left.map ClosedPortTableUniform.flattenRow) = _
  rw [ClosedSideLookupUniform.vertexLookup_eq_sideVertexLookup,
    sideVertexLookup_eq_inverse code.left hleft]

/-- The owner of an edge is a left row. -/
theorem caiFuReverseOwner_lt
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (edge : Fin code.edgeCount) :
    ClosedSideLookupUniform.vertexLookup edge.val
        code.toNumeric.2.1 < code.left.length := by
  rw [caiFuReverseOwner_eq_inverse code hleft edge]
  exact ((sidePortEquiv code.left hleft).symm edge).1.isLt

/-- The right-row language remains fixed. Complete left incidence
ensures every extracted scope index names a real left row, including
when the source has empty variable rows and nullary constraints. -/
theorem caiFuReverseIncidence_wellFormed
    {F : Type} (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hright : ∀ row ∈ code.right, row.Valid right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    (caiFuReverseIncidence code.toNumeric).WellFormed
      (languageOfList right).toIndexedArityFamily := by
  constructor
  intro item hitem
  simp only [caiFuReverseIncidence, RawCode.toNumeric,
    Row.toNumeric, List.map_map, Function.comp_def] at hitem
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hitem
  obtain ⟨hlabel, harity⟩ := hright row hrow
  refine ⟨?_, ?_, ?_⟩
  · simpa [languageOfList] using hlabel
  · simpa [languageOfList] using harity
  · intro value hvalue
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hvalue
    simpa [caiFuReverseIncidence, RawCode.toNumeric] using
      caiFuReverseOwner_lt code hleft edge

end SymPlGH.Bridge
