module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicGrammar
public import SymPlGH.Problem.Counting.CountingCircuitFieldsSerializer
public import SymPlGH.Problem.Planar.PlanarHomReverseUnaryWriter
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetConcatProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import PlanarHom.SourceUnaryRecode

/-!
# Numeric planar binary-CSP constraint words

The canonical binary fields are serialized with the literal public
natural-index grammar. Every punctuation step is a checked TM2.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planarBinaryCSPNumericPublicWriter := natBitEncoding
abbrev PlanarBinaryCSPNumericPublicWriter.NL := listBitEncoding N_planarBinaryCSPNumericPublicWriter
open PlanarBinaryCSPNumericPublicWriter
abbrev PlanarBinaryCSPNumericPublicWriter.C := SymPlGH.Problem.CSP.RawConstraint.bitEncoding
abbrev PlanarBinaryCSPNumericPublicWriter.CL := listBitEncoding C
abbrev PlanarBinaryCSPNumericPublicWriter.B := alphabetWordBitEncoding
abbrev U_planarBinaryCSPNumericPublicWriter := unaryNatBitEncoding
abbrev RawFields_planarBinaryCSPNumericPublicWriter := prodBitEncoding U_planarBinaryCSPNumericPublicWriter CL
abbrev PlanarBinaryCSPNumericPublicWriter.Raw := SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding

/-- A natural index followed by its literal closing bracket. -/
noncomputable def numericVariableWordProgram :
    Program ℕ (List Alphabet) N_planarBinaryCSPNumericPublicWriter B :=
  (alphabetWordConcatProgram.comp
    (SymPlGH.Problem.CircuitFieldsSerializer.naturalWord.fanout
      (constant N_planarBinaryCSPNumericPublicWriter B [.ket]))).transport
        encodeNumericVariable (by intro value; rfl)

/-- Running `numericVariableWordProgram` on `value` returns `encodeNumericVariable value`. -/
@[simp] theorem numericVariableWordProgram_run (value : ℕ) :
    numericVariableWordProgram.run value =
      encodeNumericVariable value := rfl

/-- Serialize an ordered list of natural-index variables. -/
noncomputable def numericScopeWordProgram :
    Program (List ℕ) (List Alphabet) NL B :=
  (statementWordListSerializerProgram.comp
    (mapFramedList numericVariableWordProgram)).transport
      (encodeList encodeNumericVariable)
      (by intro scope
          simp [statementWordListSerializerProgram,
            numericVariableWordProgram_run,
            encodeList, List.flatMap_map])

/-- Running `numericScopeWordProgram` on `scope` returns `encodeList encodeNumericVariable scope`. -/
@[simp] theorem numericScopeWordProgram_run (scope : List ℕ) :
    numericScopeWordProgram.run scope =
      encodeList encodeNumericVariable scope := rfl

/-- The exact public pair of a numeric label and ordered scope. -/
noncomputable def numericConstraintFieldsWordProgram :
    Program (ℕ × List ℕ) (List Alphabet)
      (prodBitEncoding N_planarBinaryCSPNumericPublicWriter NL) B :=
  (SymPlGH.Problem.CircuitFieldsSerializer.pairWords.comp
    (SymPlGH.Problem.CircuitFieldsSerializer.naturalWord.parallel
      numericScopeWordProgram)).transport
        (encodePair encodeNat (encodeList encodeNumericVariable))
        (by intro fields; cases fields; rfl)

/-- Running `numericConstraintFieldsWordProgram` on `(label, scope)` returns `encodePair encodeNat
    (encodeList encodeNumericVariable) (label, scope)`. -/
@[simp] theorem numericConstraintFieldsWordProgram_run
    (label : ℕ) (scope : List ℕ) :
    numericConstraintFieldsWordProgram.run (label, scope) =
      encodePair encodeNat (encodeList encodeNumericVariable)
        (label, scope) := rfl

/-- Reuse the physical pair writer on the numeric CSP record encoding. -/
noncomputable def numericConstraintWordProgram :
    Program SymPlGH.Problem.CSP.RawConstraint
      (List Alphabet) C B := by
  let fields := numericConstraintFieldsWordProgram
  let word := encodeNumericConstraint
  have hinput (record : SymPlGH.Problem.CSP.RawConstraint) :
      (prodBitEncoding N_planarBinaryCSPNumericPublicWriter NL).encode record.serialise =
        C.encode record := by
    rfl
  have houtput (record : SymPlGH.Problem.CSP.RawConstraint) :
      B.encode (fields.run record.serialise) =
        B.encode (word record) := by
    rw [numericConstraintFieldsWordProgram_run]
    rfl
  exact {
    run := word
    outputSize := PolynomialOutputSize.transport_encoding
      SymPlGH.Problem.CSP.RawConstraint.serialise word
      hinput houtput fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      SymPlGH.Problem.CSP.RawConstraint.serialise word
      hinput houtput fields.polytime }

/-- Running `numericConstraintWordProgram` on `record` returns `encodeNumericConstraint record`. -/
@[simp] theorem numericConstraintWordProgram_run
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    numericConstraintWordProgram.run record =
      encodeNumericConstraint record := rfl

/-- Print the ordered public list of numeric CSP constraint records. -/
noncomputable def numericConstraintListWordProgram :
    Program (List SymPlGH.Problem.CSP.RawConstraint)
      (List Alphabet) CL B :=
  (statementWordListSerializerProgram.comp
    (mapFramedList numericConstraintWordProgram)).transport
      (encodeList encodeNumericConstraint)
      (by intro records
          simp [statementWordListSerializerProgram,
            numericConstraintWordProgram_run,
            encodeList, List.flatMap_map])

/-- Running `numericConstraintListWordProgram` on `records` returns `encodeList
    encodeNumericConstraint records`. -/
@[simp] theorem numericConstraintListWordProgram_run
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    numericConstraintListWordProgram.run records =
      encodeList encodeNumericConstraint records := rfl

/-- Convert a framed unary count to the public graph/CSP true-bit
unary word. The source unary and public unary machines are both exact. -/
noncomputable def numericPublicUnaryWordProgram :
    Program ℕ (List Alphabet) U_planarBinaryCSPNumericPublicWriter B := by
  let target := bitizedEncoding PlanarCounting.Statement.encodeUnaryNat
    PlanarCounting.Statement.encodeUnaryNat_injective
  have hsource : PlanarHom.Complexity.FP
      (PlanarHom.Complexity.BitEncoding.ofLocal U_planarBinaryCSPNumericPublicWriter)
      PlanarHom.Complexity.BitEncoding.unaryNat id :=
    PlanarHom.SourceUnaryRecode.fp_recode
  have hpublic : PlanarHom.Complexity.FP
      PlanarHom.Complexity.BitEncoding.unaryNat
      (PlanarHom.Complexity.BitEncoding.ofLocal target) id :=
    ⟨PlanarCounting.Statement.ReverseUnary.writer⟩
  have hnumeric := hsource.comp hpublic
  have hword : PlanarHom.Complexity.FP
      (PlanarHom.Complexity.BitEncoding.ofLocal U_planarBinaryCSPNumericPublicWriter)
      (PlanarHom.Complexity.BitEncoding.ofLocal B)
      PlanarCounting.Statement.encodeUnaryNat := by
    apply hnumeric.transportOutput
    intro count
    rfl
  exact Program.ofPolytime U_planarBinaryCSPNumericPublicWriter B PlanarCounting.Statement.encodeUnaryNat hword

/-- Running `numericPublicUnaryWordProgram` on `count` returns
    `PlanarCounting.Statement.encodeUnaryNat count`. -/
@[simp] theorem numericPublicUnaryWordProgram_run (count : ℕ) :
    numericPublicUnaryWordProgram.run count =
      PlanarCounting.Statement.encodeUnaryNat count := by
  unfold numericPublicUnaryWordProgram
  simp [Program.ofPolytime]

/-- Serialize the dimension header and ordered numeric constraints. -/
noncomputable def numericRawFieldsWordProgram :
    Program (ℕ × List SymPlGH.Problem.CSP.RawConstraint)
      (List Alphabet) RawFields_planarBinaryCSPNumericPublicWriter B :=
  (SymPlGH.Problem.CircuitFieldsSerializer.pairWords.comp
    (numericPublicUnaryWordProgram.parallel
      numericConstraintListWordProgram)).transport
        (encodePair PlanarCounting.Statement.encodeUnaryNat
          (encodeList encodeNumericConstraint))
        (by intro fields; cases fields; rfl)

/-- The writer writes the numeric raw fields. -/
@[simp] theorem numericRawFieldsWordProgram_run
    (count : ℕ)
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    numericRawFieldsWordProgram.run (count, records) =
      encodePair PlanarCounting.Statement.encodeUnaryNat
        (encodeList encodeNumericConstraint)
        (count, records) := rfl

/-- Complete bitized public word of a dimension-free numeric CSP code. -/
noncomputable def numericRawCodeWordProgram :
    Program SymPlGH.Problem.CSP.RawInstance
      (List Alphabet) Raw B := by
  let fields := numericRawFieldsWordProgram
  let word := encodeNumericRawCode
  have hinput (code : SymPlGH.Problem.CSP.RawInstance) :
      RawFields_planarBinaryCSPNumericPublicWriter.encode code.serialise = Raw.encode code := by
    rfl
  have houtput (code : SymPlGH.Problem.CSP.RawInstance) :
      B.encode (fields.run code.serialise) =
        B.encode (word code) := by
    rw [numericRawFieldsWordProgram_run]
    rfl
  exact {
    run := word
    outputSize := PolynomialOutputSize.transport_encoding
      SymPlGH.Problem.CSP.RawInstance.serialise word
      hinput houtput fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      SymPlGH.Problem.CSP.RawInstance.serialise word
      hinput houtput fields.polytime }

/-- Running `numericRawCodeWordProgram` on `code` returns `encodeNumericRawCode code`. -/
@[simp] theorem numericRawCodeWordProgram_run
    (code : SymPlGH.Problem.CSP.RawInstance) :
    numericRawCodeWordProgram.run code =
      encodeNumericRawCode code := rfl

end BinaryPlanarCSP.Statement
