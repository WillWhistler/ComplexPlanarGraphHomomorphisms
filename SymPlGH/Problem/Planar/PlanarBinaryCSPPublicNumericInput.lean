module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicConstraintListParser
public import SymPlGH.Problem.Counting.CountingOneInThreePublicPairParser
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.TM2.OutputSize
public import PlanarHom.LocalUnaryRecode

/-!
# Official planar binary CSP input to the dimension-witnessed numeric code

The public outer pair is parsed with a unary variable-count header and the
uniform natural-index constraint-list decoder. The exact resulting bits are
the numeric CSP code consumed by the graph and unary-mark compilers. The
word machine does not inspect the erased well-formedness or plane proofs.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarBinaryCSPPublicNumericInput.C := SymPlGH.Problem.CSP.RawConstraint.bitEncoding
open PlanarBinaryCSPPublicNumericInput
abbrev CR := SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding

/-- The public unary word has one true symbol per variable. Removing the
symbol tags gives the source unary Boolean word exactly. -/
noncomputable def publicUnaryToSourceWitness :
    Turing.TM2ComputableInPolyTime
      encodeUnaryNat
      PlanarHom.Complexity.BitEncoding.unaryNat.encode
      (id : ℕ → ℕ) where
  tm := decodeBitsPolytimeWitness.tm
  inputAlphabet := decodeBitsPolytimeWitness.inputAlphabet
  outputAlphabet := decodeBitsPolytimeWitness.outputAlphabet
  time := decodeBitsPolytimeWitness.time
  outputsFun count := by
    simpa [encodeUnaryNat, SymPlGH.Statement.encodeBits,
      PlanarHom.Complexity.BitEncoding.unaryNat,
      PlanarHom.InputLengthMachine.unary_eq_replicate] using
      decodeBitsPolytimeWitness.outputsFun
        (List.replicate count true)

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def publicUnaryToFramed :
    Program ℕ ℕ
      (bitizedEncoding encodeUnaryNat
        PlanarCounting.Statement.encodeUnaryNat_injective)
      unaryNatBitEncoding := by
  let source := bitizedEncoding encodeUnaryNat
    PlanarCounting.Statement.encodeUnaryNat_injective
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode
      PlanarHom.Complexity.BitEncoding.unaryNat.encode
      (id : ℕ → ℕ)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeUnaryNat PlanarCounting.Statement.encodeUnaryNat_injective⟩
      ⟨publicUnaryToSourceWitness⟩
    simpa [source, Function.comp_def] using h
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      source.encode unaryNatBitEncoding.encode
      (id : ℕ → ℕ)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hraw ⟨PlanarHom.LocalUnaryRecode.computer⟩
    simpa [Function.comp_def] using h
  exact Program.ofPolytime source unaryNatBitEncoding id hmachine

/-- The unary count reader returns its input. -/
@[simp] theorem publicUnaryToFramed_run (count : ℕ) :
    publicUnaryToFramed.run count = count := rfl

noncomputable def PlanarBinaryCSPPublicNumericInput.fieldsInput :
    BitEncoding
      (ℕ × List SymPlGH.Problem.CSP.RawConstraint) :=
  bitizedEncoding
    (encodePair encodeUnaryNat
      (encodeList encodeNumericConstraint))
    (SymPlGH.Statement.encodePair_injective_of_noComma
      encodeUnaryNat (encodeList encodeNumericConstraint)
      PlanarCounting.Statement.encodeUnaryNat_injective
      encodeNumericConstraintList_injective
      (by intro count; simp [encodeUnaryNat]))

noncomputable def PlanarBinaryCSPPublicNumericInput.fieldsOutput :
    BitEncoding
      (ℕ × List SymPlGH.Problem.CSP.RawConstraint) :=
  prodBitEncoding unaryNatBitEncoding (listBitEncoding C)

/-- The complete dimension-free public pair becomes the exact numeric
count and framed constraint-list product. -/
noncomputable def publicNumericRawFieldsParser :
    Program
      (ℕ × List SymPlGH.Problem.CSP.RawConstraint)
      (ℕ × List SymPlGH.Problem.CSP.RawConstraint)
      fieldsInput fieldsOutput :=
  (publicUnaryToFramed.parallel
    numericPublicConstraintListToFramed).comp
      (SymPlGH.Problem.OneInThreePublicPairParser.pairFields
        encodeUnaryNat (encodeList encodeNumericConstraint)
        PlanarCounting.Statement.encodeUnaryNat_injective
        encodeNumericConstraintList_injective
        (by intro count; simp [encodeUnaryNat]))

/-- The numeric raw fields parser returns its input. -/
@[simp] theorem publicNumericRawFieldsParser_run
    (fields : ℕ × List SymPlGH.Problem.CSP.RawConstraint) :
    publicNumericRawFieldsParser.run fields = fields := by
  rcases fields with ⟨count, records⟩
  change (publicUnaryToFramed.run count,
    numericPublicConstraintListToFramed.run records) =
      (count, records)
  exact Prod.ext (publicUnaryToFramed_run count)
    (numericPublicConstraintListToFramed_run records)

/-- The unbounded public grammar is converted to the numeric CSP instance
encoding, with the unary dimension header retained. -/
noncomputable def numericRawCodeParser :
    Program SymPlGH.Problem.CSP.RawInstance
      SymPlGH.Problem.CSP.RawInstance
      (bitizedEncoding encodeNumericRawCode
        encodeNumericRawCode_injective)
      CR := by
  have hinput (code : SymPlGH.Problem.CSP.RawInstance) :
      fieldsInput.encode (code.variableCount, code.constraints) =
        (bitizedEncoding encodeNumericRawCode
          encodeNumericRawCode_injective).encode code := by
    rfl
  have houtput (code : SymPlGH.Problem.CSP.RawInstance) :
      fieldsOutput.encode
          (publicNumericRawFieldsParser.run
            (code.variableCount, code.constraints)) =
        CR.encode code := by
    rw [publicNumericRawFieldsParser_run]
    rfl
  exact {
    run := id
    outputSize := PolynomialOutputSize.transport_encoding
      (fun code => (code.variableCount, code.constraints)) id
      hinput houtput publicNumericRawFieldsParser.outputSize
    polytime := PolytimeComputable.transport_encoding
      (fun code => (code.variableCount, code.constraints)) id
      hinput houtput publicNumericRawFieldsParser.polytime }

/-- The numeric raw code parser returns its input. -/
@[simp] theorem numericRawCodeParser_run
    (code : SymPlGH.Problem.CSP.RawInstance) :
    numericRawCodeParser.run code = code := rfl

/-- The canonical dependent raw code and its dimension-free numeric view
have exactly the same public word, so the same physical parser applies. -/
noncomputable def publicRawCodeToNumeric :
    Program RawCode SymPlGH.Problem.CSP.RawInstance
      (bitizedEncoding encodeRawCode encodeRawCode_injective)
      CR := by
  have hinput (code : RawCode) :
      (bitizedEncoding encodeNumericRawCode
        encodeNumericRawCode_injective).encode code.toNumeric =
      (bitizedEncoding encodeRawCode
        encodeRawCode_injective).encode code := by
    simp [bitizedEncoding_encode,
      encodeRawCode_eq_numeric]
  have houtput (code : RawCode) :
      CR.encode (numericRawCodeParser.run code.toNumeric) =
        CR.encode code.toNumeric := by
    rw [numericRawCodeParser_run]
  exact {
    run := RawCode.toNumeric
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric RawCode.toNumeric
      hinput houtput numericRawCodeParser.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric RawCode.toNumeric
      hinput houtput numericRawCodeParser.polytime }

/-- The public raw code converter returns the numeric code. -/
@[simp] theorem publicRawCodeToNumeric_run (code : RawCode) :
    publicRawCodeToNumeric.run code = code.toNumeric := rfl

/-- Every official planar binary CSP query has a source-paid numeric
code parser. The erased plane promise does not affect either word. -/
noncomputable def publicPlaneInputToNumeric {d : ℕ}
    (P : Presentation d) :
    Program (PlaneInput P) SymPlGH.Problem.CSP.RawInstance
      (bitizedEncoding (encodePlaneInput P)
        (encodePlaneInput_injective P))
      CR := by
  have hinput (input : PlaneInput P) :
      (bitizedEncoding encodeRawCode
        encodeRawCode_injective).encode input.val =
        (bitizedEncoding (encodePlaneInput P)
          (encodePlaneInput_injective P)).encode input := by
    rfl
  have houtput (input : PlaneInput P) :
      CR.encode (publicRawCodeToNumeric.run input.val) =
        CR.encode input.val.toNumeric := by
    rw [publicRawCodeToNumeric_run]
  exact {
    run := fun input => input.val.toNumeric
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val (fun input => input.val.toNumeric)
      hinput houtput publicRawCodeToNumeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val (fun input => input.val.toNumeric)
      hinput houtput publicRawCodeToNumeric.polytime }

/-- The public plane input converter returns the numeric code of the underlying input. -/
@[simp] theorem publicPlaneInputToNumeric_run {d : ℕ}
    (P : Presentation d) (input : PlaneInput P) :
    (publicPlaneInputToNumeric P).run input = input.val.toNumeric := rfl

end BinaryPlanarCSP.Statement
