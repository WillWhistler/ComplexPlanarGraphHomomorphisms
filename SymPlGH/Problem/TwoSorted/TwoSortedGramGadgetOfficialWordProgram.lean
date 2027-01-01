module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetRawAlignment
public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicWriter
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActivePrintedPlanarity
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.TM2.Composition

/-!
# Source-paid public word of the two-centre Gram query

The four-edge numeric row writer feeds the checked uniform public
binary-CSP serializer. The literal word is independent of the exact
field and of the erased drawing witness.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

abbrev B_twoSortedGramGadgetOfficialWordProgram := alphabetWordBitEncoding
abbrev Raw_twoSortedGramGadgetOfficialWordProgram :=
  SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding
private abbrev Fields := prodBitEncoding unaryNatBitEncoding
  (listBitEncoding SymPlGH.Problem.CSP.RawConstraint.bitEncoding)

/-- The checked source code prints the bitized public word of its
fixed-palette two-centre CSP query in standard-TM2 polynomial time. -/
noncomputable def gramTwoCentreOfficialWordProgram :
    Program Code (List PlanarCounting.Statement.Alphabet)
      bitEncoding B_twoSortedGramGadgetOfficialWordProgram := by
  let raw := BinaryPlanarCSP.Statement.numericRawFieldsWordProgram.comp
    rawTwoCentreFieldsProgram
  have hinput (source : Code) :
      Raw_twoSortedGramGadgetOfficialWordProgram.encode source.val = bitEncoding.encode source := by
    rfl
  have houtput (source : Code) :
      B_twoSortedGramGadgetOfficialWordProgram.encode (raw.run source.val) =
        B_twoSortedGramGadgetOfficialWordProgram.encode (encodeGramTwoCentreOfficialRaw source) := by
    change B_twoSortedGramGadgetOfficialWordProgram.encode
        (BinaryPlanarCSP.Statement.numericRawFieldsWordProgram.run
          (rawTwoCentreFieldsProgram.run source.val)) =
      B_twoSortedGramGadgetOfficialWordProgram.encode (encodeGramTwoCentreOfficialRaw source)
    rw [rawTwoCentreFieldsProgram_eq_officialNumeric]
    rw [BinaryPlanarCSP.Statement.numericRawFieldsWordProgram_run]
    change B_twoSortedGramGadgetOfficialWordProgram.encode
      (BinaryPlanarCSP.Statement.encodeNumericRawCode
        (BinaryPlanarCSP.Statement.RawCode.toNumeric
          (gramTwoCentreOfficialRaw source))) =
      B_twoSortedGramGadgetOfficialWordProgram.encode
        (BinaryPlanarCSP.Statement.encodeRawCode
          (gramTwoCentreOfficialRaw source))
    rw [BinaryPlanarCSP.Statement.encodeRawCode_eq_numeric]
  exact {
    run := encodeGramTwoCentreOfficialRaw
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val encodeGramTwoCentreOfficialRaw
      hinput houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val encodeGramTwoCentreOfficialRaw
      hinput houtput raw.polytime }

/-- Running `gramTwoCentreOfficialWordProgram` on `source` returns `encodeGramTwoCentreOfficialRaw
    source`. -/
@[simp] theorem gramTwoCentreOfficialWordProgram_run
    (source : Code) :
    gramTwoCentreOfficialWordProgram.run source =
      encodeGramTwoCentreOfficialRaw source := rfl

/-- The declared isolates are removed by the costed compiler
before printing the official query. -/
noncomputable def gramTwoCentreActiveWordProgram :
    Program Code (List PlanarCounting.Statement.Alphabet)
      bitEncoding B_twoSortedGramGadgetOfficialWordProgram :=
  gramTwoCentreOfficialWordProgram.comp printedActiveCodeProgram

/-- The active word program encodes the two-centre graph of the printed active code. -/
@[simp] theorem gramTwoCentreActiveWordProgram_run
    (source : Code) :
    gramTwoCentreActiveWordProgram.run source =
      encodeGramTwoCentreOfficialRaw (printedActiveCode source) := by
  simp [gramTwoCentreActiveWordProgram]

/-- Removing isolates and writing the literal public word are one
standard polynomial-time construction on the original source code. -/
theorem gramTwoCentreActiveWord_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      bitEncoding.encode
      (id : List PlanarCounting.Statement.Alphabet →
        List PlanarCounting.Statement.Alphabet)
      (fun source : Code =>
        encodeGramTwoCentreOfficialRaw
          (printedActiveCode source))) := by
  have h := TM2OutputSize.comp_polytime_witnesses
    gramTwoCentreActiveWordProgram.polytime
    ⟨AlphabetDecodeMachine.decodeWordPolytimeWitness⟩
  rw [show gramTwoCentreActiveWordProgram.run =
      (fun source : Code =>
        encodeGramTwoCentreOfficialRaw (printedActiveCode source)) from
    funext gramTwoCentreActiveWordProgram_run] at h
  simpa [Function.comp_def, B_twoSortedGramGadgetOfficialWordProgram] using h

/-- For any fixed exact two-table presentation, the physical writer's
word is the official promised planar CSP input word. -/
theorem gramTwoCentreActiveWord_eq_officialInput
    {l r : ℕ} (field : ExactFieldPresentation)
    (left right : Fin l → Fin r → field.K)
    (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    gramTwoCentreActiveWordProgram.run source =
      BinaryPlanarCSP.Statement.encodePlaneInput
        (twoBlockPresentation field left right)
        (gramTwoCentreOfficialBinaryCSPInput field left right
          (printedActiveCode source)
          (printedActiveCode_planar source hsource)) := by
  rw [gramTwoCentreActiveWordProgram_run,
    gramTwoCentreOfficialInput_encode]

end SymPlGH.TwoSorted
