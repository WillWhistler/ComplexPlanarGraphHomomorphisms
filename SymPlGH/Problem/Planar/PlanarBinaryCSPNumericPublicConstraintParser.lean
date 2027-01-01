module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericPublicVariableParser
public import SymPlGH.Problem.Counting.CountingOneInThreePublicPairParser
public import SymPlGH.Problem.Counting.CountingOneInThreePublicListParser
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Uniform numeric records from balanced CSP constraint words

One machine handles all natural labels and all natural scope indices.
The result is exactly the framed record encoding used by the numeric CSP
graph and mark compilers, with no variable-count parameter in its type.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planarBinaryCSPNumericPublicConstraintParser := natBitEncoding
abbrev PlanarBinaryCSPNumericPublicConstraintParser.NL := listBitEncoding N_planarBinaryCSPNumericPublicConstraintParser
open PlanarBinaryCSPNumericPublicConstraintParser
abbrev PlanarBinaryCSPNumericPublicConstraintParser.C := SymPlGH.Problem.CSP.RawConstraint.bitEncoding

theorem PlanarBinaryCSPNumericPublicConstraintParser.encodeNat_noComma (value : ℕ) :
    Computability.Γ'.comma ∉ encodeNat value := by
  simp [encodeNat]

noncomputable def PlanarBinaryCSPNumericPublicConstraintParser.fieldsInput :
    BitEncoding (ℕ × List ℕ) :=
  bitizedEncoding (encodePair encodeNat
    (encodeList encodeWrappedNumericVariable))
    (SymPlGH.Statement.encodePair_injective_of_noComma
      encodeNat (encodeList encodeWrappedNumericVariable)
      PlanarCounting.Statement.encodeNat_injective
      encodeWrappedNumericVariableList_injective encodeNat_noComma)

noncomputable def PlanarBinaryCSPNumericPublicConstraintParser.fieldsOutput :
    BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding N_planarBinaryCSPNumericPublicConstraintParser NL

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def normalizedNumericConstraintFields :
    Program (ℕ × List ℕ) (ℕ × List ℕ)
      fieldsInput fieldsOutput :=
  (SymPlGH.Problem.Potts.bitizedNaturalToCanonical.parallel
    normalizedNumericVariableListToFramed).comp
      (SymPlGH.Problem.OneInThreePublicPairParser.pairFields
        encodeNat (encodeList encodeWrappedNumericVariable)
        PlanarCounting.Statement.encodeNat_injective
        encodeWrappedNumericVariableList_injective encodeNat_noComma)

/-- The normalized numeric constraint field reader returns its input. -/
@[simp] theorem normalizedNumericConstraintFields_run
    (fields : ℕ × List ℕ) :
    normalizedNumericConstraintFields.run fields = fields := by
  rcases fields with ⟨label, scope⟩
  change
    (SymPlGH.Problem.Potts.bitizedNaturalToCanonical.run label,
      normalizedNumericVariableListToFramed.run scope) =
      (label, scope)
  exact Prod.ext rfl
    (normalizedNumericVariableListToFramed_run scope)

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def normalizedNumericConstraintToNumeric :
    Program SymPlGH.Problem.CSP.RawConstraint
      SymPlGH.Problem.CSP.RawConstraint
      (bitizedEncoding encodeNormalizedNumericConstraint
        encodeNormalizedNumericConstraint_injective)
      C := by
  have hinput (record : SymPlGH.Problem.CSP.RawConstraint) :
      fieldsInput.encode record.serialise =
        (bitizedEncoding encodeNormalizedNumericConstraint
          encodeNormalizedNumericConstraint_injective).encode
            record := by
    rfl
  have houtput (record : SymPlGH.Problem.CSP.RawConstraint) :
      fieldsOutput.encode
          (normalizedNumericConstraintFields.run record.serialise) =
        C.encode record := by
    rw [normalizedNumericConstraintFields_run]
    rfl
  exact {
    run := id
    outputSize := PolynomialOutputSize.transport_encoding
      SymPlGH.Problem.CSP.RawConstraint.serialise id
      hinput houtput normalizedNumericConstraintFields.outputSize
    polytime := PolytimeComputable.transport_encoding
      SymPlGH.Problem.CSP.RawConstraint.serialise id
      hinput houtput normalizedNumericConstraintFields.polytime }

/-- The normalized numeric constraint converter returns its input record. -/
@[simp] theorem normalizedNumericConstraintToNumeric_run
    (record : SymPlGH.Problem.CSP.RawConstraint) :
    normalizedNumericConstraintToNumeric.run record = record := rfl

/-- The polynomial-time identity program between the two encodings. -/
noncomputable def normalizedNumericConstraintListToFramed :
    Program (List SymPlGH.Problem.CSP.RawConstraint)
      (List SymPlGH.Problem.CSP.RawConstraint)
      (bitizedEncoding
        (encodeList encodeNormalizedNumericConstraint)
        encodeNormalizedNumericConstraintList_injective)
      (listBitEncoding C) :=
  (mapFramedList normalizedNumericConstraintToNumeric).comp
    (SymPlGH.Problem.OneInThreePublicListParser.wrappedList
      encodeNormalizedNumericConstraint
      encodeNormalizedNumericConstraint_injective
      encodeNormalizedNumericConstraintList_injective
      wrapped_encodeNormalizedNumericConstraint)

/-- The normalized numeric constraint list reader returns its input records. -/
@[simp] theorem normalizedNumericConstraintListToFramed_run
    (records : List SymPlGH.Problem.CSP.RawConstraint) :
    normalizedNumericConstraintListToFramed.run records =
      records := by
  change records.map normalizedNumericConstraintToNumeric.run = records
  have hrun : normalizedNumericConstraintToNumeric.run = id := by
    funext record
    exact normalizedNumericConstraintToNumeric_run record
  simp [hrun]

end BinaryPlanarCSP.Statement
