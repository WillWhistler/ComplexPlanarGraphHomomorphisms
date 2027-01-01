module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPWrappedVariableNatural
public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericGraph
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Problem.Counting.CountingOneInThreePublicPairParser
public import SymPlGH.Complexity.EncodingTransport

/-!
# Reading one public binary CSP occurrence

The outer pair scanner separates the label and ordered variable list.
The label is recoded to canonical natural bits, while the argument-list
parser preserves every slot, including repeated variables.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open SymPlGH
open PlanarCounting.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planarBinaryCSPPublicConstraintParser := natBitEncoding
abbrev PlanarBinaryCSPPublicConstraintParser.NL := listBitEncoding N_planarBinaryCSPPublicConstraintParser
open PlanarBinaryCSPPublicConstraintParser

def constraintFields (n : ℕ)
    (c : ConstraintOccurrence n) : ℕ × List (Fin n) :=
  (c.label, c.args)

theorem PlanarBinaryCSPPublicConstraintParser.encodeNat_noComma (value : ℕ) :
    Computability.Γ'.comma ∉ encodeNat value := by
  simp [encodeNat]

noncomputable def PlanarBinaryCSPPublicConstraintParser.fieldsInput (n : ℕ) :
    BitEncoding (ℕ × List (Fin n)) :=
  bitizedEncoding (encodePair encodeNat
    (encodeList encodeVariable))
    (SymPlGH.Statement.encodePair_injective_of_noComma
      encodeNat (encodeList encodeVariable)
      PlanarCounting.Statement.encodeNat_injective
      encodeVariableList_injective encodeNat_noComma)

noncomputable def PlanarBinaryCSPPublicConstraintParser.fieldsOutput :
    BitEncoding (ℕ × List ℕ) :=
  prodBitEncoding N_planarBinaryCSPPublicConstraintParser NL

/-- A complete public occurrence pair becomes a binary label and a
framed list of numeric scope indices. -/
noncomputable def publicConstraintFields (n : ℕ) :
    Program (ℕ × List (Fin n)) (ℕ × List ℕ)
      (fieldsInput n) fieldsOutput :=
  (SymPlGH.Problem.Potts.bitizedNaturalToCanonical.parallel
    (publicVariableListToNumeric n)).comp
      (SymPlGH.Problem.OneInThreePublicPairParser.pairFields
        encodeNat (encodeList encodeVariable)
        PlanarCounting.Statement.encodeNat_injective
        encodeVariableList_injective encodeNat_noComma)

/-- The public constraint field reader returns the label and the numeric values of the scope. -/
@[simp] theorem publicConstraintFields_run
    (n : ℕ) (fields : ℕ × List (Fin n)) :
    (publicConstraintFields n).run fields =
      (fields.1, fields.2.map Fin.val) := rfl

/-- Retype the pair parser to the official occurrence and the numeric
CSP constraint record. Both endpoint encodings are exactly the pair words
used by the physical machines. -/
noncomputable def publicConstraintToNumeric (n : ℕ) :
    Program (ConstraintOccurrence n)
      SymPlGH.Problem.CSP.RawConstraint
      (bitizedEncoding encodeConstraintOccurrence
        encodeConstraintOccurrence_injective)
      SymPlGH.Problem.CSP.RawConstraint.bitEncoding := by
  have hinput (c : ConstraintOccurrence n) :
      (fieldsInput n).encode (constraintFields n c) =
        (bitizedEncoding encodeConstraintOccurrence
          encodeConstraintOccurrence_injective).encode c := by
    rfl
  have houtput (c : ConstraintOccurrence n) :
      fieldsOutput.encode
          ((publicConstraintFields n).run (constraintFields n c)) =
        SymPlGH.Problem.CSP.RawConstraint.bitEncoding.encode
          c.toNumeric := by
    rfl
  exact {
    run := ConstraintOccurrence.toNumeric
    outputSize := PolynomialOutputSize.transport_encoding
      (constraintFields n) ConstraintOccurrence.toNumeric
      hinput houtput (publicConstraintFields n).outputSize
    polytime := PolytimeComputable.transport_encoding
      (constraintFields n) ConstraintOccurrence.toNumeric
      hinput houtput (publicConstraintFields n).polytime }

/-- The public constraint converter returns the numeric record of the occurrence. -/
@[simp] theorem publicConstraintToNumeric_run
    (n : ℕ) (c : ConstraintOccurrence n) :
    (publicConstraintToNumeric n).run c = c.toNumeric := rfl

end BinaryPlanarCSP.Statement
