module

public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.PositiveMomentCountRecoveryProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Positive-moment recovery under the public exact-value encoding

The source-paid Lagrange machine divides the shifted coefficients by
their nonzero candidate nodes. Both inputs and the output use the
challenge's fixed-field value words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A polynomial-time public-encoding program for all nonzero-node
class coefficients from their positive moments. -/
noncomputable def bitizedPositiveMomentCountRecoveryProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K × List P.K) (List P.K)
      (prodBitEncoding
        (listBitEncoding (valueBitEncoding P))
        (listBitEncoding (valueBitEncoding P)))
      (listBitEncoding (valueBitEncoding P)) :=
  let adapters := presentation_value_encoding_adapters P
  let toCoordinates := mapFramedList adapters.toCoordinatesProgram
  let toStatement := mapFramedList adapters.toStatementProgram
  toStatement.comp
    (P.positiveMomentCountRecoveryProgram.comp
      (toCoordinates.parallel toCoordinates))

/-- The positive moment recovery program computes the count recovery vector. -/
@[simp] theorem bitizedPositiveMomentCountRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (nodes moments : List P.K) :
    (bitizedPositiveMomentCountRecoveryProgram P).run
        (nodes, moments) =
      P.positiveMomentCountRecoveryProgram.run
        (nodes, moments) := by
  simp [bitizedPositiveMomentCountRecoveryProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

end SymPlGH.Bridge
