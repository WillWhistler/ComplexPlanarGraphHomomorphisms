module

public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.LagrangeRecoveryVectorProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Lagrange recovery under the public exact-value encoding

Both candidate nodes and oracle moments are converted to the fixed
field presentation. The output count row is converted back to the
challenge's public value words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A polynomial-time public-encoding program for the full Lagrange
recovery vector. -/
noncomputable def bitizedLagrangeRecoveryVectorProgram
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
    (P.lagrangeRecoveryVectorProgram.comp
      (toCoordinates.parallel toCoordinates))

/-- The Lagrange recovery program computes the recovery vector from the nodes and moments. -/
@[simp] theorem bitizedLagrangeRecoveryVectorProgram_run
    {d : ℕ} (P : Presentation d)
    (nodes moments : List P.K) :
    (bitizedLagrangeRecoveryVectorProgram P).run
        (nodes, moments) =
      P.lagrangeRecoveryVectorProgram.run
        (nodes, moments) := by
  simp [bitizedLagrangeRecoveryVectorProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]

end SymPlGH.Bridge
