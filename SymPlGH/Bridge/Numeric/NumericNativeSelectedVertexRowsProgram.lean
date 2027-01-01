module

public import SymPlGH.Bridge.Numeric.NumericNativeSelectedIndicesProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Bridge.WrappedPairFirst
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Bridge.Challenge.ChallengeRawCodeSerializer
public import SymPlGH.Bridge.RawEdgeSortRowProgram
public import Mathlib.Computability.TuringMachine.Computable
public import SymPlGH.Bridge.Numeric.NumericNativeSignedEndpointLookupProgram

/-!
# Source-paid selected native vertex rows

A Boolean vertex mask selects numeric source rows in increasing old
vertex order. The packet row is retained across all indexed reads.
Malformed mask positions produce the fixed empty row; exact typed
sources never use that default.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericNativeSelectedVertexRowsProgram := natBitEncoding

abbrev R_numericNativeSelectedVertexRowsProgram := numericRowBitEncoding
abbrev NumericNativeSelectedVertexRowsProgram.LR := listBitEncoding R_numericNativeSelectedVertexRowsProgram
open NumericNativeSelectedVertexRowsProgram

/-- Indexed source-row reader with an explicit malformed-index default. -/
noncomputable def numericNativeIndexedVertexRowProgram :
    Program (List NumericRow × ℕ) NumericRow
      (prodBitEncoding LR N_numericNativeSelectedVertexRowsProgram) R_numericNativeSelectedVertexRowsProgram :=
  (selectFramedListGetD R_numericNativeSelectedVertexRowsProgram (0, [])).comp (swapProduct LR N_numericNativeSelectedVertexRowsProgram)

/-- The indexed row program reads the row at an index. -/
@[simp] theorem numericNativeIndexedVertexRowProgram_run
    (rows : List NumericRow) (index : ℕ) :
    numericNativeIndexedVertexRowProgram.run (rows, index) =
      rows[index]?.getD (0, []) := rfl

end SymPlGH.Bridge
