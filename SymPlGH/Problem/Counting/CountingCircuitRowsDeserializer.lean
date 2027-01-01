module

public import SymPlGH.Problem.Counting.CountingCircuitEncoding
public import SymPlGH.Problem.Planar.PlanarPottsSourceTableProgram
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical parser for the public nested circuit gate rows

Each gate is a bracketed list of three binary naturals. The
balanced-list scanner separates the outer rows, and the
natural-list parser recovers the canonical numeric frames within each.
-/

@[expose] public section

namespace SymPlGH.Problem.CircuitRowsDeserializer

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

/-- Bitized public word of a nested numeric circuit row table. -/
noncomputable abbrev bitizedRowsEncoding :
    BitEncoding (List (List ℕ)) :=
  bitizedEncoding
    (encodeList (encodeList encodeNat))
    SequentialBooleanCircuit.encodeRawGateRows_injective

/-- Checked parser from the bitized public row-table word to nested
canonical Boolean frames of binary naturals. -/
noncomputable def toCanonical :
    Program (List (List ℕ)) (List (List ℕ))
      bitizedRowsEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  ((mapFramedList Potts.bitizedNaturalListToFramed).comp
    (bitizedStatementListToFramedProgram
      (encodeList encodeNat)
      encodeNatList_injective
      SequentialBooleanCircuit.encodeRawGateRows_injective
      (fun row => wrapped_encodeList encodeNat row
        (by intro number _; exact bracketWord_encodeNat number)))).transport
    id (by intro rows; change rows.map id = rows; simp)

/-- The canonical rows program returns its input rows unchanged. -/
@[simp] theorem toCanonical_run (rows : List (List ℕ)) :
    toCanonical.run rows = rows := rfl

end SymPlGH.Problem.CircuitRowsDeserializer
