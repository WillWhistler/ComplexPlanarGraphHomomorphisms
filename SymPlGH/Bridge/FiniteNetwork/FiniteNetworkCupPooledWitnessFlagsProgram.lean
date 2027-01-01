module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsRawFinite
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkCupPooledThresholdProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid flags for all pooled cup-witness rows

Every physical raw tuple row is paired with the corresponding pooled
cup coefficient, defaulting a missing coefficient to zero. A retained
vertex count pays for an exact unit-mass test on each row. The output
keeps every raw tuple record and attaches one Boolean flag; extra
witness coefficients are ignored. These total conventions also cover
malformed row and witness frames.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCupPooledWitnessFlagsProgram := natBitEncoding
abbrev Q_finiteNetworkCupPooledWitnessFlagsProgram := ratBitEncoding
abbrev B_finiteNetworkCupPooledWitnessFlagsProgram := boolBitEncoding
abbrev FiniteNetworkCupPooledWitnessFlagsProgram.LN := listBitEncoding N_finiteNetworkCupPooledWitnessFlagsProgram
open FiniteNetworkCupPooledWitnessFlagsProgram
abbrev FiniteNetworkCupPooledWitnessFlagsProgram.RawRow := prodBitEncoding N_finiteNetworkCupPooledWitnessFlagsProgram LN
abbrev Rows_finiteNetworkCupPooledWitnessFlagsProgram := listBitEncoding RawRow
abbrev QL_finiteNetworkCupPooledWitnessFlagsProgram := listBitEncoding Q_finiteNetworkCupPooledWitnessFlagsProgram
abbrev RQ := prodBitEncoding RawRow Q_finiteNetworkCupPooledWitnessFlagsProgram
abbrev NRQ := prodBitEncoding N_finiteNetworkCupPooledWitnessFlagsProgram RQ
abbrev FiniteNetworkCupPooledWitnessFlagsProgram.RB := prodBitEncoding RawRow B_finiteNetworkCupPooledWitnessFlagsProgram
abbrev Input_finiteNetworkCupPooledWitnessFlagsProgram := prodBitEncoding
  finiteNetworkFlagRawInputEncoding QL_finiteNetworkCupPooledWitnessFlagsProgram
abbrev FiniteNetworkCupPooledWitnessFlagsProgram.RawTail := prodBitEncoding
  (listBitEncoding unitBitEncoding) Rows_finiteNetworkCupPooledWitnessFlagsProgram

/-- Tag one tuple row and its pooled coordinate using the retained
physical occurrence count. -/
noncomputable def finiteNetworkPooledWitnessFlagEntryProgram :
    Program (ℕ × ((ℕ × List ℕ) × ℚ))
      ((ℕ × List ℕ) × Bool) NRQ RB := by
  let count : Program _ ℕ NRQ N_finiteNetworkCupPooledWitnessFlagsProgram := projectFirst N_finiteNetworkCupPooledWitnessFlagsProgram RQ
  let pair : Program _ ((ℕ × List ℕ) × ℚ) NRQ RQ :=
    projectSecond N_finiteNetworkCupPooledWitnessFlagsProgram RQ
  let row : Program _ (ℕ × List ℕ) NRQ RawRow :=
    (projectFirst RawRow Q_finiteNetworkCupPooledWitnessFlagsProgram).comp pair
  let coordinate : Program _ ℚ NRQ Q_finiteNetworkCupPooledWitnessFlagsProgram :=
    (projectSecond RawRow Q_finiteNetworkCupPooledWitnessFlagsProgram).comp pair
  let flag : Program _ Bool NRQ B_finiteNetworkCupPooledWitnessFlagsProgram :=
    finiteNetworkPooledUnitMassProgram.comp
      (count.fanout coordinate)
  exact row.fanout flag

/-- The witness flag entry program flags a row whose pooled mass is one. -/
@[simp] theorem finiteNetworkPooledWitnessFlagEntryProgram_run
    (count : ℕ) (row : ℕ × List ℕ) (coordinate : ℚ) :
    finiteNetworkPooledWitnessFlagEntryProgram.run
        (count, (row, coordinate)) =
      (row, decide ((count : ℚ) * coordinate = 1)) := by
  simp [finiteNetworkPooledWitnessFlagEntryProgram]

/-- Read all physical rows and pair them with the source-paid pooled
witness. Missing coordinates are zero, so they are never flagged. -/
noncomputable def finiteNetworkPooledWitnessFlagsProgram :
    Program (FiniteNetworkFlagRawInput × List ℚ)
      (List ((ℕ × List ℕ) × Bool))
      Input_finiteNetworkCupPooledWitnessFlagsProgram (listBitEncoding RB) := by
  let raw : Program _ FiniteNetworkFlagRawInput Input_finiteNetworkCupPooledWitnessFlagsProgram
      finiteNetworkFlagRawInputEncoding :=
    projectFirst finiteNetworkFlagRawInputEncoding QL_finiteNetworkCupPooledWitnessFlagsProgram
  let witness : Program _ (List ℚ) Input_finiteNetworkCupPooledWitnessFlagsProgram QL_finiteNetworkCupPooledWitnessFlagsProgram :=
    projectSecond finiteNetworkFlagRawInputEncoding QL_finiteNetworkCupPooledWitnessFlagsProgram
  let tail : Program _ (List Unit × List (ℕ × List ℕ))
      Input_finiteNetworkCupPooledWitnessFlagsProgram RawTail :=
    (projectSecond ShapeCode.rawBackedBitEncoding RawTail).comp raw
  let rows : Program _ (List (ℕ × List ℕ)) Input_finiteNetworkCupPooledWitnessFlagsProgram Rows_finiteNetworkCupPooledWitnessFlagsProgram :=
    (projectSecond (listBitEncoding unitBitEncoding) Rows_finiteNetworkCupPooledWitnessFlagsProgram).comp tail
  let count : Program _ ℕ Input_finiteNetworkCupPooledWitnessFlagsProgram N_finiteNetworkCupPooledWitnessFlagsProgram :=
    finiteNetworkFlagRawVertexCountProgram.comp raw
  let paired : Program _ (List ((ℕ × List ℕ) × ℚ))
      Input_finiteNetworkCupPooledWitnessFlagsProgram (listBitEncoding RQ) :=
    (zipFramedListsWithDefault RawRow Q_finiteNetworkCupPooledWitnessFlagsProgram 0).comp
      (rows.fanout witness)
  exact (retainedWordRow
    finiteNetworkPooledWitnessFlagEntryProgram).comp
      (count.fanout paired)

/-- The pooled witness flags program computes the witness flags. -/
@[simp] theorem finiteNetworkPooledWitnessFlagsProgram_run
    (raw : FiniteNetworkFlagRawInput) (witness : List ℚ) :
    finiteNetworkPooledWitnessFlagsProgram.run (raw, witness) =
      raw.2.2.mapIdx fun index row =>
        (row, decide ((raw.1.vertexCount : ℚ) *
          (witness[index]?.getD 0) = 1)) := by
  simp [finiteNetworkPooledWitnessFlagsProgram,
    zipFramedListsWithDefault_run,
    retainedWordRow_run, List.mapIdx_eq_ofFn, List.map_ofFn,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]
  congr 1
  funext index
  simp [finiteNetworkPooledWitnessFlagEntryProgram_run]
  rfl

end SymPlGH.Bridge
