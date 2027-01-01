module

public import SymPlGH.Source.Numeric.NumericChordLocalSwitchProgram
public import SymPlGH.Source.Numeric.NumericChordSwitchCurveProgram

/-!
# Check one addressed switch on printed tables

Read the selected port and mate rows. The local test checks the old
mates, endpoint order and separating chords. The global test reads
the two selected physical flags against the complete curve tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordSwitchCandidateProgram := natBitEncoding
abbrev NumericChordSwitchCandidateProgram.LN := listBitEncoding N_numericChordSwitchCandidateProgram
open NumericChordSwitchCandidateProgram
abbrev NumericChordSwitchCandidateProgram.LLN := listBitEncoding LN
abbrev NumericChordSwitchCandidateProgram.NN := prodBitEncoding N_numericChordSwitchCandidateProgram N_numericChordSwitchCandidateProgram
abbrev B_numericChordSwitchCandidateProgram := boolBitEncoding
abbrev NumericChordSwitchCandidateProgram.Ends := numericChordEndpointsBits
abbrev NumericChordSwitchCandidateProgram.AddressBits := prodBitEncoding N_numericChordSwitchCandidateProgram Ends
abbrev NumericChordSwitchCandidateProgram.RowRequestBits := prodBitEncoding LN AddressBits

/-- The complete curve connectivity columns and the two lists of local
rows, first the physical flags, then the local mate positions. -/
abbrev NumericChordSwitchTables := NumericCurveTables × (List (List ℕ) × List (List ℕ))

/-- The bit encoding of the tables used to check a chord switch. -/
abbrev numericChordSwitchTablesBits := prodBitEncoding numericCurveTablesBits (prodBitEncoding LLN LLN)

/-- A site, a cyclic starting position, and the four selected cut positions. -/
abbrev NumericChordSwitchIndex := ℕ × (ℕ × NumericChordEndpoints)

/-- The bit encoding of a switch index: a number and an address. -/
abbrev numericChordSwitchIndexBits := prodBitEncoding N_numericChordSwitchCandidateProgram AddressBits
/-- The bit encoding of chord switch requests: tables and an index. -/
abbrev numericChordSwitchRequestBits := prodBitEncoding numericChordSwitchTablesBits numericChordSwitchIndexBits

noncomputable def numericChordSwitchFlagsProgram :
    Program (List ℕ × (ℕ × NumericChordEndpoints)) (ℕ × ℕ) RowRequestBits NN := by
  let row := projectFirst LN AddressBits
  let address := projectSecond LN AddressBits
  let width := (lengthFramedList N_numericChordSwitchCandidateProgram).comp row
  let cut := (projectFirst N_numericChordSwitchCandidateProgram Ends).comp address
  let ends := (projectSecond N_numericChordSwitchCandidateProgram Ends).comp address
  let a := (projectFirst N_numericChordSwitchCandidateProgram N_numericChordSwitchCandidateProgram).comp ((projectFirst NN NN).comp ends)
  let c := (projectFirst N_numericChordSwitchCandidateProgram N_numericChordSwitchCandidateProgram).comp ((projectSecond NN NN).comp ends)
  let first := numericPortFromCutProgram.comp (width.fanout (cut.fanout a))
  let second := numericPortFromCutProgram.comp (width.fanout (cut.fanout c))
  let flagA := (selectFramedListGetD N_numericChordSwitchCandidateProgram 0).comp (first.fanout row)
  let flagC := (selectFramedListGetD N_numericChordSwitchCandidateProgram 0).comp (second.fanout row)
  exact flagA.fanout flagC

/-- Standard polynomial-time TM2 verification of a single supplied
address on its printed local and physical mate tables. -/
noncomputable def numericChordSwitchCandidateProgram :
    Program (NumericChordSwitchTables × NumericChordSwitchIndex) Bool numericChordSwitchRequestBits B_numericChordSwitchCandidateProgram := by
  let tables := projectFirst numericChordSwitchTablesBits numericChordSwitchIndexBits
  let request := projectSecond numericChordSwitchTablesBits numericChordSwitchIndexBits
  let site := (projectFirst N_numericChordSwitchCandidateProgram AddressBits).comp request
  let address := (projectSecond N_numericChordSwitchCandidateProgram AddressBits).comp request
  let physical := (projectFirst numericCurveTablesBits (prodBitEncoding LLN LLN)).comp tables
  let rows := (projectSecond numericCurveTablesBits (prodBitEncoding LLN LLN)).comp tables
  let portRows := (projectFirst LLN LLN).comp rows
  let mateRows := (projectSecond LLN LLN).comp rows
  let port := (selectFramedListGetD LN []).comp (site.fanout portRows)
  let mate := (selectFramedListGetD LN []).comp (site.fanout mateRows)
  let localCheck := numericChordLocalSwitchProgram.comp (mate.fanout address)
  let flags := numericChordSwitchFlagsProgram.comp (port.fanout address)
  let curveCheck := numericChordSwitchCurveProgram.comp (physical.fanout flags)
  exact andBoolProgram.comp (localCheck.fanout curveCheck)

end SymPlGH.Source
