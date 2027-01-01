module

public import SymPlGH.Source.Numeric.NumericChordSwitchCandidateProgram
public import SymPlGH.Source.Fixed.FixedPairingChordAddressSearch
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Print the cubic roster of addressed chord switches

At each displayed vertex, enumerate its cyclic cuts. At a cut, the
indexed mate row supplies the two anchored chords. The Cartesian
product keeps the same first-endpoint order as the finite selector.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

abbrev N_numericChordSwitchRosterProgram := natBitEncoding
abbrev NumericChordSwitchRosterProgram.LN := listBitEncoding N_numericChordSwitchRosterProgram
open NumericChordSwitchRosterProgram
abbrev NumericChordSwitchRosterProgram.LLN := listBitEncoding LN
abbrev NumericChordSwitchRosterProgram.NN := prodBitEncoding N_numericChordSwitchRosterProgram N_numericChordSwitchRosterProgram
abbrev VertexBits := prodBitEncoding N_numericChordSwitchRosterProgram LN
abbrev NumericChordSwitchRosterProgram.Address := numericChordSwitchIndexBits
abbrev NumericChordSwitchRosterProgram.Addresses := listBitEncoding Address
abbrev CutRowBits := prodBitEncoding NN LN
abbrev NumericChordSwitchRosterProgram.Ends := numericChordEndpointsBits

/-- Enumerate pairs of anchors in one rebased mate row. -/
noncomputable def numericChordSwitchCutCandidatesProgram :
    Program ((ℕ × ℕ) × List ℕ) (List NumericChordSwitchIndex) CutRowBits Addresses := by
  let siteAndCut := projectFirst NN LN
  let row := projectSecond NN LN
  let chords := (enumerateFramedList N_numericChordSwitchRosterProgram).comp row
  let pairs := (cartesianFramedList NN NN).comp (chords.fanout chords)
  exact (retainedWordRow (associateRightProduct N_numericChordSwitchRosterProgram N_numericChordSwitchRosterProgram Ends)).comp (siteAndCut.fanout pairs)

noncomputable def numericChordSwitchAtCutProgram :
    Program ((ℕ × List ℕ) × ℕ) (List NumericChordSwitchIndex) (prodBitEncoding VertexBits N_numericChordSwitchRosterProgram) Addresses := by
  let vertex := projectFirst VertexBits N_numericChordSwitchRosterProgram
  let cut := projectSecond VertexBits N_numericChordSwitchRosterProgram
  let site := (projectFirst N_numericChordSwitchRosterProgram LN).comp vertex
  let row := (projectSecond N_numericChordSwitchRosterProgram LN).comp vertex
  let rebased := numericChordRebaseMateRowProgram.comp (row.fanout cut)
  exact numericChordSwitchCutCandidatesProgram.comp ((site.fanout cut).fanout rebased)

@[simp] theorem numericChordSwitchAtCutProgram_run (site cut : ℕ) (row : List ℕ) :
    numericChordSwitchAtCutProgram.run ((site,row),cut) = numericChordSwitchCutCandidatesProgram.run
      ((site,cut),numericChordRebaseMateRowProgram.run (row,cut)) := by
  simp [numericChordSwitchAtCutProgram]

/-- Print all cuts and anchor pairs of one numbered vertex. -/
noncomputable def numericChordSwitchRowCandidatesProgram :
    Program (ℕ × List ℕ) (List NumericChordSwitchIndex) VertexBits Addresses := by
  let row := projectSecond N_numericChordSwitchRosterProgram LN
  let cuts := ((mapFramedList (projectFirst N_numericChordSwitchRosterProgram N_numericChordSwitchRosterProgram)).comp (enumerateFramedList N_numericChordSwitchRosterProgram)).comp row
  let cutGroups := (retainedWordRow numericChordSwitchAtCutProgram).comp
    ((Program.identity VertexBits).fanout cuts)
  exact (flattenFramedList Address).comp cutGroups

/-- Costed complete roster in vertex, cut, first anchor, second anchor order. -/
noncomputable def numericChordSwitchRosterProgram :
    Program (List (List ℕ)) (List NumericChordSwitchIndex) LLN Addresses :=
  (flattenFramedList Address).comp
    ((mapFramedList numericChordSwitchRowCandidatesProgram).comp (enumerateFramedList LN))

end SymPlGH.Source
