module

public import SymPlGH.Problem.BlackLeaf.BlackLeafStackColumn
public import SymPlGH.Problem.BlackLeaf.BlackLeafOldTipPacket
public import SymPlGH.Problem.ArchivedHostLeafPacketTape

/-!
# Write a detached tip through all its original strip frames

The retiring numeral is kept beside its source word. The apparatus
for saved host leaves replays one lower register across the printed
upper registry. Each original visit adds three instructions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

abbrev N_blackLeafStackWord := natBitEncoding
abbrev B_blackLeafStackWord := boolBitEncoding
abbrev W_blackLeafStackWord := addressedWordBits
abbrev Names_blackLeafStackWord := listBitEncoding N_blackLeafStackWord
abbrev BlackLeafStackWord.Visits := listBitEncoding (prodBitEncoding N_blackLeafStackWord N_blackLeafStackWord)
open BlackLeafStackWord
abbrev BlackLeafStackWord.Tail := prodBitEncoding Names_blackLeafStackWord (prodBitEncoding B_blackLeafStackWord Visits)
abbrev Input_blackLeafStackWord := prodBitEncoding blackLeafNumberedTipBits Tail

/-- The input of the tip stack writer. -/
abbrev BlackLeafTipStackInput := BlackLeafNumberedTip × List ℕ × Bool × List (ℕ × ℕ)

/-- Curry each original registered strip onto the same numbered
tip, from the first split frame to the last. -/
def blackLeafTipStackWordProgram : Program BlackLeafTipStackInput BlackLeafNumberedTip Input_blackLeafStackWord
    blackLeafNumberedTipBits := by
  let tip := projectFirst blackLeafNumberedTipBits Tail
  let data := projectSecond blackLeafNumberedTipBits Tail
  let owner := (projectFirst N_blackLeafStackWord groupedWordStateBits).comp tip
  let state := (projectSecond N_blackLeafStackWord groupedWordStateBits).comp tip
  let words := (projectFirst W_blackLeafStackWord N_blackLeafStackWord).comp state
  let root := (projectSecond W_blackLeafStackWord N_blackLeafStackWord).comp state
  let original := (projectFirst Names_blackLeafStackWord (prodBitEncoding B_blackLeafStackWord Visits)).comp data
  let cut := (projectSecond Names_blackLeafStackWord (prodBitEncoding B_blackLeafStackWord Visits)).comp data
  let side := (projectFirst B_blackLeafStackWord Visits).comp cut
  let path := (mapFramedList (projectFirst N_blackLeafStackWord N_blackLeafStackWord)).comp ((projectSecond B_blackLeafStackWord Visits).comp cut)
  let leaf := (constant Input_blackLeafStackWord N_blackLeafStackWord 0).fanout (side.fanout root)
  let rows := (singletonFramedList archivedHostLeafPathBits).comp (leaf.fanout path)
  let lower := words.fanout ((singletonFramedList N_blackLeafStackWord).comp root)
  let opened := archivedHostLeafWordTapeProgram.comp (lower.fanout (original.fanout rows))
  let newWords := (projectFirst W_blackLeafStackWord Names_blackLeafStackWord).comp opened
  let newRoot := (selectFramedListGetD N_blackLeafStackWord 0).comp
    ((constant Input_blackLeafStackWord N_blackLeafStackWord 0).fanout ((projectSecond W_blackLeafStackWord Names_blackLeafStackWord).comp opened))
  exact owner.fanout (newWords.fanout newRoot)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

local notation "Fringe" side => NativeHostFringeAt (sources := sources) (one := one) (nativeFringeControl L V side)

variable (letter : ℕ → NativeSourceOneSegment sources one)
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
