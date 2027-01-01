module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipSweepColumn
public import SymPlGH.Problem.Native.NativeHostCornerSweepTape
public import SymPlGH.Problem.Native.NativeFringePacketReplay
public import SymPlGH.Problem.Native.NativeSortedFringeWordGroups
/-!
# The counted tape for the actual first arc of a black leaf

The right sweep reads the numbered opposite leaves in their
original arc order. The placed decoder and the printed word use
those same signed packets and keep both of their old inputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured Matrix SymPlGH.Record.SavedHostTree
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators Matrix

abbrev N_blackLeafRightTipArcWord := natBitEncoding
abbrev Roots_blackLeafRightTipArcWord := listBitEncoding N_blackLeafRightTipArcWord
abbrev AtLeaf := archivedHostLeafPathBits
abbrev BlackLeafRightTipArcWord.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
open BlackLeafRightTipArcWord
abbrev BlackLeafRightTipArcWord.Current := prodBitEncoding groupedWordStateBits Roots_blackLeafRightTipArcWord
abbrev Input_blackLeafRightTipArcWord := prodBitEncoding Current Tokens

/-- The input of the right tip arc writer. -/
abbrev RightTipArcInput := (GroupedWordState × List ℕ) × List ArchivedHostToken

/-- Follow the original selected arc's actual right-sweep
rows and read each packet from its original occurrence binding. -/
def rightTipArcWordProgram : Program RightTipArcInput GroupedWordState Input_blackLeafRightTipArcWord groupedWordStateBits := by
  let state := projectFirst Current Tokens
  let tokens := projectSecond Current Tokens
  let path := cornerSweepTapeProgram.comp
    ((constant Input_blackLeafRightTipArcWord boolBitEncoding true).fanout tokens)
  let name := (projectFirst N_blackLeafRightTipArcWord (prodBitEncoding boolBitEncoding N_blackLeafRightTipArcWord)).comp
    (projectFirst archivedHostFringeBits Roots_blackLeafRightTipArcWord)
  let address := (selectFramedListGetD N_blackLeafRightTipArcWord 0).comp
    ((name.comp (projectSecond Roots_blackLeafRightTipArcWord AtLeaf)).fanout (projectFirst Roots_blackLeafRightTipArcWord AtLeaf))
  let read := (retainedWordRow address).comp
    (((projectSecond groupedWordStateBits Roots_blackLeafRightTipArcWord).comp state).fanout path)
  exact rightTipSweepTapeProgram.comp
    (((projectFirst groupedWordStateBits Roots_blackLeafRightTipArcWord).comp state).fanout read)

attribute [local irreducible] rightTipSweepTapeProgram rightTipArcWordProgram cornerSweepTapeProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  {m : ℕ} {old : WordDag ℕ m} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip old letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Left" => NativeHostFringeAt (sources := sources) (one := one) L
local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
