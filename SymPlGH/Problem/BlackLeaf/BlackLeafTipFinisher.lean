module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedStack
public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipCommonClosure

/-!
# Close the counted word of the actual black-leaf tip

The final word keeps the retiring numeral and the selected paid
host handle. A right tip is swept on its existing measured arc
before the two words are grouped under the occupied counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured Matrix SymPlGH.Record.SavedHostTree
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators Matrix

abbrev N_blackLeafTipFinisher := natBitEncoding
abbrev W_blackLeafTipFinisher := addressedWordBits
abbrev Names_blackLeafTipFinisher := listBitEncoding N_blackLeafTipFinisher
abbrev BlackLeafTipFinisher.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
open BlackLeafTipFinisher
abbrev BlackLeafTipFinisher.Arc := prodBitEncoding Names_blackLeafTipFinisher Tokens
abbrev Data_blackLeafTipFinisher := prodBitEncoding (prodBitEncoding N_blackLeafTipFinisher N_blackLeafTipFinisher) (optionBitEncoding Arc)
abbrev Input_blackLeafTipFinisher := prodBitEncoding blackLeafNumberedTipBits Data_blackLeafTipFinisher

/-- The input of the tip finisher. -/
abbrev BlackLeafTipFinishInput := BlackLeafNumberedTip × ((ℕ × ℕ) × Option (List ℕ × List ArchivedHostToken))

/-- Group the paid host and retiring tip, with the right-arc
crossing here exactly when the physical tip is on the right. -/
def blackLeafTipFinishProgram :
    Program BlackLeafTipFinishInput BlackLeafNumberedTip Input_blackLeafTipFinisher blackLeafNumberedTipBits := by
  let tip := projectFirst blackLeafNumberedTipBits Data_blackLeafTipFinisher
  let data := projectSecond blackLeafNumberedTipBits Data_blackLeafTipFinisher
  let owner := (projectFirst N_blackLeafTipFinisher groupedWordStateBits).comp tip
  let word := (projectSecond N_blackLeafTipFinisher groupedWordStateBits).comp tip
  let roots := (projectFirst (prodBitEncoding N_blackLeafTipFinisher N_blackLeafTipFinisher) (optionBitEncoding Arc)).comp data
  let empty := (projectFirst N_blackLeafTipFinisher N_blackLeafTipFinisher).comp roots
  let host := (projectSecond N_blackLeafTipFinisher N_blackLeafTipFinisher).comp roots
  let sweep := (projectSecond (prodBitEncoding N_blackLeafTipFinisher N_blackLeafTipFinisher) (optionBitEncoding Arc)).comp data
  let arc := (optionGetD Arc ([],[])).comp sweep
  let names := (projectFirst Names_blackLeafTipFinisher Tokens).comp arc
  let path := (projectSecond Names_blackLeafTipFinisher Tokens).comp arc
  let crossed := rightTipArcWordProgram.comp ((word.fanout names).fanout path)
  let ready := (selectByBool groupedWordStateBits).comp (((optionIsSome Arc).comp sweep).fanout (crossed.fanout word))
  let words := (projectFirst W_blackLeafTipFinisher N_blackLeafTipFinisher).comp ready
  let root := (projectSecond W_blackLeafTipFinisher N_blackLeafTipFinisher).comp ready
  let args := (consFramedList N_blackLeafTipFinisher).comp (host.fanout ((singletonFramedList N_blackLeafTipFinisher).comp root))
  exact owner.fanout (groupedWordProgram.comp ((words.fanout empty).fanout args))

attribute [local irreducible] rightTipArcWordProgram groupedWordProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Entry" H => NativeFringeEntry sources one H
local notation "Fringe" H => NativeHostFringeAt (sources := sources) (one := one) H
local notation "tape" => NativeSourceOneSegment.tape L V letter

variable {m : ℕ} {old : WordDag ℕ m} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip old letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V

end SymPlGH.Record
