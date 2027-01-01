module

public import SymPlGH.Problem.Native.NativeBlackLeafTipGroup

/-!
# Read a detached word at the selected original black-leaf address

The retired dart selects both the physical shore and the grouped
host address. The original dart numeral stays with the newly written
word, whose inputs retain their current directory bindings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Source.MapCode
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafNumberedTipWord := natBitEncoding
abbrev Pair_blackLeafNumberedTipWord := prodBitEncoding N_blackLeafNumberedTipWord N_blackLeafNumberedTipWord
abbrev Names_blackLeafNumberedTipWord := listBitEncoding N_blackLeafNumberedTipWord
abbrev BlackLeafNumberedTipWord.RootWords := listBitEncoding (listBitEncoding physicalRootPortBits)
open BlackLeafNumberedTipWord
abbrev BlackLeafNumberedTipWord.GroupData := prodBitEncoding groupedWordStateBits Names_blackLeafNumberedTipWord
abbrev DirectoryData := prodBitEncoding GroupData Pair_blackLeafNumberedTipWord
abbrev MoveData := prodBitEncoding fieldedCheckerboardStepBits RootWords

/-- The input of the numbered tip reader. -/
abbrev BlackLeafNumberedTipInput :=
  ((GroupedWordState × List ℕ) × (ℕ × ℕ)) × (FieldedCheckerboardStep × List (List DecoratedRootSlot))
/-- The bit encoding of `BlackLeafNumberedTipInput`, as pairs of `DirectoryData` and `MoveData`. -/
abbrev blackLeafNumberedTipInputBits : BitEncoding BlackLeafNumberedTipInput :=
  prodBitEncoding DirectoryData MoveData

/-- A numbered tip: a number and a grouped word state. -/
abbrev BlackLeafNumberedTip := ℕ × GroupedWordState
/-- The bit encoding of `BlackLeafNumberedTip`, as pairs of `N` and `groupedWordStateBits`. -/
abbrev blackLeafNumberedTipBits : BitEncoding BlackLeafNumberedTip :=
  prodBitEncoding N_blackLeafNumberedTipWord groupedWordStateBits

attribute [local irreducible] blackLeafTipGroupProgram blackLeafTipHostGroupProgram blackLeafStepBasePortsProgram
  publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  {side : Bool} (H : CheckerboardEncoderControl R side (if side then rc else lc) embed)

private abbrev CutInput := FieldedEvenEdgefulInput R
private abbrev trace (x : CutInput (R := R)) := (fieldedEvenCheckerboardTraceProgram R).run x

end SymPlGH.Record
