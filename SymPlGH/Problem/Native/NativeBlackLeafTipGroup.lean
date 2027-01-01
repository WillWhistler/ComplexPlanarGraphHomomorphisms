module

public import SymPlGH.Problem.Native.NativeGroupedFringeWordBinding
public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafFringes
public import SymPlGH.Problem.Fielded.FieldedBlackLeafBasePorts
public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots

/-!
# Write the original retiring tip's signed decoder word

The selected host's grouped root occupies the former black
anchor. The remaining inputs are the actual ordered visits of
the departing tip, read through their current word bindings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_nativeBlackLeafTipGroup := natBitEncoding
abbrev Names_nativeBlackLeafTipGroup := listBitEncoding N_nativeBlackLeafTipGroup
abbrev NativeBlackLeafTipGroup.RootWords := listBitEncoding (listBitEncoding physicalRootPortBits)
open NativeBlackLeafTipGroup
abbrev NativeBlackLeafTipGroup.GroupData := prodBitEncoding (prodBitEncoding groupedWordStateBits Names_nativeBlackLeafTipGroup) N_nativeBlackLeafTipGroup
abbrev NativeBlackLeafTipGroup.Tip := prodBitEncoding fieldedCheckerboardStepBits RootWords
abbrev Pair_nativeBlackLeafTipGroup := prodBitEncoding N_nativeBlackLeafTipGroup N_nativeBlackLeafTipGroup
abbrev AtShore := prodBitEncoding fieldedCheckerboardStepBits Pair_nativeBlackLeafTipGroup

/-- The input of the tip group writer. -/
abbrev BlackLeafTipGroupInput :=
  ((GroupedWordState × List ℕ) × ℕ) × (FieldedCheckerboardStep × List (List DecoratedRootSlot))
/-- The bit encoding of pairs of `GroupData` and `Tip`. -/
abbrev blackLeafTipGroupInputBits := prodBitEncoding GroupData Tip

attribute [local irreducible] groupedFringeWordProgram blackLeafStepOldFringesProgram

/-- Group the signed host root with the original departing root's
ordered old fringe visits. Only the word table and new address are
returned. The extra host binding is local to the compiler. -/
def blackLeafTipGroupProgram : Program BlackLeafTipGroupInput GroupedWordState
    blackLeafTipGroupInputBits groupedWordStateBits := by
  let data := projectFirst GroupData Tip
  let old := (projectFirst (prodBitEncoding groupedWordStateBits Names_nativeBlackLeafTipGroup) N_nativeBlackLeafTipGroup).comp data
  let words := (projectFirst groupedWordStateBits Names_nativeBlackLeafTipGroup).comp old
  let directory := (projectSecond groupedWordStateBits Names_nativeBlackLeafTipGroup).comp old
  let host := (projectSecond (prodBitEncoding groupedWordStateBits Names_nativeBlackLeafTipGroup) N_nativeBlackLeafTipGroup).comp data
  let counts := (lengthFramedList N_nativeBlackLeafTipGroup).comp directory
  let visited := blackLeafStepOldFringesProgram.comp (projectSecond GroupData Tip)
  let names := (mapFramedList (projectSecond boolBitEncoding N_nativeBlackLeafTipGroup)).comp visited
  let singleton := singletonFramedList N_nativeBlackLeafTipGroup
  let push := appendFramedList N_nativeBlackLeafTipGroup
  let current := push.comp (directory.fanout (singleton.comp host))
  let selected := push.comp ((singleton.comp counts).fanout names)
  exact groupedFringeWordProgram.comp (words.fanout (current.fanout selected))

/-- Read the grouped address on the shore of the original
retiring flag. The input pair stores the left address first. -/
def blackLeafTipHostGroupProgram : Program (FieldedCheckerboardStep × (ℕ × ℕ)) ℕ AtShore N_nativeBlackLeafTipGroup := by
  let printed := blackLeafStepBasePortsProgram.comp (projectFirst fieldedCheckerboardStepBits Pair_nativeBlackLeafTipGroup)
  let tip := (projectFirst N_nativeBlackLeafTipGroup Pair_nativeBlackLeafTipGroup).comp printed
  let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp tip)
  let roots := projectSecond fieldedCheckerboardStepBits Pair_nativeBlackLeafTipGroup
  let left := (projectFirst N_nativeBlackLeafTipGroup N_nativeBlackLeafTipGroup).comp roots
  let right := (projectSecond N_nativeBlackLeafTipGroup N_nativeBlackLeafTipGroup).comp roots
  exact (selectByBool N_nativeBlackLeafTipGroup).comp (shore.fanout (right.fanout left))

open SymPlGH.Source.MapCode

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  {side : Bool} (H : CheckerboardEncoderControl R side (if side then rc else lc) embed)

local notation "Entry" => NativeFringeEntry sources one H

private abbrev CutInput := FieldedEvenEdgefulInput R
private abbrev trace (x : CutInput (R := R)) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
