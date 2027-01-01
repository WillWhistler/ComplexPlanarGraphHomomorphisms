module

public import SymPlGH.Problem.Fielded.FieldedBlackLeafBasePorts
public import SymPlGH.Problem.DecoratedRootSplice

/-!
# Preserve the live root roster when retiring a black tip

Remove the old tip's row. At the base, remove the retired
white flag and put the grouped host fringe at the former
black flag. All other visits retain their previous order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured

abbrev N_blackLeafBaseRoster := natBitEncoding
abbrev Pair_blackLeafBaseRoster := prodBitEncoding N_blackLeafBaseRoster N_blackLeafBaseRoster
abbrev BlackLeafBaseRoster.Slot := physicalRootPortBits
open BlackLeafBaseRoster
abbrev BlackLeafBaseRoster.Word := listBitEncoding Slot
abbrev BlackLeafBaseRoster.Words := listBitEncoding Word
abbrev BlackLeafBaseRoster.Step := fieldedCheckerboardStepBits
abbrev Context_blackLeafBaseRoster := (ℕ × ℕ) × ℕ
abbrev BlackLeafBaseRoster.ContextBits := prodBitEncoding Pair_blackLeafBaseRoster N_blackLeafBaseRoster
abbrev BlackLeafBaseRoster.Frame := FieldedCheckerboardStep × (ℕ × List (List DecoratedRootSlot))
abbrev BlackLeafBaseRoster.FrameBits := prodBitEncoding Step (prodBitEncoding N_blackLeafBaseRoster Words)

def oldFlagProgram : Program ℕ DecoratedRootSlot N_blackLeafBaseRoster Slot :=
  (constant N_blackLeafBaseRoster boolBitEncoding false).fanout (Program.identity N_blackLeafBaseRoster)

def fringeProgram : Program ℕ DecoratedRootSlot N_blackLeafBaseRoster Slot :=
  (constant N_blackLeafBaseRoster boolBitEncoding true).fanout (Program.identity N_blackLeafBaseRoster)

def readWhite : Program Context_blackLeafBaseRoster DecoratedRootSlot ContextBits Slot :=
  oldFlagProgram.comp ((projectFirst N_blackLeafBaseRoster N_blackLeafBaseRoster).comp (projectFirst Pair_blackLeafBaseRoster N_blackLeafBaseRoster))

def BlackLeafBaseRoster.readBlack : Program Context_blackLeafBaseRoster DecoratedRootSlot ContextBits Slot :=
  oldFlagProgram.comp ((projectSecond N_blackLeafBaseRoster N_blackLeafBaseRoster).comp (projectFirst Pair_blackLeafBaseRoster N_blackLeafBaseRoster))

def replaceBlack : Program (Context_blackLeafBaseRoster × DecoratedRootSlot) DecoratedRootSlot
    (prodBitEncoding ContextBits Slot) Slot := by
  let env := projectFirst ContextBits Slot
  let old := projectSecond ContextBits Slot
  let singleton := (singletonFramedList Slot).comp old
  let selected := (rootWordHasPortProgram Slot).comp ((readBlack.comp env).fanout singleton)
  let new := fringeProgram.comp ((projectSecond Pair_blackLeafBaseRoster N_blackLeafBaseRoster).comp env)
  exact (selectByBool Slot).comp (selected.fanout (new.fanout old))

/-- Remove one obsolete nonphysical flag and keep the exact
anchored visit of the new physical decoder. -/
def blackLeafBaseWordProgram : Program (Context_blackLeafBaseRoster × List DecoratedRootSlot) (List DecoratedRootSlot)
    (prodBitEncoding ContextBits Word) Word := by
  let env := projectFirst ContextBits Word
  let row := projectSecond ContextBits Word
  let input := prodBitEncoding ContextBits Word
  let retained := projectFirst input Slot
  let flag := projectSecond input Slot
  let white := readWhite.comp (env.comp retained)
  let matchesWhite := (rootWordHasPortProgram Slot).comp (white.fanout ((singletonFramedList Slot).comp flag))
  let kept := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp matchesWhite
  let filtered := retainedFramedFilter input Slot row kept
  exact (retainedWordRow replaceBlack).comp (env.fanout filtered)

attribute [local irreducible] blackLeafStepBasePortsProgram blackLeafBaseWordProgram

/-- At a black leaf, retain all the old rows except the unique
retiring tip. The two retiring base ports are read from the
same selected step and replaced only at their old addresses. -/
def blackLeafStepRootRosterProgram : Program Frame (List (List DecoratedRootSlot)) FrameBits Words := by
  let old := projectFirst Step (prodBitEncoding N_blackLeafBaseRoster Words)
  let data := blackLeafStepBasePortsProgram.comp old
  let tip := (projectFirst N_blackLeafBaseRoster Pair_blackLeafBaseRoster).comp data
  let ports := (projectSecond N_blackLeafBaseRoster Pair_blackLeafBaseRoster).comp data
  let tail := projectSecond Step (prodBitEncoding N_blackLeafBaseRoster Words)
  let replacement := (projectFirst N_blackLeafBaseRoster Words).comp tail
  let words := (projectSecond N_blackLeafBaseRoster Words).comp tail
  let carried := prodBitEncoding FrameBits Word
  let row := projectSecond FrameBits Word
  let frame := projectFirst FrameBits Word
  let oldTip := oldFlagProgram.comp (tip.comp frame)
  let applies := (rootWordHasPortProgram Slot).comp (oldTip.fanout row)
  let keep : Program (Frame × List DecoratedRootSlot) Bool carried boolBitEncoding :=
    (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp applies
  let survivors := retainedFramedFilter FrameBits Word words keep
  exact (retainedWordRow blackLeafBaseWordProgram).comp ((ports.fanout replacement).fanout survivors)

end SymPlGH.Record
