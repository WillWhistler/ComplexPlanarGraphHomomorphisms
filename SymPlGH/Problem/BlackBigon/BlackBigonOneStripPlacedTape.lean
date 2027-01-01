module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripTape
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# Open the actual unary factor at the original live mark

The same resolved host tape supplies both product cuts. A read
requires a unary factor above the chosen corner and a bare marked
factor within its child.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackBigonOneStripPlacedTape := natBitEncoding
abbrev B_blackBigonOneStripPlacedTape := boolBitEncoding
abbrev BlackBigonOneStripPlacedTape.Mark := liveHostProjectorMarkBits
open BlackBigonOneStripPlacedTape
abbrev BlackBigonOneStripPlacedTape.Names := listBitEncoding N_blackBigonOneStripPlacedTape
abbrev BlackBigonOneStripPlacedTape.Hints := listBitEncoding unitBitEncoding
abbrev BlackBigonOneStripPlacedTape.Token := projectedHostTokenBits
abbrev BlackBigonOneStripPlacedTape.Tape := listBitEncoding Token
abbrev BlackBigonOneStripPlacedTape.Factors := listBitEncoding Tape
abbrev BlackBigonOneStripPlacedTape.Read := prodBitEncoding N_blackBigonOneStripPlacedTape (listBitEncoding projectedHostCornerStepBits)
abbrev BlackBigonOneStripPlacedTape.Source := prodBitEncoding N_blackBigonOneStripPlacedTape Hints
abbrev BlackBigonOneStripPlacedTape.Split := prodBitEncoding Factors (prodBitEncoding Tape Factors)
abbrev BlackBigonOneStripPlacedTape.Request := prodBitEncoding Mark Tape
abbrev Input_blackBigonOneStripPlacedTape := prodBitEncoding Request Names
abbrev Output_blackBigonOneStripPlacedTape := optionBitEncoding (prodBitEncoding Names
  (prodBitEncoding Tape (prodBitEncoding N_blackBigonOneStripPlacedTape (prodBitEncoding N_blackBigonOneStripPlacedTape N_blackBigonOneStripPlacedTape))))

def factorContainsMark : Program (LiveHostProjectorMark × List ProjectedHostToken) Bool Request B_blackBigonOneStripPlacedTape :=
  (optionIsSome Read).comp projectedHostCornerLookupProgram

def splitMarkedFactorProgram : Program (LiveHostProjectorMark × List (List ProjectedHostToken))
    (List (List ProjectedHostToken) × (List ProjectedHostToken × List (List ProjectedHostToken)))
    (prodBitEncoding Mark Factors) Split := by
  let rows := projectSecond Mark Factors
  let hits := (retainedWordRow factorContainsMark).comp ((projectFirst Mark Factors).fanout rows)
  let index := (firstIndexFramedList B_blackBigonOneStripPlacedTape).comp ((constant (prodBitEncoding Mark Factors) B_blackBigonOneStripPlacedTape true).fanout hits)
  let before := (takeFramedList Tape).comp (index.fanout rows)
  let selected := (selectFramedListGetD Tape []).comp (index.fanout rows)
  let after := (dropVariableFramedList Tape).comp ((successor.comp index).fanout rows)
  exact before.fanout (selected.fanout after)

def stripTokenRead : Program ProjectedHostToken (Option (ℕ × List Unit)) Token (optionBitEncoding Source) :=
  let leaf := prodBitEncoding (optionBitEncoding projectedHostLeafBits) Hints
  let binary := prodBitEncoding unitBitEncoding Hints
  let found := optionBitEncoding Source
  twoWaySumProgram (constant leaf found none) (twoWaySumProgram (optionSome Source) (constant binary found none))

def lastStripProgram : Program (List ProjectedHostToken)
    (Option (ℕ × List Unit)) Tape (optionBitEncoding Source) :=
  let index := subtractSucc.comp ((lengthFramedList Token).fanout (constant Tape N_blackBigonOneStripPlacedTape 0))
  stripTokenRead.comp ((selectFramedListGetD Token (.inl (none,[]))).comp (index.fanout (Program.identity Tape)))

/-- Open a single enclosing strip by looking up the original
live mark in its actual resolved product. -/
def blackBigonOneStripPlacedTapeProgram : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ)
    (Option BlackBigonOneStripTapeOutput) Input_blackBigonOneStripPlacedTape Output_blackBigonOneStripPlacedTape := by
  let source := projectFirst Request Names
  let mark := (projectFirst Mark Tape).comp source
  let tape := (projectSecond Mark Tape).comp source
  let split (t : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ)
      (List ProjectedHostToken) Input_blackBigonOneStripPlacedTape Tape) := splitMarkedFactorProgram.comp
          (mark.fanout (projectedHostFactorTapesProgram.comp t))
  let before (p : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ) _ Input_blackBigonOneStripPlacedTape Split) :=
    (projectFirst Factors (prodBitEncoding Tape Factors)).comp p
  let selected (p : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ) _ Input_blackBigonOneStripPlacedTape Split) :=
    (projectFirst Tape Factors).comp ((projectSecond Factors (prodBitEncoding Tape Factors)).comp p)
  let after (p : Program ((LiveHostProjectorMark × List ProjectedHostToken) × List ℕ) _ Input_blackBigonOneStripPlacedTape Split) :=
    (projectSecond Tape Factors).comp ((projectSecond Factors (prodBitEncoding Tape Factors)).comp p)
  let outer := split tape
  let original := selected outer
  let strip := lastStripProgram.comp original
  let info := (optionGetD Source (0,[])).comp strip
  let inner := split ((dropLastFramedList Token).comp original)
  let flag := selected inner
  let single := equal.comp (((lengthFramedList Token).comp flag).fanout (constant Input_blackBigonOneStripPlacedTape N_blackBigonOneStripPlacedTape 1))
  let good := (ofFiniteDomain (prodBitEncoding B_blackBigonOneStripPlacedTape B_blackBigonOneStripPlacedTape) B_blackBigonOneStripPlacedTape (fun p => p.1 && p.2)).comp
    (((optionIsSome Source).comp strip).fanout single)
  let registry := ((projectFirst N_blackBigonOneStripPlacedTape Hints).comp info).fanout (projectSecond Request Names)
  let outerSides := (before outer).fanout (after outer)
  let innerSides := (before inner).fanout (after inner)
  let aliases := blackBigonOneStripTapeProgram.comp (registry.fanout
    (outerSides.fanout (innerSides.fanout (((projectSecond N_blackBigonOneStripPlacedTape Hints).comp info).fanout flag))))
  exact (selectByBool Output_blackBigonOneStripPlacedTape).comp (good.fanout (aliases.fanout (constant Input_blackBigonOneStripPlacedTape Output_blackBigonOneStripPlacedTape none)))

attribute [local irreducible] lastStripProgram splitMarkedFactorProgram blackBigonOneStripTapeProgram

end SymPlGH.Record
