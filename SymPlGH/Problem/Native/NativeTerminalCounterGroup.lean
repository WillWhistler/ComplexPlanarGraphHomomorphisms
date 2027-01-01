module

public import SymPlGH.Problem.Native.NativeCounterAnchorWord
public import SymPlGH.Problem.Native.NativeCounterReaderWord
public import SymPlGH.Problem.Native.NativeGroupedFringeRows

/-!
# The counter-reader on each original ordered group

The ambient basis follows the same tensor order as the actual
fringe packets. The grouped decoder reads the product of the
individual dense rows at its one retained control colour.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "Entry" => NativeFringeEntry sources one host

/-- A placed ambient basis on this literal signed fringe word. -/
structure CounterCut (entry : Entry) where
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  cut : NativePacketCut R embed entry.word entry.current Index
  columns : cut.FieldBasisColumns

attribute [instance] CounterCut.finiteIndex CounterCut.decidableIndex

variable [Nonempty I]
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

end SymPlGH.TwoSorted.NativeFringeEntry
