module

public import SymPlGH.Problem.Native.NativeHostFringeStripWords
public import SymPlGH.Problem.Native.NativeBlackLeafTipTrace
public import SymPlGH.Problem.ArchivedHostStripPackets

/-!
# Carry a detached right-tip column across an opposite fringe

The inverse crossing in the right-arc trace bends to the genuine
mate of the same left fringe packet. The two left input coordinates
remain external to the tip's own old word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.NativeHostFringeAt

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeFringePlacement
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeHostFringeAt (sources := sources) (one := one) L
local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V

/-- The original left input and the new input of that same fringe
are the two ends of the word carried along the detached tip. -/
def rightTipAcrossFringe (tip : Right) (left : Left) (newInput : left.entry.Index) : Right :=
  ⟨ofPlacement (rightAfter L V tip.entry.placement left.entry.packet.dual),
    (left.input,(tip.input,newInput))⟩

end SymPlGH.Record.NativeHostFringeAt
