module

public import SymPlGH.Problem.Native.NativeFringeInterchangeRead
public import SymPlGH.Problem.Paid.PaidBlackFringeReplayTape

/-!
# Retain the signed payment at a numbered fringe entry

An entry keeps its own index, ordered shores and currents. A
swap reads the two actual adjacent entries named by the tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}

/-- One paid fringe entry with its literal ordered input cut. -/
structure NativeFringeEntry (source : U → PlacedCheckerboardSource R false true lc rc embed) (one : U)
    {side : Bool} (host : CheckerboardEncoderControl R side (if side then rc else lc) embed) where
  arity : ℕ
  word : Fin arity → Bool
  current : Fin arity → R.PortCurrent
  Index : Type
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  packet : NativeMarkedSourcePacket source one one word current Index
  placement : NativeFringePlacement packet host

attribute [instance] NativeFringeEntry.finiteIndex NativeFringeEntry.decidableIndex

namespace NativeFringeEntry

variable {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeFringeEntry source one L
local notation "Right" => NativeFringeEntry source one V
local notation "Roster" => List (NamedHostFringe Left Right)

/-- Store the given paid decoder and original packet at the
same slot. The field payment is retained verbatim. -/
def ofPlacement {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {u : Fin n → Bool}
    {p : Fin n → R.PortCurrent} {packet : NativeMarkedSourcePacket source one one u p X}
    {side : Bool} {C : CheckerboardEncoderControl R side (if side then rc else lc) embed}
    (F : NativeFringePlacement packet C) : NativeFringeEntry source one C :=
  ⟨n,u,p,X,packet,F⟩

end NativeFringeEntry
end SymPlGH.TwoSorted
