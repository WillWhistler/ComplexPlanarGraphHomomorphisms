module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripValue
public import SymPlGH.Problem.Native.NativeDegreeTwoPassageRead
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.Degree.DegreeTwoLedgerProgram

/-!
# Move the old strip through the COPY fan on the same packet

The reverse visits have the original occupied coordinates. Their
product vanishes when the surviving COPY colours disagree. On an
agreed contour it is the single shore block used by the opened host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.UnitEquation SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {A : NativePacketCut R embed word currents X}
  (W : NativePacketPassage A side colour)

/-- Reverse passage from the remaining colour at the graft to
the old colour on this arm of the physically original COPY fan. -/
def reverseCopyBlock (old new : I) : Matrix X X ℂ :=
  Matrix.of fun u v => W.operatorᴴ (old,u) (v,new)

private abbrev Pins := Fin n → Fin l ⊕ Fin r
local notation "pin" => singleHostNumbering colour

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

end SymPlGH.TwoSorted.NativePacketPassage

namespace SymPlGH.Record.NativeArchivedHostStrip

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (strip : NativeArchivedHostStrip words letters sources one)

/-- The two physical shores use the reverse of their own paid
passage on this registered packet. -/
def reverseCopyBlock (side : Bool) (old new : I) : Matrix strip.Carrier strip.Carrier ℂ :=
  if side then strip.packet.right.reverseCopyBlock old new else strip.packet.left.reverseCopyBlock old new

variable [Nonempty I]

end SymPlGH.Record.NativeArchivedHostStrip
