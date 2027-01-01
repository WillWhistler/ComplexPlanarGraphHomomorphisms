module

public import SymPlGH.Problem.Native.NativeOccupiedWordShape
public import SymPlGH.Problem.Native.NativeOccupiedTwoBankNaturality

/-!
# Change the parentheses of one literal charged packet

The same paid projector gives both comparison maps. Its copied
indices keep the original shore, current and occupied coordinate
at each physical position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOccupiedCut

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X S : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

variable (W Z : OrderedWord u) (A : NativeMarkedSourcePacket sources one one u p X)

/-- Read the given packet against the specified brackets,
in its unchanged native coordinate set. -/
abbrev OrderedWord.chartedPacket : Σ B : NativeOccupiedCut.Category R embed, Chart R embed B X :=
  chartOf W.marks (W.packet A).cut

section Passage

variable {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (host : CheckerboardEncoderControl R side colour embed)
  {U V : MixedMatrixWord} (a : MarkedOwnerCut U) (b : MarkedOwnerCut V)
  {x : Fin a.length → R.PortCurrent} {y : Fin b.length → R.PortCurrent}
  {F : NativePacketCut R embed a.shores x X} {G : NativePacketCut R embed b.shores y X}
  (first : NativePacketPassage F side colour) (last : NativePacketPassage G side colour)

local notation "Host" => chartOf (MarkedOwnerCut.site side) (CheckerboardEncoderControl.hostPacketCut host)

end Passage

end SymPlGH.TwoSorted.NativeOccupiedCut
