module

public import SymPlGH.Problem.NativeSource.NativeSourceOneFieldCharts
public import SymPlGH.Problem.BlackLeaf.BlackLeafStripFieldEntry
public import SymPlGH.Problem.SavedHostNativeOperator

/-!
# The original field passage on a marked occupied chart

A field lift of the selected chart supplies each normalized
matrix entry. Ordered concatenation contracts a single original
host colour, and genuine duality exchanges the two occupied ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin n → Bool} {charge : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed word charge X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour embed)

end SymPlGH.TwoSorted.NativePacketPassage

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one
local notation "K" => P.field.K

end SymPlGH.TwoSorted.NativeSourceOneSegment
