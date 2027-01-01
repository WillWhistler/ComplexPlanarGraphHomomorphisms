module

public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Problem.Marked.MarkedNativeFactorGram
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.NormalizedKrausChannel
/-!
# Native placement of the complete checkerboard return

The full two-input return is read on the marked packet chart.
The turned factor has the original input and output colours
as its two adjacent rows. The auxiliary chart is conjugated
when its coordinates move from the outputs to the columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {C X Y : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype X] [DecidableEq X] [Fintype Y]

local notation "Colour" => Fin l ⊕ Fin r

variable {control side : Bool} {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
variable (G : MarkedRectangularOperator R ![control,side] (Fin.snoc word side)
  ![0,0] (Fin.snoc current 0))
variable (packet : Y ↪ (Fin n → Fin l ⊕ Fin r)) (controlColour colour : C ↪ (Fin l ⊕ Fin r))
variable (packetComplete : ∀ a, (∀ j, shoreSide (a j) = word j) → a ∈ Set.range packet)
variable (controlComplete : ∀ a, shoreSide a = control → a ∈ Set.range controlColour)
variable (embed : P.field.K →+* ℂ) (mirror : MarkedMirrorPlacement R)
variable (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
variable (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
variable (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y)))

include packetComplete controlComplete edge left right

end SymPlGH.TwoSorted
