module

public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnPlacement
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder
public import SymPlGH.Core.CarrierPassageTensorBlocks
/-!
# The marked return in its supported encoder chart

The curried graph has the original packet pins followed by
both host colours. Support of the whole return identifies that
same marked table with the compressed encoder's table in the
ambient chart. The common scalar is the original field scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C X Y B : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype B]
  {control side : Bool} {word : Fin n → Bool} {p : R.PortCurrent} {q : Fin n → R.PortCurrent}

local notation "Colour" => (Fin l ⊕ Fin r)
local notation "Id" => (1 : Matrix C C ℂ)
local notation "IdHost" => (1 : Matrix (C × C) (C × C) ℂ)

end SymPlGH.TwoSorted.MarkedRectangularOperator
