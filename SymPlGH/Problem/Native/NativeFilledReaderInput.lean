module

public import SymPlGH.Problem.Native.NativeFilledReaderChannel
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnComposition
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder

/-!
# Insert the original filled state into its whole passage
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {side : Bool} {word : Fin n → Bool}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "Id" => (1 : Matrix I I ℂ)

variable [Nonempty I] [DecidableEq X]

end SymPlGH.TwoSorted
