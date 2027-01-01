module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanLedger
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.Checkerboard.CheckerboardHostFringeInterchange
public import SymPlGH.Problem.Native.NativeHostCornerMoves

/-!
# The exact paid fan with one original decoder in the host interval

The interval derives its corner law from the actual decoder square.
The same named visits control the replay and its field correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.CopyPartition SymPlGH.UnitEquation
open SymPlGH.TwoSorted Matrix
open scoped Matrix Classical Kronecker

variable {G Site K C X : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
variable [Field K] [Fintype C] [Nonempty C] [DecidableEq C] [Fintype X] [DecidableEq X]

local notation "E" => ScalarLedger G k
local notation "P" => checkerboardRowProjection (K := ℂ)
local notation "Q" => checkerboardColumnProjection

end SymPlGH.Record
