module

public import SymPlGH.Core.Physical.PhysicalPassage
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import SymPlGH.Problem.Marked.MarkedOwnerTracePairing
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Problem.Native.NativeFilledReaderChannel

/-!
# Read the opposite transparency of the actual closed root

The counit and genuine cup produce the same bent state before
and after an opposite passage. The two numbered chart entries
give the block equation used by the original-state completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH CopyPartition CategoryTheory MonoidalCategory NativeOwner
open OrderedCoordinateMatrix FixedReference ExactPairing
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {H Y : MarkedOwnerCut.Category R embed}
  (J : Chart R embed H) (K : Chart R embed Y)

local notation "E" => MarkedOwnerCut.Category R embed
local notation "U" => (Chart.unit (R := R) (embed := embed))

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
