module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanPayments
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackValue

/-!
# Field coefficients on the actual occupied stack cut

The counted correction uses the source's signed word even when the
source itself was an alias from an earlier split. Its per-arm
product reads the old strip at the two chosen internal coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

namespace NativeArchivedHostStrip

end NativeArchivedHostStrip

end SymPlGH.Record
