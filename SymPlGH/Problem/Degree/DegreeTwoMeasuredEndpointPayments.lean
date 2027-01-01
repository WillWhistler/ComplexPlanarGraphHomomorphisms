module

public import SymPlGH.Problem.Degree.DegreeTwoEndpointPaidFan
public import SymPlGH.Problem.Degree.DegreeTwoWrappedPackets

/-!
# Read the paid endpoint fan from each emitted visit

Both lists refer to one opened receipt. An address used on the
second fan can name a packet allocated by the first fan. Each
field charge is read at that literal address and on the root
selected by the corresponding original flag.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k

end SymPlGH.Record
