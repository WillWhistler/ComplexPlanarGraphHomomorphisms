module

public import SymPlGH.Problem.BlackLeaf.BlackLeafPersistentRecord
public import SymPlGH.Problem.Initial.InitialSharedDecoderTape

/-!
# Earlier dependencies of the shared physical owner rows
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeRailPiece

variable {Kind : Type} {a w cols : ℕ}

local notation "RawBundle" => Fin cols → OwnerCornerInstruction Kind a w cols

/-- Every nonempty physical child seat addresses an earlier bundle. -/
def RawOwnerTapeEarlier (rows : List RawBundle) : Prop :=
  ∀ (i : ℕ) (bundle : RawBundle), rows[i]? = some bundle →
    ∀ (c : Fin cols) (p : Fin w) (child : OwnerColumn cols), (bundle c).2 p = some child → child.1 < i

end SymPlGH.Record
