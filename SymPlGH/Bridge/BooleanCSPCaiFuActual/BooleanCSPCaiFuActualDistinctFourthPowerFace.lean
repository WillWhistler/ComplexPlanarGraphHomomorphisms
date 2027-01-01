module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinDistinctFace

/-!
# Fourth-power separation through the physical distinct-value face

Each selected zero/one pin multiplies every nonzero value on the
remaining face by one common nonzero factor. The full closest-pair
face therefore retains fourth-power separation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

/-- Distinct nonzero values of the table have distinct fourth powers. -/
def CaiFuFourthPowerSeparatesNonzero
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin n → Fin 2) → K) : Prop :=
  ∀ first second, table first ≠ 0 → table second ≠ 0 →
    table first ≠ table second →
    table first ^ 4 ≠ table second ^ 4

end SymPlGH.Bridge
