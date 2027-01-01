module

public import SymPlGH.Core.TiedProductPinEquality
public import SymPlGH.Problem.Four.FourPortNormalFactor

/-!
# Separate the slice factors of a four-port pin

Each pin initially has one decomposition for its full group-bit
assignment. Comparing the products on overlapping pins makes
the factor of a given group depend only on that group's bit.
The fully even diagonal detects a live entry at every overlap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped BigOperators Classical

variable {G K : Type} [Field K] {d : ℕ}

/-- A supplied product for each pin. A factor is read only on the
facet fixed by that pin. -/
structure FourPortPinProducts (group : Fin d → G) (table : (Fin d → Cube 4) → K) where
  scale : Fin 4 → (G → Bool) → Kˣ
  factor : Fin 4 → (G → Bool) → G → Cube 4 → K
  oneParity : ∀ j bits g, ∃ p : Bool, ∀ s, s j = bits g → fourPortOdd s ≠ p →
    factor j bits g s = 0
  read : ∀ j bits (s : Fin d → Cube 4), (∀ i, s i j = bits (group i)) →
    table s = (scale j bits : K) * ∏ i, factor j bits (group i) (s i)

namespace FourPortPinProducts

variable {group : Fin d → G} {table : (Fin d → Cube 4) → K}
variable (P : FourPortPinProducts group table)

end FourPortPinProducts

end SymPlGH.SheetSelector
