module

public import SymPlGH.Problem.Mixed.MixedEntranceHostValue

/-!
# A direct host rail carries one shared original host colour

The sum over both original singleton words and the host equality
matrix is the sum over one left colour at each actual host seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open scoped Matrix Classical BigOperators

variable {l r : ℕ} {H : Type} [Fintype H]

local notation "Pins" => (Fin 1 → Fin l ⊕ Fin r)
local notation "leftPins" => (fun p : H → Fin l => fun h => physicalLeftHostPin (r := r) (p h))

end SymPlGH.TwoSorted.NativeSourceOneRoster
