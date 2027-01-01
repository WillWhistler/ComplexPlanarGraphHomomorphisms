module

public import SymPlGH.Problem.Tied.TiedBinaryKernel

@[expose] public section

attribute [local simp] Function.swap

/-!
# A supported tied translation and a normalized kernel

The support mask supplies a tied translation contained in the
support. The reciprocal entries on it normalize one live entry
per column. The resulting nonzero trace puts the normalized
kernel in the all-ones component.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube xor)
open SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K G : Type} [Field K] [CharZero K] {d : ℕ}
variable {group : Fin d → G} (F : TiedBinaryFrame group K)

end SymPlGH.IsingProbes
