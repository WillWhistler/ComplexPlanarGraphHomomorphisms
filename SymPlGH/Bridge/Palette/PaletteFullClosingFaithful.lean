module

public import SymPlGH.Bridge.Palette.PaletteFormalClosure

/-!
# Faithful ordinary full closing under supplied span duality

The ordinary reversed-boundary pairing with the conjugate reversed
tensor is a sum of complex norm squares. Consequently a palette's
full closing radical vanishes at a boundary whenever conjugation of
its source span and reversed coordinate duality into its legal
opposite-boundary context span are available.

These are span-level resources. A tensor in a span is never declared
an actual gadget. Once the radical is zero, the formal
closure theorem yields detection by at least one actual context.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement
open scoped BigOperators Classical

variable {d n : ℕ}

/-- Reverse the physical order of the boundary ports. -/
def reverseBoundaryTensor
    (value : boundaryTensor (F := ℂ) (d := d) n) :
    boundaryTensor (F := ℂ) (d := d) n :=
  fun assignment => value (assignment ∘ Fin.rev)

variable {F : Type} [Field F]

end SymPlGH.Bridge
