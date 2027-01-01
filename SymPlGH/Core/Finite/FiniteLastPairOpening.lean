module

public import SymPlGH.Core.Finite.FiniteBoundaryPairing

/-!
# Finite adjunction for closing the final two boundary ports

This module is tensor algebra only. It identifies the reversed-boundary
adjoint of diagonal contraction with an equality strand placed before
the context. A separate bridge certifies that tensor as an actual
fixed-palette planar diagram with legal shore colours.
-/

@[expose] public section

namespace SymPlGH

variable {F : Type} [Field F] {d : ℕ}

/-- Diagonally contract the final two ports of a boundary tensor. -/
def diagonalFinalPair (n : ℕ)
    (value : boundaryTensor (F := F) (d := d) (n + 2)) :
    boundaryTensor (F := F) (d := d) n :=
  fun outer => ∑ state : Domain d,
    value (Fin.append outer ![state, state])

end SymPlGH
