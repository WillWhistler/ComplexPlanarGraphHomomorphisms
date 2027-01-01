module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue

/-!
# Adjacent pair contraction on actual palette spans

The numerical contraction is linear. When the selected ports are
physically adjacent and oppositely coloured, every generator is the
value of a certified glued diagram, so the map restricts to actual
palette spans. This module makes no quotient claim: radical
preservation requires an actual opening of each closing context.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.HalfEdge

variable {F : Type} [Field F] {d n : ℕ}

/-- Linear contraction of two boundary ports on the ambient tensor
space. -/
def contractBoundaryPairTensorLinear
    (first second : Fin n) (hdistinct : first ≠ second) :
    boundaryTensor (F := F) (d := d) n →ₗ[F]
      boundaryTensor (F := F) (d := d) (n - 2) where
  toFun value assignment :=
    contractBoundaryPair value first second
      (assignment ∘
        SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct)
  map_add' := by
    intro value other
    funext assignment
    simp [contractBoundaryPair, Finset.sum_add_distrib]
  map_smul' := by
    intro scalar value
    funext assignment
    simp [contractBoundaryPair, smul_eq_mul, Finset.mul_sum]

end SymPlGH.Bridge
