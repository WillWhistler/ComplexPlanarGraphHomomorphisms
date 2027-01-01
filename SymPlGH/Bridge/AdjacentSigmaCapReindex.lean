module

public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapValue

/-!
# Reindex one adjacent σ-cap contraction

An assignment to a boundary with two adjacent ports is equivalent to
an assignment to all surviving ports and the two deleted colours.
This equivalence converts the one-colour σ-cap contraction into a sum
over all old assignments satisfying the cap equation. It keeps both
the port order and the orientation of the planar middle gluing
explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The first port `front` of an adjacent pair. -/
def adjacentFirstPort (front suffix : ℕ) :
    Fin (front + 2 + suffix) := ⟨front, by omega⟩

/-- The second port `front + 1` of an adjacent pair. -/
def adjacentSecondPort (front suffix : ℕ) :
    Fin (front + 2 + suffix) := ⟨front + 1, by omega⟩

/-- The inserted assignment has value `second` at the first adjacent port. -/
@[simp] theorem adjacentPairAssignment_firstPort
    (front suffix : ℕ)
    (assignment : Fin (front + suffix) → Domain d)
    (first second : Domain d) :
    adjacentPairAssignment front suffix assignment first second
      (adjacentFirstPort front suffix) = second := by
  simp [adjacentPairAssignment, adjacentFirstPort]

/-- The inserted assignment has value `first` at the second adjacent port. -/
@[simp] theorem adjacentPairAssignment_secondPort
    (front suffix : ℕ)
    (assignment : Fin (front + suffix) → Domain d)
    (first second : Domain d) :
    adjacentPairAssignment front suffix assignment first second
      (adjacentSecondPort front suffix) = first := by
  simp [adjacentPairAssignment, adjacentSecondPort]

end SymPlGH.Bridge
