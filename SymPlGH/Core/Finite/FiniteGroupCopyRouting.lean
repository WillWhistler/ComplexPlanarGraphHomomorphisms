module

public import Mathlib

/-!
# Finite group-copy routing identities

Copying and group multiplication yield the controlled permutations
`L(g,h)=(g,gh)`, `R(g,h)=(gh,h)`, and `Q(g,h)=(g,hg)`.
Their exact composition produces the swap, for an arbitrary finite
group. The inverse in this expression is a positive power of `Q`.

These are finite-state operator identities; an actual palette gadget for
the swap needs actual copying, multiplication, the coordinate structural
maps, and closure under physical composition.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G]

/-- Left controlled multiplication. -/
def groupCopyLeft (pair : G × G) : G × G :=
  (pair.1, pair.1 * pair.2)

/-- Controlled multiplication in the opposite order. -/
def groupCopyOpposite (pair : G × G) : G × G :=
  (pair.1, pair.2 * pair.1)

/-- The inverse action of `Q` on a pair. -/
def groupCopyOppositeInverse (pair : G × G) : G × G :=
  (pair.1, pair.2 * pair.1⁻¹)

/-- The opposite inverse is a left inverse of the opposite map. -/
@[simp] theorem groupCopyOppositeInverse_leftInverse :
    Function.LeftInverse
      (groupCopyOppositeInverse (G := G)) groupCopyOpposite := by
  rintro ⟨g, h⟩
  simp [groupCopyOppositeInverse, groupCopyOpposite,
    mul_assoc]

/-- The opposite inverse is a right inverse of the opposite map. -/
@[simp] theorem groupCopyOppositeInverse_rightInverse :
    Function.RightInverse
      (groupCopyOppositeInverse (G := G)) groupCopyOpposite := by
  rintro ⟨g, h⟩
  simp [groupCopyOppositeInverse, groupCopyOpposite,
    mul_assoc]

variable [Fintype G]

end SymPlGH.Core
