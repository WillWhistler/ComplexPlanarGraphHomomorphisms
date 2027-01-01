module

public import SymPlGH.Problem.Planar.PlanarPottsPendantMapCode
public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import Mathlib.Tactic

/-!
# Proper-colouring semantics of the numbered pendant map

The new root dart lies at the chosen old vertex; the other new dart is
a leaf. A proper colouring of the enlarged map is therefore an old
proper colouring and one of the two colours different from the root.
The exact factor is proved for raw well-formed map codes, independently
of the separate planarity-preservation theorem.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- Restrict a dart colouring to the original numbered darts. -/
def restrictPendantColour (code : MapCode)
    (colour : Fin (code.dartCount + 2) → Fin 3) :
    Fin code.dartCount → Fin 3 :=
  fun dart => colour (pendantOldDart code dart)

/-- Extend old dart colours and a chosen leaf colour across the new pair.
The root dart copies the colour of the chosen old vertex. -/
def extendPendantColour (code : MapCode) (site : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) (leaf : Fin 3) :
    Fin (code.dartCount + 2) → Fin 3 :=
  fun dart => match finSumFinEquiv.symm dart with
    | .inl prior => old prior
    | .inr fresh => if fresh = 0 then old site else leaf

/-- The extended pendant colouring keeps the old colours. -/
@[simp]
theorem extendPendantColour_old (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) (dart : Fin code.dartCount) :
    extendPendantColour code site old leaf
      (pendantOldDart code dart) = old dart := by
  simp [extendPendantColour, pendantOldDart]

/-- The extended pendant colouring gives the root dart the site's colour. -/
@[simp]
theorem extendPendantColour_root (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) :
    extendPendantColour code site old leaf
      (pendantRootDart code) = old site := by
  simp [extendPendantColour, pendantRootDart]

/-- The extended pendant colouring gives the leaf dart the leaf colour. -/
@[simp]
theorem extendPendantColour_leaf (code : MapCode)
    (site : Fin code.dartCount) (old : Fin code.dartCount → Fin 3)
    (leaf : Fin 3) :
    extendPendantColour code site old leaf
      (pendantLeafDart code) = leaf := by
  simp [extendPendantColour, pendantLeafDart]

end SymPlGH.Problem
