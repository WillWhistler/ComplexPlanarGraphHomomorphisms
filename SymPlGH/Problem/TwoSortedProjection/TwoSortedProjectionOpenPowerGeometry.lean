module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenCellGeometry

/-!
# Sorted strip geometry for powers of the projection cell

A nonempty series of two-centre cells realizes the incidence shape of
a positive power of the selected-row projection. Appending one
cross-shore edge gives the incidence shape of the cross kernel. Every
edge alternates shores, and each composite has a literal strip drawing.
The weighted signature and public oracle compiler are separate data.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom

/-- The internal vertices of the projection cell. -/
abbrev ProjectionCellInternal : Type :=
  (PUnit ⊕ (Empty ⊕ Empty)) ⊕ (PUnit ⊕ (Empty ⊕ Empty))

/-- The edges of the projection cell: two bundles of `k - 1` edges and two single edges. -/
abbrev ProjectionCellEdges (k : ℕ) : Type :=
  (Fin (k - 1) ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin (k - 1))

/-- The internal vertices of the `j + 1`-fold series power of the projection cell. -/
def ProjectionPowerInternal : ℕ → Type
  | 0 => ProjectionCellInternal
  | j + 1 => PUnit ⊕ (ProjectionCellInternal ⊕ ProjectionPowerInternal j)

/-- The edges of the `j + 1`-fold series power of the projection cell. -/
def ProjectionPowerEdges (k : ℕ) : ℕ → Type
  | 0 => ProjectionCellEdges k
  | j + 1 => ProjectionCellEdges k ⊕ ProjectionPowerEdges k j

instance (j : ℕ) : Fintype (ProjectionPowerInternal j) := by
  induction j with
  | zero => exact inferInstanceAs (Fintype ProjectionCellInternal)
  | succ j ih =>
    exact inferInstanceAs (Fintype
      (PUnit ⊕ (ProjectionCellInternal ⊕ ProjectionPowerInternal j)))

instance (k j : ℕ) : Fintype (ProjectionPowerEdges k j) := by
  induction j with
  | zero => exact inferInstanceAs (Fintype (ProjectionCellEdges k))
  | succ j ih =>
    exact inferInstanceAs (Fintype (ProjectionCellEdges k ⊕ ProjectionPowerEdges k j))

end SymPlGH.TwoSorted
