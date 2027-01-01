module

public import SymPlGH.Bridge.Numeric.NumericNamedCellRoute
public import SymPlGH.Problem.NamedCurrentWireTrace
public import SymPlGH.Problem.Arc.ArcSweepFaceAccess
/-!
# Realize a numbered route at its original marked boundaries

The printed cells determine the open pieces of the cut. Each printed
boundary address is read at its actual marked point, in route order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph Set unitInterval

/-- Read the cells of a route in their order of visitation. -/
def numberedCellVisit (path : List NamedCellBoundary) (target : ℕ) (i : Fin (path.length+1)) : ℕ :=
  (path.map (Prod.fst ∘ Prod.snd) ++ [target]).get (Fin.cast (by simp) i)

/-- Read the original route's points, with the two specified ends. -/
def numberedCellCutPoint (path : List NamedCellBoundary) (atDart : ℕ → Plane)
    (start finish : Plane) (i : ℕ) : Plane :=
  ((start :: path.map (atDart ∘ Prod.fst)) ++ [finish])[i]?.getD start

/-- The first cut point of a cell path is the start point. -/
@[simp] theorem numberedCellCutPoint_first (path : List NamedCellBoundary) (atDart : ℕ → Plane)
    (start finish : Plane) :
    numberedCellCutPoint path atDart start finish 0 = start := rfl

/-- The last cut point of a cell path is the finish point. -/
@[simp] theorem numberedCellCutPoint_last (path : List NamedCellBoundary) (atDart : ℕ → Plane)
    (start finish : Plane) :
    numberedCellCutPoint path atDart start finish (path.length+1) = finish := by
  simp [numberedCellCutPoint]

namespace RankedNamedCellRoute

variable {rows : List NamedCellBoundary} {rank : ℕ → ℕ}
  {source target : ℕ} {path : List NamedCellBoundary}
  (route : RankedNamedCellRoute rows rank source target path)

end RankedNamedCellRoute
end SymPlGH.Bridge
