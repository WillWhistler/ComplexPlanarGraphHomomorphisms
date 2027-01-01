module

public import SymPlGH.Problem.Swept.SweptRegionCapPlacement
public import SymPlGH.Problem.Body.BodyExteriorPaths
public import SymPlGH.Problem.RoundRimRows
public import SymPlGH.Problem.RoundRimRecut
public import Mathlib.Data.Finset.Max
public import SymPlGH.Problem.BasedRimCayley
public import SymPlGH.Problem.Body.BodyCapComposite

/-!
# Start the two-lead cap at its prescribed ribbon end

Cut a round traversal of the same perimeter in the gap before
the outgoing half-occurrence. Both original leads and the
underlying cap disk are retained.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn RadialPottsAssemblyGeometry

namespace BasedRimWord

variable {A : Type} {point : A → Plane} {support : Set Plane}
  {H : Plane ≃ₜ Plane} {base : Plane} {word : List A}

end BasedRimWord

namespace PlaneDrawing.SweptRegionCapPlacement

open BodyContour RibbonDrawing CirclePoleChart

variable {V E : Type} {G : MultiGraph V E}
  {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort H)] {root : V ⊕ E}
  (cap : D.SweptRegionCapPlacement H root)

local notation "Port" => D.SweptCutPort H

end PlaneDrawing.SweptRegionCapPlacement

namespace PlaneDrawing

open BodyContour

variable {V E : Type} {G : MultiGraph V E}
  (D : PlaneDrawing G) (H : Plane ≃ₜ Plane) (e : E)
  [Finite V] [Finite E] [DecidableEq E] [DecidableEq (D.SweptCutPort H)]

end PlaneDrawing

end PlanarHom.MultiGraph
