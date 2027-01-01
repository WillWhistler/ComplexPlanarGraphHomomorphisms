module

public import SymPlGH.Problem.Swept.SweptRegionCapPlacement

/-!
# Carry an original body through its measured swept cap

The root choice, the measured strip grafts and the cap placement
come from one drawing. The body state follows those same grafts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn BodyContour SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)]

local notation "Site" => V ⊕ E
local notation "Edge" => E × Bool
local notation "Graph" => G.subdivide

/-- Forget only the cap's distinction between an internal end
and an exterior name. The outgoing occurrence stays literal. -/
def sweptCapOriginalDart (a : Dart Edge ⊕ D.SweptCutPort W) : Dart Edge :=
  a.elim id (D.sweptCutOutgoing W)

namespace SweptRegionCapPlacement

variable {D W} {root : V ⊕ E} (P : D.SweptRegionCapPlacement W root)

/-- The original dart of the port named by a dart is that dart. -/
theorem originalDart_portName (a : Dart Edge) : D.sweptCapOriginalDart W (P.portName a) = a := by
  apply originalDartCutPoint_injective P.plates
  have read (p : Dart Edge ⊕ D.SweptCutPort W) :
      originalDartCutPoint P.plates (D.sweptCapOriginalDart W p) =
        originalPortPoints P.plates (D.sweptCutOutgoing W) p := by
    cases p <;> rfl
  exact (read (P.portName a)).trans (P.portPoint a)

/-- The original darts of the contour ports are the placed darts. -/
theorem originalDarts_ports : P.contour.ports.map (D.sweptCapOriginalDart W) = P.darts := by
  rw [P.portNames,List.map_map]
  exact List.map_congr_left (fun a _ => P.originalDart_portName a) |>.trans (List.map_id P.darts)

end SweptRegionCapPlacement
end PlanarHom.MultiGraph.PlaneDrawing
