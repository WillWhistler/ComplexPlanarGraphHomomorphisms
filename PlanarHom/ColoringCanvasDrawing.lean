/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCanvasDrawing.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCanvasDrawingAssembly
public import PlanarHom.ColoringMacroActualDrawings

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.Canvas
open MultiGraph ParsimoniousNorOneInThree

/-- Actual ordinary plane drawing of every literal finite coloring canvas.
Every macro, endpoint, repeated edge occurrence, and isolated initial signal is
present; the numeric compiler's separate empty-source branch remains empty. -/
def drawing (f : NumericFormula) : PlaneDrawing (graph f) :=
  drawingFrom MacroGeometry.actualRawDrawings f

theorem planar (f : NumericFormula) : (graph f).Planar := ⟨drawing f⟩

end PlanarHom.ColoringEmitter.Canvas
