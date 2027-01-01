/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroActualDrawings.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringWireMacroDrawing
public import PlanarHom.ColoringCrossMacroDrawing
public import PlanarHom.ColoringFanMacroDrawing
public import PlanarHom.ColoringTestMacroDrawing
public import PlanarHom.ColoringMacroPlacedDrawing
public import PlanarHom.StraightDrawingTransport

/-! Closing the placed-macro drawing interface with the four independently
kernel-checked literal integer drawings. -/

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringEmitter.MacroGeometry
open MultiGraph PositiveBlockProgram IntegerStraightDrawing

def actualBaseDrawing (s : CellShape) : PlaneDrawing (LocalPatch.numericGraph s) :=
  match s with
  | .wireTop | .wireBottom | .wireDown =>
    ColoringWireMacroCoordinates.drawing.transport ColoringWireMacroEmitterJoin.numericEquiv.symm
  | .cross => ColoringCrossMacroCoordinates.drawing.transport ColoringCrossMacroEmitterJoin.numericEquiv.symm
  | .fan => ColoringFanMacroCoordinates.drawing.transport ColoringFanMacroEmitterJoin.numericEquiv.symm
  | .test => ColoringTestMacroCoordinates.drawing.transport ColoringTestMacroEmitterJoin.numericEquiv.symm

def actualRawDrawings : RawDrawings where
  drawing := actualBaseDrawing
  point s v := by cases s <;> rfl
  straight s := by
    cases s
    all_goals apply PlaneDrawing.Straight.transport
    all_goals intro e t; rfl

end PlanarHom.ColoringEmitter.MacroGeometry
