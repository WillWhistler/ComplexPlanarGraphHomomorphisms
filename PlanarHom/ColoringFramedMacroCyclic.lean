/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringFramedMacroCyclic.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringFramedMacroFamily
public import PlanarHom.ColoringFramedCyclicPorts

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.ColoringEmitter.FramedMacro
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization FinitePermutationCycles PositiveBlockProgram
 theorem ports_cyclic (s : CellShape) : CyclicSublist (rows s).facePerm
    ((List.ofFn (fun i=>reversePerm _ (leftClosing s i))).reverse++
      List.ofFn (fun i=>reversePerm _ (rightClosing s i))) := by
  cases s with
  | wireTop => exact ColoringMacroFaces.WireFramed.typed_ports_cyclic
  | wireBottom => exact ColoringMacroFaces.WireFramed.typed_ports_cyclic
  | wireDown => exact ColoringMacroFaces.WireFramed.typed_ports_cyclic
  | cross => exact ColoringMacroFaces.CrossFramed.typed_ports_cyclic
  | fan => exact ColoringMacroFaces.FanFramed.typed_ports_cyclic
  | test => exact ColoringMacroFaces.TestFramed.typed_ports_cyclic
end PlanarHom.ColoringEmitter.FramedMacro
