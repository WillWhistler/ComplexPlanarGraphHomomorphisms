/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroWireFramedRetentionData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroWireFramedRetentionTable
public import PlanarHom.ColoringMacroWireFramedRotation
public import PlanarHom.ColoringWireMacroRows

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.WireFramed
def numericRow (v : Fin 534) : List (Fin 2646) := (rawRowValue v.val).map (fun d => ⟨d%2646,Nat.mod_lt _ (by decide)⟩)
def retainedRawRow (v : Fin 530) : List (ℕ×Bool) := ((rawRowValue v.val).filter (fun d => decide (d/2<1313))).map (fun d => (d/2,decide (d%2=0)))
end PlanarHom.ColoringMacroFaces.WireFramed
