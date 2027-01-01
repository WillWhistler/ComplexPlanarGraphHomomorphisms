/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroCrossFramedRetentionData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroCrossFramedRetentionTable
public import PlanarHom.ColoringMacroCrossFramedRotation
public import PlanarHom.ColoringCrossMacroRowsRaw

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.CrossFramed
def numericRow (v : Fin 1274) : List (Fin 6336) := (rawRowValue v.val).map (fun d => ⟨d%6336,Nat.mod_lt _ (by decide)⟩)
def retainedRawRow (v : Fin 1270) : List (ℕ×Bool) := ((rawRowValue v.val).filter (fun d => decide (d/2<3152))).map (fun d => (d/2,decide (d%2=0)))
end PlanarHom.ColoringMacroFaces.CrossFramed
