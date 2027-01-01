/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroFanFramedRetentionData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFanFramedRetentionTable
public import PlanarHom.ColoringMacroFanFramedRotation
public import PlanarHom.ColoringFanMacroRowsRaw

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.FanFramed
def numericRow (v : Fin 1058) : List (Fin 5264) := (rawRowValue v.val).map (fun d => ⟨d%5264,Nat.mod_lt _ (by decide)⟩)
def retainedRawRow (v : Fin 1054) : List (ℕ×Bool) := ((rawRowValue v.val).filter (fun d => decide (d/2<2619))).map (fun d => (d/2,decide (d%2=0)))
end PlanarHom.ColoringMacroFaces.FanFramed
