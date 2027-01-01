/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroTestFramedRetentionData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroTestFramedRetentionTable
public import PlanarHom.ColoringMacroTestFramedRotation
public import PlanarHom.ColoringTestMacroRows

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.TestFramed
def numericRow (v : Fin 118) : List (Fin 570) := (rawRowValue v.val).map (fun d => ⟨d%570,Nat.mod_lt _ (by decide)⟩)
def retainedRawRow (v : Fin 114) : List (ℕ×Bool) := ((rawRowValue v.val).filter (fun d => decide (d/2<272))).map (fun d => (d/2,decide (d%2=0)))
end PlanarHom.ColoringMacroFaces.TestFramed
