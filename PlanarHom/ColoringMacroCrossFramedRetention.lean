/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroCrossFramedRetention.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRetainedSource
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRetainedTarget
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRowNodup
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRowHostAll
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRowComplete
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRowRotation
public import PlanarHom.ColoringMacroCrossFramedRetentionCheckRowRetained

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.CrossFramed
theorem numericRow_host (v : Fin 1274) (a : Fin 6336) (ha : a∈numericRow v) : host a=v := by
  have hv := row_host_all v
  simp only [Nat.mod_eq_of_lt v.isLt] at hv
  have h := List.all_eq_true.mp hv a ha
  exact of_decide_eq_true h
theorem numericRow_rotation (a : Fin 6336) : (numericRow (host a)).formPerm a=(permutation*IndexedRotationCertificate.flip 3168) a := by
  apply Fin.ext
  rw [rotation_value]
  simpa only [Nat.mod_eq_of_lt a.isLt] using row_rotation a
end PlanarHom.ColoringMacroFaces.CrossFramed
