/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroCrossFramedFaceTableGap.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Data.Fin.Basic
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.CrossFramed
def ColoringMacroCrossFramedFaceTableGap.gapValue_b0 (i : ℕ) : ℕ :=
  (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 6335 else 6305) else (if i < 3 then 6307 else 6309)) else (if i < 6 then (if i < 5 then 6311 else 6313) else (if i < 7 then 6315 else 6317))) else (if i < 12 then (if i < 10 then (if i < 9 then 6319 else 6321) else (if i < 11 then 6323 else 6325)) else (if i < 14 then (if i < 13 then 6327 else 6329) else (if i < 15 then 6331 else 6333))))
open ColoringMacroCrossFramedFaceTableGap

def gapValue (i : ℕ) : ℕ := gapValue_b0 i

end PlanarHom.ColoringMacroFaces.CrossFramed
