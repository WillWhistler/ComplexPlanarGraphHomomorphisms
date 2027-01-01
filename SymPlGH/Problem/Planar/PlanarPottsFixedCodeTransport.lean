module

public import SymPlGH.Problem.Planar.PlanarPottsFacePortJoin
public import SymPlGH.Source.Map.MapDisjointSum
public import SymPlGH.Source.Map.MapVertexCornerJoin

/-!
# Transport of fixed-numbered map tables across code equality

A MapCode has a dependent dart carrier. Explicit count certificates
let a code equality transport rotation, face steps, and swaps without
rewriting inside dependent Fin types.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The face rotation of equal map codes agrees after casting to a common dart count. -/
theorem fixedCode_faceRotation_eq
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (dart : Fin n) :
    (a.faceRotation (dart.cast ha.symm)).cast ha =
      (b.faceRotation (dart.cast hb.symm)).cast hb := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

end SymPlGH.Problem
