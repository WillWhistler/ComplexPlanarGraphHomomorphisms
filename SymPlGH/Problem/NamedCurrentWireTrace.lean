module

public import PlanarHom.PolygonalSegmentIncidence
public import Mathlib.Order.Fin.Basic

/-!
# Traverse the actual pieces of a current wire

The ordered joins use the unchanged original arcs. Every joining
parameter retains its original position. Distinct positions may
have equal images when the two rails of a transport coincide at
its centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- A traversal with its literal passage through every numbered
piece and every joining point. -/
structure NamedCurrentWireTrace (n : ℕ) (point : ℕ → Plane)
    (piece : ∀ i : Fin (n+1), Path (point i.val) (point (i.val+1))) where
  path : Path (point 0) (point (n+1))
  knot : Fin (n+2) → I
  start : knot 0 = 0
  finish : knot (Fin.last (n+1)) = 1
  parameter : Fin (n+1) → I → I
  increases : ∀ i, StrictMono (parameter i)
  read : ∀ i t, path (parameter i t) = piece i t
  first : ∀ i, parameter i 0 = knot i.castSucc
  last : ∀ i, parameter i 1 = knot i.succ
  covers : ∀ t : I, ∃ i s, parameter i s = t

namespace NamedCurrentWireTrace

variable {n : ℕ} {point : ℕ → Plane}
  {piece : ∀ i : Fin (n+1), Path (point i.val) (point (i.val+1))}
  (γ : NamedCurrentWireTrace n point piece)

/-- The knots of the wire trace are strictly increasing. -/
theorem ordered : StrictMono γ.knot := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [← γ.first, ← γ.last]
  exact γ.increases i zero_lt_one

end NamedCurrentWireTrace
end PlanarHom.MultiGraph
