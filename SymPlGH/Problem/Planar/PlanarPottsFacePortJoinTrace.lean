module

public import SymPlGH.Problem.Planar.PlanarPottsFacePortJoin
public import SymPlGH.Problem.Planar.PlanarPottsPendantInput
public import SymPlGH.Statement.EncodingSize
public import Mathlib.Tactic

/-!
# Finite certified face-port joins

Each instruction names two ports in its *current* plane map and supplies
both resources needed by `joinFacePortsPlanarPottsInput`. All stages have
one fixed dart carrier, because a face-port join changes only the rotation
permutation. This exposes the exact conjunction of colour equalities
imposed by any finite sequence of actual planar joins.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- A finite trace of actual certified planar face-port joins on one
fixed dart carrier. This does not assert that arbitrary pairs of ports
can be routed through one face. -/
structure FacePortJoinTrace (steps dartCount : ℕ) where
  stage : ℕ → PlanarPottsInput
  size : ∀ index, (stage index).val.dartCount = dartCount
  left : ∀ index, index < steps → Fin (stage index).val.dartCount
  right : ∀ index, index < steps → Fin (stage index).val.dartCount
  separate : ∀ index, (hindex : index < steps) →
    ¬((stage index).val.rotationPermutation (stage index).property.1).SameCycle
      (left index hindex) (right index hindex)
  sameFace : ∀ index, (hindex : index < steps) →
    ((stage index).val.facePermutation (stage index).property.1).SameCycle
      (left index hindex) (right index hindex)
  next : ∀ index, (hindex : index < steps) →
    stage (index + 1) =
      joinFacePortsPlanarPottsInput (stage index)
        (left index hindex) (right index hindex)
        (separate index hindex) (sameFace index hindex)

namespace FacePortJoinTrace

/-- A dart colouring read at a stage of the join trace. -/
def colourAt {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (colour : Fin dartCount → Fin 3) :
    Fin (trace.stage index).val.dartCount → Fin 3 :=
  fun dart => colour (Fin.cast (trace.size index) dart)

/-- The two ports joined at a stage of the trace have the same colour. -/
def PortEquality {steps dartCount : ℕ}
    (trace : FacePortJoinTrace steps dartCount)
    (index : ℕ) (hindex : index < steps)
    (colour : Fin dartCount → Fin 3) : Prop :=
  colourAt trace index colour (trace.left index hindex) =
    colourAt trace index colour (trace.right index hindex)

end FacePortJoinTrace

end SymPlGH.Problem
