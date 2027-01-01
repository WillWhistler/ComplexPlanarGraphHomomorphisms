module

public import SymPlGH.Problem.FaceTreeFirstDiskHit

/-!
# Clip a single side path between two original vertex circles

Find the first hit of the target circle, then the last hit of
the source circle before it. The retained path follows the
literal original side and meets both closed disks only at its
named ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RadialPottsAssemblyGeometry RibbonDrawing

/-- Parameters on the original arc at both actual endpoint cuts. -/
structure SidePathCircleClip {p q : Plane} (P : Path p q) (ρ : ℝ) where
  left : I
  right : I
  leftPositive : 0 < left
  ordered : left < right
  rightBelow : right < 1
  leftOn : rayLength (P left-p) = ρ
  rightOn : rayLength (P right-q) = ρ
  middleClear : ∀ t : I, left < t → t < right →
    ρ < rayLength (P t-p) ∧ ρ < rayLength (P t-q)

namespace SidePathCircleClip

variable {p q : Plane} {P : Path p q} {ρ : ℝ}

variable (C : SidePathCircleClip P ρ)

/-- The intervening part of the very same arc, in its original
parameter direction. -/
def clipped : Path (P C.left) (P C.right) where
  toContinuousMap := P.toContinuousMap.comp (middleParameter C.left C.right C.ordered.le)
  source' := by change P (middleParameter C.left C.right C.ordered.le 0) = _; rw [middleParameter_zero]
  target' := by change P (middleParameter C.left C.right C.ordered.le 1) = _; rw [middleParameter_one]

end SidePathCircleClip
end PlanarHom.MultiGraph
