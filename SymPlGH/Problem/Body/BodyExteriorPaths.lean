module

public import PlanarHom.PlanarityCircleCrossing
public import PlanarHom.PlaneDrawingReverse
public import PlanarHom.OrderedPortIntervals

/-!
# Noninterleaving on the exterior of the forest disk

The Cayley boundary heights omit the point where the contour is cut.
An old residual curve stays strictly outside the disk between its
contacts. An exterior lead joined to an earlier anchor gives the same
path obstruction to a cap straddling an exterior port.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlanarityCircleCrossing

open Set MultiGraph RadialPottsAssemblyGeometry unitInterval

/-- A path between two boundary heights whose proper interior avoids
the closed disk. Its path need not be simple. -/
def ExteriorCirclePath (a b : ℝ) :=
  {p : Path (diskMap (0,a)) (diskMap (0,b)) // ∀ t : I, Inside t → 1 < (p t).1^2 + (p t).2^2}

namespace ExteriorCirclePath

variable {a b c d : ℝ}

/-- The path traversed backwards. -/
def reverse (p : ExteriorCirclePath a b) : ExteriorCirclePath b a :=
  ⟨p.val.symm,fun t h => p.property (unitInterval.symm t) ((inside_symm_iff t).mpr h)⟩

/-- Reversing a path does not change its range. -/
@[simp] theorem range_reverse (p : ExteriorCirclePath a b) :
    range p.reverse.val = range p.val := Path.symm_range _

/-- Ordered alternating endpoints force an intersection of the actual
curves in the complement of the forest disk. -/
theorem not_alternating (p : ExteriorCirclePath a b) (q : ExteriorCirclePath c d)
    (apart : Disjoint (range p.val) (range q.val))
    (ac : a < c) (cb : c < b) (bd : b < d) : False := by
  obtain ⟨s,t,same⟩ := alternating_strict_circle_paths_intersect
    p.val.toContinuousMap q.val.toContinuousMap ac cb bd
    p.val.source p.val.target q.val.source q.val.target p.property q.property
  exact Set.disjoint_left.mp apart ⟨s,rfl⟩ ⟨t,same.symm⟩

private theorem noncrossing_leftFirst (p : ExteriorCirclePath a b) (q : ExteriorCirclePath c d)
    (apart : Disjoint (range p.val) (range q.val))
    (cd : c < d) (ac : a < c) (bc : b ≠ c) (bd : b ≠ d) :
    PortNoncrossing a b c d := by
  rcases lt_or_gt_of_ne bc with separated | between
  · exact portNoncrossing_separated ac (ac.trans cd) separated (separated.trans cd)
  rcases lt_or_gt_of_ne bd with alternating | nested
  · exact (p.not_alternating q apart ac between alternating).elim
  · exact (portNoncrossing_inside ac (ac.trans cd) (cd.trans nested) nested).symm

private theorem noncrossing_ordered (p : ExteriorCirclePath a b) (q : ExteriorCirclePath c d)
    (apart : Disjoint (range p.val) (range q.val))
    (ab : a < b) (cd : c < d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    PortNoncrossing a b c d := by
  rcases lt_or_gt_of_ne ac with firstP | firstQ
  · exact p.noncrossing_leftFirst q apart cd firstP bc bd
  · exact (q.noncrossing_leftFirst p apart.symm ab firstQ ad.symm bd.symm).symm

/-- Two disjoint exterior paths do not interleave their endpoints. -/
theorem noncrossing (p : ExteriorCirclePath a b) (q : ExteriorCirclePath c d)
    (apart : Disjoint (range p.val) (range q.val))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    PortNoncrossing a b c d := by
  rcases lt_or_gt_of_ne ab with forwardP | backwardP <;>
    rcases lt_or_gt_of_ne cd with forwardQ | backwardQ
  · exact p.noncrossing_ordered q apart forwardP forwardQ ac ad bc bd
  · exact (p.noncrossing_ordered q.reverse (by simpa using apart)
      forwardP backwardQ ad ac bd bc).swap_right
  · exact (p.reverse.noncrossing_ordered q (by simpa using apart)
      backwardP forwardQ bc bd ac ad).swap_left
  · exact (p.reverse.noncrossing_ordered q.reverse (by simpa using apart)
      backwardP backwardQ bd bc ad ac).swap_left.swap_right

end ExteriorCirclePath
end PlanarHom.PlanarityCircleCrossing
