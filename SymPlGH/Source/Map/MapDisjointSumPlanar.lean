module

public import SymPlGH.Source.Map.MapDisjointSumJoin
public import SymPlGH.Source.Map.MapEulerBound

/-!
# Componentwise planarity of numbered disjoint sums

This is the reusable componentwise planarity law for physical strip
stages. No connectedness or choice of an outer face is implied.
-/

@[expose] public section

namespace SymPlGH.Source

namespace MapCode

/-- The disjoint sum of two planar maps is planar. -/
theorem disjointSum_isPlanar
    (left right : MapCode)
    (hleft : left.IsPlanar) (hright : right.IsPlanar) :
    (left.disjointSum right).IsPlanar := by
  have hsum : (left.disjointSum right).WellFormed :=
    left.disjointSum_wellFormed right hleft.1 hright.1
  apply ((left.disjointSum right).isPlanar_iff_componentEulerMeasure_eq_zero hsum).mpr
  have hl := (left.isPlanar_iff_componentEulerMeasure_eq_zero hleft.1).mp hleft
  have hr := (right.isPlanar_iff_componentEulerMeasure_eq_zero hright.1).mp hright
  unfold MapCode.componentEulerMeasure at hl hr ⊢
  rw [left.disjointSum_componentCount right hleft.1 hright.1,
    left.disjointSum_eulerCharacteristic right hleft.1 hright.1]
  omega

end MapCode

end SymPlGH.Source
