module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantMarked
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwap

/-!
# Exchanging shores in the two-primary marked chart

The transposed core uses the former column Gram identity. The field
read at each shore keeps the same discarded support, projected
mark, reference colour and residue grade.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- Original ordered shores and their transposes have the same
joint period and interchanged retained and discarded numbering. -/
def transpose : TwoPrimaryMarkLift (m := m) (n := n) P.transpose R.transpose where
  period := D.period
  powered := D.powered.swap
  entryExponent := D.entryExponent
  entryExponent_le := D.entryExponent_le
  coreRoot i j := D.coreRoot j i
  gaugeRoot := by
    intro side i
    cases side
    · exact D.gaugeRoot true i
    · exact D.gaugeRoot false i
  orderDivides := by
    intro side
    cases side
    · exact D.orderDivides true
    · exact D.orderDivides false
  reference side := D.reference (!side)
  gaugeRatioRoot := by
    intro side i
    cases side
    · exact D.gaugeRatioRoot true i
    · exact D.gaugeRatioRoot false i
  discardedSupport := by
    intro side mark
    cases side
    · exact D.discardedSupport true mark
    · exact D.discardedSupport false mark
  discardedNonempty := by
    intro side mark
    cases side
    · exact D.discardedNonempty true mark
    · exact D.discardedNonempty false mark
  projectedField := by
    intro side mark
    cases side
    · exact D.projectedField true mark
    · exact D.projectedField false mark
  fieldRead := by
    intro side mark a x
    cases side
    · exact D.fieldRead true mark a x
    · exact D.fieldRead false mark a x

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
