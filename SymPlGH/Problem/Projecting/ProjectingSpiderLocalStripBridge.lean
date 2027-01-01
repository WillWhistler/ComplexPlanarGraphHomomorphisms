module

public import SymPlGH.Problem.Projecting.ProjectingSpiderLocalStrip
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Identifying the local strip with the typed one-right spider chain

For at least two legs, the explicit strip has the same incidence as the
`chainGraph` construction on one right vertex and `k` distinct
left ports. The equivalence transports its ordinary plane drawing without
forgetting any triangle edge occurrence.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement

noncomputable section

/-- The legs of the single right vertex, in order. -/
def oneRightLegs (k : ℕ) : Unit → List (Fin k) :=
  fun _ => List.finRange k

/-- The one-right leg list has `k` legs. -/
@[simp] theorem oneRightLegs_length (k : ℕ) :
    (oneRightLegs k ()).length = k := by
  simp [oneRightLegs]

/-- The `i`-th one-right leg is `i`. -/
@[simp] theorem oneRightLegs_get_val (k : ℕ)
    (i : Fin (oneRightLegs k ()).length) :
    ((oneRightLegs k ()).get i).val = i.val := by
  change Fin (List.finRange k).length at i
  change ((List.finRange k).get i).val = i.val
  simp only [List.get_finRange, Fin.val_cast]

/-- The `i`-th one-right leg is `i`. -/
@[simp] theorem oneRightLegs_getElem_val (k i : ℕ)
    (hi : i < (oneRightLegs k ()).length) :
    ((oneRightLegs k ())[i]).val = i := by
  change i < (List.finRange k).length at hi
  change ((List.finRange k)[i]).val = i
  simp only [List.getElem_finRange, Fin.val_cast]

end
end SymPlGH.ProjectingSpider
