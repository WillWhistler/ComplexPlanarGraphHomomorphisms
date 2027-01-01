module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumList
public import SymPlGH.Source.Map.MapDisjointSumJoinFace
/-!
# Face steps in the head interval of a disjoint-sum list

Appending any list of maps preserves every face step in the fixed
numbered interval of the original head. This is the first transport
needed to embed each guarded crossing's short exterior walk in the
entire physical forest.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source

/-- A dart of the head map as a dart of the disjoint sum of the list. -/
def headDart (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    Fin (disjointSumList head tail).dartCount :=
  ⟨dart.val, by
    rw [disjointSumList_dartCount]
    omega⟩

/-- Head darts keep their numbers. -/
@[simp] theorem headDart_val
    (head : MapCode) (tail : List MapCode)
    (dart : Fin head.dartCount) :
    (headDart head tail dart).val = dart.val := rfl

end SymPlGH.Problem.Potts
