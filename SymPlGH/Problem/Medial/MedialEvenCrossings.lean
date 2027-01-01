module

public import SymPlGH.Problem.Medial.MedialStrandLabelSum
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphBicycleSpace
/-!
# Even crossings of straight-ahead medial strands

The indicator label of one strand induces a planar bicycle. Two such
bicycles have even physical-edge overlap. For distinct strands, that
overlap counts exactly the medial sites where they cross.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open scoped Classical BigOperators

noncomputable section

/-- The two strand indicators meet at a medial site when its opposite
port pairs belong to the two specified strands in either order. -/
def StrandsCrossAt
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Strand code hwell)
    (edge : SourceEdge code hwell) : Prop :=
  let left : Strand code hwell :=
    ⟦(Quotient.out edge, false)⟧
  let right : Strand code hwell :=
    ⟦(Quotient.out edge, true)⟧
  (left = first ∧ right = second) ∨
    (left = second ∧ right = first)

/-- Number of physical edge sites where two strands cross. Each loop
or parallel edge contributes its own site. -/
def crossingCount
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Strand code hwell) : ℕ :=
  (Finset.univ.filter (StrandsCrossAt code hwell first second)).card

end
end SymPlGH.Medial
