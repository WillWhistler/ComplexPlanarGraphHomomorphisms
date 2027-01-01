module

public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences
public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue

/-!
# One ordered face of the marked checkerboard value

The exterior sum uses one colour per original vertex. A vertex's
field list is multiplied once and the signed edge uses its two
class coordinates. The selected face receives a leaf for each
occurrence in its ordered row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram.OrderedGadget SymPlGH.TwoSorted
open scoped BigOperators

variable {l r d : ℕ} {P : Presentation l r}
variable (input : FieldedInput P)

local notation "LeftAssignment" => Fin input.graph.val.leftVertices → Fin l
local notation "RightAssignment" => Fin input.graph.val.rightVertices → Fin r
local notation "Edge" => Fin input.graph.val.edges.length

end SymPlGH.Record
