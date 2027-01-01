module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentParity

/-!
# Constructive parity solutions from finite edge walks

An undirected labelled edge walk gives an explicit parity toggle vector.
Its incidence is the sum of the two endpoint unit vectors. A family of
walks from every vertex to a chosen component root therefore solves a
parity equation whenever the requested parity has even sum over every
root fibre. The walk family is concrete data; a bounded BFS constructor
and its TM2 cost proof are the remaining algorithmic obligations.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Matrix
open scoped Classical BigOperators

universe u v
variable {V : Type u} {E : Type v}

/-- A finite undirected walk with labelled edges. The two endpoint
equalities carry no runtime data. -/
inductive EdgeWalk (source target : E → V) :
    V → V → Type (max u v) where
  | nil (vertex : V) : EdgeWalk source target vertex vertex
  | snoc {start middle finish : V}
      (previous : EdgeWalk source target start middle)
      (row : E)
      (connects :
        (source row = middle ∧ target row = finish) ∨
        (target row = middle ∧ source row = finish)) :
      EdgeWalk source target start finish

/-- Toggle an edge once for every traversal of it. Repeated traversal
cancels automatically over `ZMod 2`. -/
def EdgeWalk.toggle [DecidableEq E]
    {source target : E → V} {start finish : V}
    (walk : EdgeWalk source target start finish) : E → ZMod 2 :=
  match walk with
  | .nil _ => 0
  | .snoc previous row _ => previous.toggle + Pi.single row 1

end SymPlGH.Algorithm.Pfaffian
