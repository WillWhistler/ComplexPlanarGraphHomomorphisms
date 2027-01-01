module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCyclePartialSeries
public import SymPlGH.Problem.GraphMatrix.GraphMatrixWeightedPathExplicit

/-!
# Port and junction assignments in the base path graph

The base vertex block consists of old incidence ports followed by
one internal-junction block for every cycle edge. Splitting an
assignment along these numeric blocks makes every physical path
factor a numbered path factor with independent junction colours.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Split base-graph colours into port colours and a junction tuple
for each cycle occurrence. -/
def cyclePathBaseAssignmentEquiv {n d : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ) :
    (Fin (cyclePathBaseVertexCount edges steps) → Fin d) ≃
      (Fin (cyclePortCount edges) → Fin d) ×
        (Fin (cyclePortCount edges) → Fin steps → Fin d) :=
  (seriesSquareAssignmentEquiv
      (cyclePortCount edges)
      (cyclePortCount edges * steps) d).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.arrowCongr finProdFinEquiv.symm
        (Equiv.refl _)).trans
        (Equiv.curry _ _ _)))

/-- The base assignment equivalence reads ports from the assignment. -/
@[simp] theorem cyclePathBaseAssignmentEquiv_port {n d : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (assignment : Fin (cyclePathBaseVertexCount edges steps) → Fin d)
    (port : Fin (cyclePortCount edges)) :
    (cyclePathBaseAssignmentEquiv edges steps assignment).1 port =
      assignment (cyclePathBaseOldPort edges steps port) := by
  rfl

/-- The base assignment equivalence reads junctions from the assignment. -/
@[simp] theorem cyclePathBaseAssignmentEquiv_junction {n d : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (assignment : Fin (cyclePathBaseVertexCount edges steps) → Fin d)
    (cycle : Fin (cyclePortCount edges))
    (junction : Fin steps) :
    (cyclePathBaseAssignmentEquiv edges steps assignment).2
        cycle junction =
      assignment (cyclePathBaseJunction edges steps cycle junction) := by
  rfl

end SymPlGH.Problem.GraphMatrix
