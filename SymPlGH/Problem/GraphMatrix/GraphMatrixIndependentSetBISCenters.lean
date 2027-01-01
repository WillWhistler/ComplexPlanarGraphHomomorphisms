module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Problem.Bipartite.BipartiteIndependentSetSource
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent

/-!
# Degree-two bipartite centers for general graph independent sets

Each ordered edge occurrence of a checked graph receives `k` right
centers. Every center has one left incidence to each endpoint of that
edge, so a loop has two identical incidences. The left shore contains
every declared source vertex, including isolates.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The fixed natural two-state NAND matrix. -/
def independentSetNAND (first second : Fin 2) : ℕ :=
  if first = 1 ∧ second = 1 then 0 else 1

/-- Source edge occurrence named by its position, without quotienting
loops or duplicate occurrences. -/
def independentSetEdgeAt (source : Code)
    (index : Fin (edgesOfCode source).length) :
    Fin source.val.variableCount × Fin source.val.variableCount :=
  (edgesOfCode source)[index]

/-- The right-center number is edge-major, then copy-minor. -/
def independentSetCenter (source : Code) (k : ℕ)
    (edge : Fin (edgesOfCode source).length) (copy : Fin k) :
    Fin ((edgesOfCode source).length * k) :=
  finProdFinEquiv (edge, copy)

/-- Recover the source edge occurrence attached to one center. -/
def independentSetCenterEdge (source : Code) (k : ℕ)
    (center : Fin ((edgesOfCode source).length * k)) :
    Fin source.val.variableCount × Fin source.val.variableCount :=
  independentSetEdgeAt source (finProdFinEquiv.symm center).1

/-- The centre of an edge copy maps back to that edge. -/
@[simp] theorem independentSetCenterEdge_center
    (source : Code) (k : ℕ)
    (edge : Fin (edgesOfCode source).length) (copy : Fin k) :
    independentSetCenterEdge source k
      (independentSetCenter source k edge copy) =
        independentSetEdgeAt source edge := by
  simp [independentSetCenterEdge, independentSetCenter]

/-- Exactly two bipartite edge occurrences per right center. -/
def independentSetCenterIncidences (source : Code) (k : ℕ) :
    List (Fin source.val.variableCount ×
      Fin ((edgesOfCode source).length * k)) :=
  (List.finRange ((edgesOfCode source).length * k)).flatMap
    fun center : Fin ((edgesOfCode source).length * k) =>
    let edge := independentSetCenterEdge source k center
    [(edge.1, center), (edge.2, center)]

/-- The checked bipartite query. Its explicit shore counts preserve
isolated vertices and zero-edge inputs. -/
def independentSetBISCenterQuery (source : Code) (k : ℕ) :
    BipartiteIndependentSet.Code :=
  BipartiteIndependentSet.ofTypedEdges
    source.val.variableCount ((edgesOfCode source).length * k)
    (independentSetCenterIncidences source k)

/-- The left side of the centre query is the vertex set of the source. -/
@[simp] theorem independentSetBISCenterQuery_leftCount
    (source : Code) (k : ℕ) :
    BipartiteIndependentSet.leftCount
      (independentSetBISCenterQuery source k) =
      source.val.variableCount := rfl

/-- The right side of the centre query has one centre per edge copy. -/
@[simp] theorem independentSetBISCenterQuery_rightCount
    (source : Code) (k : ℕ) :
    BipartiteIndependentSet.rightCount
      (independentSetBISCenterQuery source k) =
      (edgesOfCode source).length * k := rfl

/-- The edges of the centre query are the centre incidences. -/
@[simp] theorem independentSetBISCenterQuery_typedEdges
    (source : Code) (k : ℕ) :
    BipartiteIndependentSet.typedEdges
      (independentSetBISCenterQuery source k) =
      independentSetCenterIncidences source k := by
  exact BipartiteIndependentSet.typedEdges_ofTypedEdges _ _ _

end SymPlGH.Problem.GraphMatrix
