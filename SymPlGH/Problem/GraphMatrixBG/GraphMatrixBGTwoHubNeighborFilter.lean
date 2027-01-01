module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivClassAssignments
public import Mathlib.Data.Setoid.Basic
public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents
public import SymPlGH.Problem.Bipartite.BipartiteIndependentSetSource
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCode
public import Mathlib.Tactic

/-!
# The two pinned hubs of the Bulatov–Grohe neighbour filter

This is the literal graph operation in Grohe–Thurley, proof of the
`#H`-coloring lemma, Claim 3: one pinned hub is joined to each old
left vertex and a second pinned hub to each old right vertex. The
ordered original edge occurrences and isolated vertices are retained.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- An old left vertex in the graph with two hubs. -/
def bgHubOldLeft {left right : ℕ} (u : Fin left) :
    Fin ((left + right) + 2) :=
  Fin.castAdd 2 (Fin.castAdd right u)

/-- An old right vertex in the graph with two hubs. -/
def bgHubOldRight {left right : ℕ} (v : Fin right) :
    Fin ((left + right) + 2) :=
  Fin.castAdd 2 (Fin.natAdd left v)

/-- The left hub. -/
def bgHubLeft {left right : ℕ} :
    Fin ((left + right) + 2) :=
  Fin.natAdd (left + right) (0 : Fin 2)

/-- The right hub. -/
def bgHubRight {left right : ℕ} :
    Fin ((left + right) + 2) :=
  Fin.natAdd (left + right) (1 : Fin 2)

/-- The old edges first, then one right-hub spoke per left vertex,
then one left-hub spoke per right vertex. -/
def bgTwoHubEdges {left right : ℕ}
    (edges : List (Fin left × Fin right)) :
    List (Fin ((left + right) + 2) × Fin ((left + right) + 2)) :=
  (edges.map fun edge =>
    (bgHubOldLeft edge.1, bgHubOldRight edge.2)) ++
  (List.ofFn fun u : Fin left => (bgHubOldLeft u, bgHubRight)) ++
  (List.ofFn fun v : Fin right => (bgHubLeft, bgHubOldRight v))

/-- The physical graph has exactly two new hub vertices. Its pins
record the chosen source row and column states. -/
def bgTwoHubPinnedCode {left right d : ℕ}
    (edges : List (Fin left × Fin right))
    (row column : Fin d) : PinnedGraphCode d :=
  pinnedGraphCodeOfRows
    (ofEdges ((left + right) + 2) (bgTwoHubEdges edges))
    [(bgHubLeft, row), (bgHubRight, column)]

/-- The pins of the two-hub pinned code are the left hub pinned to `row` and the right hub pinned
    to `column`. -/
@[simp] theorem bgTwoHubPinnedCode_pins {left right d : ℕ}
    (edges : List (Fin left × Fin right))
    (row column : Fin d) :
    (bgTwoHubPinnedCode edges row column).pins =
      [(bgHubLeft, row), (bgHubRight, column)] :=
  pinnedGraphCodeOfRows_pins _ _

/-- Split the old two shores and the two pinned hub coordinates in
their literal printed vertex order. -/
def bgTwoHubAssignmentEquiv (left right d : ℕ) :
    (Fin ((left + right) + 2) → Fin d) ≃
      ((Fin left → Fin d) × (Fin right → Fin d)) ×
        (Fin d × Fin d) :=
  (splitAssignment (left + right) 2 d).trans
    (Equiv.prodCongr (splitAssignment left right d)
      (finTwoArrowEquiv (Fin d)))

/-- The two-hub assignment equivalence reads old left vertices from the assignment. -/
@[simp] theorem bgTwoHubAssignmentEquiv_oldLeft
    {left right d : ℕ}
    (a : Fin ((left + right) + 2) → Fin d)
    (u : Fin left) :
    (bgTwoHubAssignmentEquiv left right d a).1.1 u =
      a (bgHubOldLeft u) := by
  simp [bgTwoHubAssignmentEquiv, bgHubOldLeft]

/-- The two-hub assignment equivalence reads old right vertices from the assignment. -/
@[simp] theorem bgTwoHubAssignmentEquiv_oldRight
    {left right d : ℕ}
    (a : Fin ((left + right) + 2) → Fin d)
    (v : Fin right) :
    (bgTwoHubAssignmentEquiv left right d a).1.2 v =
      a (bgHubOldRight v) := by
  simp [bgTwoHubAssignmentEquiv, bgHubOldRight]

/-- The two-hub assignment equivalence reads the left hub from the assignment. -/
@[simp] theorem bgTwoHubAssignmentEquiv_leftHub
    {left right d : ℕ}
    (a : Fin ((left + right) + 2) → Fin d) :
    (bgTwoHubAssignmentEquiv left right d a).2.1 =
      a (bgHubLeft (left := left) (right := right)) := by
  simp [bgTwoHubAssignmentEquiv, bgHubLeft, finTwoArrowEquiv]

/-- The two-hub assignment equivalence reads the right hub from the assignment. -/
@[simp] theorem bgTwoHubAssignmentEquiv_rightHub
    {left right d : ℕ}
    (a : Fin ((left + right) + 2) → Fin d) :
    (bgTwoHubAssignmentEquiv left right d a).2.2 =
      a (bgHubRight (left := left) (right := right)) := by
  simp [bgTwoHubAssignmentEquiv, bgHubRight, finTwoArrowEquiv]

end SymPlGH.Problem.GraphMatrix
