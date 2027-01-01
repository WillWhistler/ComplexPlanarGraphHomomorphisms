module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSupportBlocks
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Rooted joins of public graph-matrix queries

Identifying the first vertex of two graphs is the basic pinning
operation. Its partition value is the dot product of the two rooted
partition vectors. The construction below keeps all loops, repeated
edges, and isolated nonroot vertices, and bounds the complete public
query word. It is an exact semantic and encoding result; it does not
assume or prove the Bulatov–Grohe hardness theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

universe u

/-- Include a vertex of the second rooted graph in the joined graph,
identifying its root `0` with the first graph's root. -/
def rightRootVertex (n m : ℕ) :
    Fin (m + 1) → Fin ((n + 1) + m) :=
  Fin.cases 0 (Fin.natAdd (n + 1))

/-- The root of the right part is vertex zero. -/
@[simp] theorem rightRootVertex_zero (n m : ℕ) :
    rightRootVertex n m 0 = 0 := rfl

/-- The non-root right vertices follow the left part. -/
@[simp] theorem rightRootVertex_succ (n m : ℕ) (j : Fin m) :
    rightRootVertex n m j.succ = Fin.natAdd (n + 1) j := rfl

/-- Join two ordered edge lists at vertex `0`. The output has
`(n+1)+m` vertices, including all isolated nonroot vertices. -/
def rootJoinEdges {n m : ℕ}
    (left : List (Fin (n + 1) × Fin (n + 1)))
    (right : List (Fin (m + 1) × Fin (m + 1))) :
    List (Fin ((n + 1) + m) × Fin ((n + 1) + m)) :=
  (left.map fun e => (Fin.castAdd m e.1, Fin.castAdd m e.2)) ++
  (right.map fun e => (rightRootVertex n m e.1,
                       rightRootVertex n m e.2))

/-- The root join has the edges of both parts. -/
@[simp] theorem rootJoinEdges_length {n m : ℕ}
    (left : List (Fin (n + 1) × Fin (n + 1)))
    (right : List (Fin (m + 1) × Fin (m + 1))) :
    (rootJoinEdges left right).length = left.length + right.length := by
  simp [rootJoinEdges]

/-- A rooted graph-matrix partition value with a fixed colour at
root `0`. The remaining `n` vertices are freely summed. -/
def rootedValue {R : Type u} [CommSemiring R] {n d : ℕ}
    (M : Fin d → Fin d → R)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (rootColour : Fin d) : R :=
  ∑ tail : Fin n → Fin d,
    edgeWeight M edges (Fin.cons rootColour tail)

/-- A colouring of the joined graph is a common root colour,
followed by independent nonroot colourings of both sides. -/
def splitRootJoinAssignment (n m d : ℕ) :
    (Fin ((n + 1) + m) → Fin d) ≃
      (Fin d × (Fin n → Fin d)) × (Fin m → Fin d) :=
  (splitAssignment (n + 1) m d).trans
    (Equiv.prodCongr
      (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).symm
      (Equiv.refl _))

/-- The split root join assignment reads the root from vertex zero. -/
@[simp] theorem splitRootJoinAssignment_root (n m d : ℕ)
    (assignment : Fin ((n + 1) + m) → Fin d) :
    (splitRootJoinAssignment n m d assignment).1.1 = assignment 0 := by
  simp [splitRootJoinAssignment, splitAssignment_left]
  congr 1

/-- The split root join assignment reads the left tail from the left vertices. -/
@[simp] theorem splitRootJoinAssignment_leftTail (n m d : ℕ)
    (assignment : Fin ((n + 1) + m) → Fin d) (i : Fin n) :
    (splitRootJoinAssignment n m d assignment).1.2 i =
      assignment (Fin.castAdd m i.succ) := by
  change ((splitAssignment (n + 1) m d) assignment).1 i.succ = _
  exact splitAssignment_left assignment i.succ

/-- The split root join assignment reads the right tail from the right vertices. -/
@[simp] theorem splitRootJoinAssignment_rightTail (n m d : ℕ)
    (assignment : Fin ((n + 1) + m) → Fin d) (j : Fin m) :
    (splitRootJoinAssignment n m d assignment).2 j =
      assignment (Fin.natAdd (n + 1) j) := by
  simp [splitRootJoinAssignment, splitAssignment_right]

/-- The left colouring extracted from the joined assignment is the
cons of the common root colour and its left tail. -/
theorem splitRootJoinAssignment_left (n m d : ℕ)
    (assignment : Fin ((n + 1) + m) → Fin d) :
    (fun i : Fin (n + 1) => assignment (Fin.castAdd m i)) =
      Fin.cons (splitRootJoinAssignment n m d assignment).1.1
        (splitRootJoinAssignment n m d assignment).1.2 := by
  funext i
  cases i using Fin.cases with
  | zero =>
      simp only [Fin.cons_zero, splitRootJoinAssignment_root]
      congr 1
  | succ i => simp

/-- The right colouring uses the same root and an independent tail. -/
theorem splitRootJoinAssignment_right (n m d : ℕ)
    (assignment : Fin ((n + 1) + m) → Fin d) :
    (fun i : Fin (m + 1) => assignment (rightRootVertex n m i)) =
      Fin.cons (splitRootJoinAssignment n m d assignment).1.1
        (splitRootJoinAssignment n m d assignment).2 := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Edge products of a rooted join factor using the common root
colour and the two independent tails. -/
theorem edgeWeight_rootJoinEdges {R : Type u} [CommMonoid R]
    {n m d : ℕ} (M : Fin d → Fin d → R)
    (left : List (Fin (n + 1) × Fin (n + 1)))
    (right : List (Fin (m + 1) × Fin (m + 1)))
    (assignment : Fin ((n + 1) + m) → Fin d) :
    edgeWeight M (rootJoinEdges left right) assignment =
      edgeWeight M left
        (fun i => assignment (Fin.castAdd m i)) *
      edgeWeight M right
        (fun i => assignment (rightRootVertex n m i)) := by
  simp [edgeWeight, rootJoinEdges, List.map_append, List.map_map,
    List.prod_append, Function.comp_def]

/-- The graph-matrix value of a one-vertex join is the dot product
of the rooted partition vectors. No symmetry, nonnegativity, or
connectedness assumption is used. -/
theorem value_rootJoinEdges {R : Type u} [CommSemiring R]
    {n m d : ℕ} (M : Fin d → Fin d → R)
    (left : List (Fin (n + 1) × Fin (n + 1)))
    (right : List (Fin (m + 1) × Fin (m + 1))) :
    value M (ofEdges ((n + 1) + m) (rootJoinEdges left right)) =
      ∑ a : Fin d, rootedValue M left a * rootedValue M right a := by
  rw [value_ofEdges_eq_list]
  let e := splitRootJoinAssignment n m d
  calc
    (∑ assignment : Fin ((n + 1) + m) → Fin d,
        edgeWeight M (rootJoinEdges left right) assignment) =
      ∑ p : (Fin d × (Fin n → Fin d)) × (Fin m → Fin d),
        edgeWeight M left (Fin.cons p.1.1 p.1.2) *
          edgeWeight M right (Fin.cons p.1.1 p.2) := by
            apply Fintype.sum_equiv e
            intro assignment
            rw [edgeWeight_rootJoinEdges]
            rw [splitRootJoinAssignment_left,
              splitRootJoinAssignment_right]
    _ = ∑ a : Fin d, rootedValue M left a * rootedValue M right a := by
      simp only [Fintype.sum_prod_type, rootedValue]
      apply Finset.sum_congr rfl
      intro a _
      exact (Fintype.sum_mul_sum
        (fun tail : Fin n → Fin d =>
          edgeWeight M left (Fin.cons a tail))
        (fun tail : Fin m → Fin d =>
          edgeWeight M right (Fin.cons a tail))).symm

end SymPlGH.Problem.GraphMatrix
