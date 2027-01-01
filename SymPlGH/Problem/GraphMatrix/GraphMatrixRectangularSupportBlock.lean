module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPolynomialPrimePart
public import Mathlib.Logic.Relation

/-!
# Rectangular bipartite support blocks

The nonzero entries of a rectangular matrix define a bipartite
relation on disjoint row and column vertices. A nonzero block is the
component reachable from a row incident with an edge.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- Symmetric adjacency on the disjoint row and column index sets. -/
def RectangularSupportAdj
    {m n : ℕ} {R : Type*} [Zero R]
    (B : Fin m → Fin n → R) :
    Sum (Fin m) (Fin n) → Sum (Fin m) (Fin n) → Prop
  | .inl i, .inr j => B i j ≠ 0
  | .inr j, .inl i => B i j ≠ 0
  | _, _ => False

/-- The row indices in the nonzero support component of `root`. -/
def rectangularSupportRows
    {m n : ℕ} {R : Type*} [Zero R]
    (B : Fin m → Fin n → R) (root : Fin m) : Set (Fin m) :=
  {i | Relation.ReflTransGen (RectangularSupportAdj B)
    (.inl root) (.inl i)}

/-- The column indices in the nonzero support component of `root`. -/
def rectangularSupportColumns
    {m n : ℕ} {R : Type*} [Zero R]
    (B : Fin m → Fin n → R) (root : Fin m) : Set (Fin n) :=
  {j | Relation.ReflTransGen (RectangularSupportAdj B)
    (.inl root) (.inr j)}

/-- `rectangularSupportRows B root` is finite. -/
noncomputable instance rectangularSupportRows_fintype
    {m n : ℕ} {R : Type*} [Zero R]
    (B : Fin m → Fin n → R) (root : Fin m) :
    Fintype (rectangularSupportRows B root) := Fintype.ofFinite _

/-- `rectangularSupportColumns B root` is finite. -/
noncomputable instance rectangularSupportColumns_fintype
    {m n : ℕ} {R : Type*} [Zero R]
    (B : Fin m → Fin n → R) (root : Fin m) :
    Fintype (rectangularSupportColumns B root) := Fintype.ofFinite _

end SymPlGH.Problem.GraphMatrix
