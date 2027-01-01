module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.OfFn

/-!
# Disjoint graph components for a fixed matrix

The graph-matrix input retains isolated vertices. A disjoint union of
ordered edge lists has independent vertex assignments, so its exact
partition function is the product of the two component values. This is
the elementary component law used before any graph-matrix pinning or
component extraction reduction.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

universe u

/-- Split a colouring of a numbered disjoint union into its two
independent colourings. -/
def splitAssignment (n m d : ℕ) :
    (Fin (n + m) → Fin d) ≃
      (Fin n → Fin d) × (Fin m → Fin d) :=
  (Equiv.piCongrLeft (fun _ : Fin (n + m) => Fin d)
    (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))).symm.trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) (Fin d))

/-- The left part of a split assignment is the assignment at the first `n` positions. -/
@[simp] theorem splitAssignment_left {n m d : ℕ}
    (assignment : Fin (n + m) → Fin d) (i : Fin n) :
    (splitAssignment n m d assignment).1 i =
      assignment (Fin.castAdd m i) := by
  simp [splitAssignment, finSumFinEquiv_apply_left]

/-- The right part of a split assignment is the assignment at the last `m` positions. -/
@[simp] theorem splitAssignment_right {n m d : ℕ}
    (assignment : Fin (n + m) → Fin d) (i : Fin m) :
    (splitAssignment n m d assignment).2 i =
      assignment (Fin.natAdd n i) := by
  simp [splitAssignment, finSumFinEquiv_apply_right]

/-- Product of the matrix weights attached to an ordered edge list. -/
def edgeWeight {R : Type u} [CommMonoid R] {n d : ℕ}
    (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d) : R :=
  (edges.map fun edge =>
    M (assignment edge.1) (assignment edge.2)).prod

/-- The public graph-matrix value can be written with an ordinary list
product, exposing concatenation of disjoint edge lists. -/
theorem value_ofEdges_eq_list {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n edges) =
      ∑ assignment : Fin n → Fin d,
        edgeWeight M edges assignment := by
  rw [value_ofEdges]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [edgeWeight, ← Fin.prod_ofFn]
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map edges
      (fun edge => M (assignment edge.1) (assignment edge.2)))

/-- Edge order does not affect the fixed-matrix graph sum. -/
theorem value_ofEdges_perm {R : Type u} [CommSemiring R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    {left right : List (Fin n × Fin n)}
    (hperm : left.Perm right) :
    value M (ofEdges n left) = value M (ofEdges n right) := by
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  apply Finset.sum_congr rfl
  intro assignment _
  unfold edgeWeight
  exact (hperm.map fun edge =>
    M (assignment edge.1) (assignment edge.2)).prod_eq

/-- Relabel all graph vertices by a finite permutation. -/
def relabelEdges {n : ℕ} (σ : Equiv.Perm (Fin n))
    (edges : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  edges.map fun edge => (σ edge.1, σ edge.2)

end SymPlGH.Problem.GraphMatrix
