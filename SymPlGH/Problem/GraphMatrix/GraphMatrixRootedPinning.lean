module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedJoin

/-!
# Conditional support-block pinning by rooted test graphs

Rooted test graphs supply functions on target colours. If a fixed
linear combination of those functions is a support-block indicator,
one can recover that block's graph-matrix contribution by querying
one rooted join per test. This is a checked, costed recovery formula.

The existence of a separating test family is an explicit premise.
The query construction is an edge-list public
graph code, including all isolated vertices and edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

universe u v

/-- The contribution of assignments whose root colour lies in one
specified support block. This definition makes sense even before
connectedness is supplied. -/
def rootedBlockValue {R : Type u} [CommSemiring R]
    {n d : ℕ} {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (edges : List (Fin (n + 1) × Fin (n + 1))) : R :=
  ∑ a : Fin d,
    if block a = k then rootedValue M edges a else 0

/-- The rooted block contribution is the ordinary full assignment
sum with an indicator on the root colour. -/
theorem rootedBlockValue_eq_sum_rootIndicator
    {R : Type u} [CommSemiring R] {n d : ℕ} {κ : Type v}
    [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (edges : List (Fin (n + 1) × Fin (n + 1))) :
    rootedBlockValue M block k edges =
      ∑ assignment : Fin (n + 1) → Fin d,
        if block (assignment 0) = k then
          edgeWeight M edges assignment else 0 := by
  classical
  unfold rootedBlockValue rootedValue
  symm
  calc
    (∑ assignment : Fin (n + 1) → Fin d,
        if block (assignment 0) = k then
          edgeWeight M edges assignment else 0) =
      ∑ pair : Fin d × (Fin n → Fin d),
        if block pair.1 = k then
          edgeWeight M edges (Fin.cons pair.1 pair.2) else 0 := by
            apply Fintype.sum_equiv
              (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).symm
            intro assignment
            simp [Fin.consEquiv, Fin.cons_self_tail]
    _ = ∑ a : Fin d,
          if block a = k then
            ∑ tail : Fin n → Fin d,
              edgeWeight M edges (Fin.cons a tail) else 0 := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : block a = k
            · simp [ha]
            · simp [ha]

/-- On a connected graph, a nonzero assignment lies in a specified
support block exactly when its root lies in that block. Hence the
corresponding term of the checked support-block decomposition is the
rooted block contribution. -/
theorem connected_supportBlockTerm_eq_rootedBlockValue
    {R : Type u} [Field R] {n d : ℕ} {κ : Type v}
    [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ)
    (hblock : ∀ i j, M i j ≠ 0 → block i = block j)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (hconnected : EdgeConnected edges) (k : κ) :
    (∑ assignment : Fin (n + 1) → Fin d,
      if ∀ v : Fin (n + 1), block (assignment v) = k then
        edgeWeight M edges assignment else 0) =
      rootedBlockValue M block k edges := by
  rw [rootedBlockValue_eq_sum_rootIndicator]
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases hweight : edgeWeight M edges assignment = 0
  · simp [hweight]
  · have hiff :
        (∀ v : Fin (n + 1), block (assignment v) = k) ↔
          block (assignment 0) = k := by
      constructor
      · intro hall
        exact hall 0
      · intro hroot v
        exact (block_constant_of_connected M block hblock
          edges hconnected assignment hweight v 0).trans hroot
    simp [hiff]

end SymPlGH.Problem.GraphMatrix
