module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDiagonalLoopMoments
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGTwoHubNeighborFilter
public import Mathlib.Tactic

/-!
# Two unpinned hubs and three exact graph moments

An arbitrary checked graph receives two new vertices. We add `h`
copies of their mutual edge, `t` spokes from every old vertex to
each hub, and `u` further spokes to the first hub. All three copy
counts are supplied separately; no hub is pinned. This is the
physical graph used in the normalized-Gram positive-matrix route.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- An old vertex in the graph with two hubs. -/
def bgMomentOld {n : ℕ} (v : Fin n) : Fin (n + 2) :=
  Fin.castAdd 2 v

/-- The first hub. -/
def bgMomentFirstHub (n : ℕ) : Fin (n + 2) :=
  Fin.natAdd n (0 : Fin 2)

/-- The second hub. -/
def bgMomentSecondHub (n : ℕ) : Fin (n + 2) :=
  Fin.natAdd n (1 : Fin 2)

/-- Original edges first, hub edge copies second, and the three
spoke blocks in ascending old-vertex order. -/
def bgUnpinnedHubMomentEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) (h t u : ℕ) :
    List (Fin (n + 2) × Fin (n + 2)) :=
  (edges.map fun edge =>
      (bgMomentOld edge.1, bgMomentOld edge.2)) ++
    List.replicate h (bgMomentFirstHub n, bgMomentSecondHub n) ++
    (List.finRange n).flatMap (fun v =>
      List.replicate t (bgMomentOld v, bgMomentFirstHub n) ++
      List.replicate t (bgMomentOld v, bgMomentSecondHub n) ++
      List.replicate u (bgMomentOld v, bgMomentFirstHub n))

/-- Checked ordinary graph query; it retains every source occurrence
and both declared hub vertices, including on the empty graph. -/
def bgUnpinnedHubMomentCode (source : Code) (h t u : ℕ) : Code :=
  ofEdges (source.val.variableCount + 2)
    (bgUnpinnedHubMomentEdges (edgesOfCode source) h t u)

/-- The original assignment and both unpinned hub colours, in literal
source-then-hub vertex order. -/
def bgUnpinnedHubAssignmentEquiv (n d : ℕ) :
    (Fin (n + 2) → Fin d) ≃
      (Fin n → Fin d) × (Fin d × Fin d) :=
  (splitAssignment n 2 d).trans
    (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv (Fin d)))

/-- The unpinned hub assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem bgUnpinnedHubAssignmentEquiv_old
    {n d : ℕ} (a : Fin (n + 2) → Fin d) (v : Fin n) :
    (bgUnpinnedHubAssignmentEquiv n d a).1 v =
      a (bgMomentOld v) := by
  simp [bgUnpinnedHubAssignmentEquiv, bgMomentOld]

/-- The unpinned hub assignment equivalence reads the first hub from the assignment. -/
@[simp] theorem bgUnpinnedHubAssignmentEquiv_first
    {n d : ℕ} (a : Fin (n + 2) → Fin d) :
    (bgUnpinnedHubAssignmentEquiv n d a).2.1 =
      a (bgMomentFirstHub n) := by
  simp [bgUnpinnedHubAssignmentEquiv, bgMomentFirstHub,
    finTwoArrowEquiv]

/-- The unpinned hub assignment equivalence reads the second hub from the assignment. -/
@[simp] theorem bgUnpinnedHubAssignmentEquiv_second
    {n d : ℕ} (a : Fin (n + 2) → Fin d) :
    (bgUnpinnedHubAssignmentEquiv n d a).2.2 =
      a (bgMomentSecondHub n) := by
  simp [bgUnpinnedHubAssignmentEquiv, bgMomentSecondHub,
    finTwoArrowEquiv]

private theorem bg_hub_spoke_product
    {α R : Type*} [CommMonoid R]
    (vertices : List α) (first second : α → R) (t u : ℕ) :
    (vertices.flatMap fun v =>
      List.replicate t (first v) ++
      List.replicate t (second v) ++
      List.replicate u (first v)).prod =
      (vertices.map fun v =>
        (first v * second v) ^ t * first v ^ u).prod := by
  induction vertices with
  | nil => simp
  | cons v rest ih =>
      simp only [List.flatMap_cons, List.map_cons,
        List.prod_cons, List.prod_append, List.prod_replicate]
      rw [ih]
      simp [mul_pow, mul_assoc, mul_comm, mul_left_comm]

/-- Weight of every physical edge block under one assignment. -/
theorem bgUnpinnedHubMomentEdges_weight
    {n d : ℕ} {R : Type*} [CommMonoid R]
    (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n)) (h t u : ℕ)
    (a : Fin (n + 2) → Fin d) :
    edgeWeight M (bgUnpinnedHubMomentEdges edges h t u) a =
      edgeWeight M edges (fun v => a (bgMomentOld v)) *
        M (a (bgMomentFirstHub n)) (a (bgMomentSecondHub n)) ^ h *
        ((List.finRange n).map fun v =>
          (M (a (bgMomentOld v)) (a (bgMomentFirstHub n)) *
            M (a (bgMomentOld v)) (a (bgMomentSecondHub n))) ^ t *
          M (a (bgMomentOld v)) (a (bgMomentFirstHub n)) ^ u).prod := by
  classical
  have hspokes := bg_hub_spoke_product (List.finRange n)
    (fun v => M (a (bgMomentOld v)) (a (bgMomentFirstHub n)))
    (fun v => M (a (bgMomentOld v)) (a (bgMomentSecondHub n)))
    t u
  simp only [edgeWeight, bgUnpinnedHubMomentEdges,
    List.map_append, List.prod_append,
    List.map_flatMap, List.map_replicate,
    List.prod_replicate]
  rw [hspokes]
  simp [List.map_map, Function.comp_def,
    mul_assoc, mul_comm, mul_left_comm]

/-- Three-parameter moment value of the literal unpinned query. -/
theorem bgUnpinnedHubMomentCode_value
    {d : ℕ} {R : Type*} [CommSemiring R]
    (M : Fin d → Fin d → R)
    (source : Code) (h t u : ℕ) :
    value M (bgUnpinnedHubMomentCode source h t u) =
      ∑ assignment :
          (Fin source.val.variableCount → Fin d) ×
            (Fin d × Fin d),
        edgeWeight M (edgesOfCode source) assignment.1 *
          M assignment.2.1 assignment.2.2 ^ h *
          (∏ v : Fin source.val.variableCount,
            (M (assignment.1 v) assignment.2.1 *
              M (assignment.1 v) assignment.2.2) ^ t *
              M (assignment.1 v) assignment.2.1 ^ u) := by
  classical
  rw [bgUnpinnedHubMomentCode, value_ofEdges_eq_list]
  apply Fintype.sum_equiv
    (bgUnpinnedHubAssignmentEquiv source.val.variableCount d)
  intro a
  rw [bgUnpinnedHubMomentEdges_weight]
  have hold : (fun v => a (bgMomentOld v)) =
      (bgUnpinnedHubAssignmentEquiv
        source.val.variableCount d a).1 := by
    funext v
    exact (bgUnpinnedHubAssignmentEquiv_old a v).symm
  rw [hold]
  simp [Fin.prod_univ_def,
    bgUnpinnedHubAssignmentEquiv_old,
    bgUnpinnedHubAssignmentEquiv_first,
    bgUnpinnedHubAssignmentEquiv_second]

end SymPlGH.Problem.GraphMatrix
