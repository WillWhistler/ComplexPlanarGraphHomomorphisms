module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionExactReduction

/-!
# Substituting a fixed two-terminal gadget for every edge

A gadget is a fixed multigraph on the vertices `Fin (k + 2)`: vertex `0` and
vertex `1` are its terminals, the other `k` vertices are inner. Replacing every
edge occurrence `(a, b)` of a graph by a private copy of the gadget, glued at `a`
and `b`, and summing the colours of the inner vertices, turns the value of a
matrix `M` on the new graph into the value of the gadget matrix of `M` on the
old graph. The gadget need not be planar. Loops, repeated edges and isolated
vertices of the old graph keep their meaning.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Problem.GraphMatrix
open scoped BigOperators

/-- The gadget matrix: the terminals carry the two colours, the inner vertices
are summed, and each gadget edge contributes one factor of `M`. -/
def gadgetMatrix {R : Type*} [CommSemiring R] {d k : ℕ}
    (M : Fin d → Fin d → R) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (a b : Fin d) : R :=
  ∑ inner : Fin k → Fin d, edgeWeight M gadget (Fin.cons a (Fin.cons b inner))

/-- An old vertex in the first block of the substituted graph. -/
def gadgetOld {n l : ℕ} (vertex : Fin n) : Fin (n + l) :=
  Fin.castAdd l vertex

/-- The inner vertex `t` of the copy of the gadget at edge occurrence `i`. -/
def gadgetInner {n m k : ℕ} (i : Fin m) (t : Fin k) : Fin (n + m * k) :=
  Fin.natAdd n (finProdFinEquiv (i, t))

/-- The vertices of the copy of the gadget at edge occurrence `i` of `edge`. -/
def gadgetSlots {n m k : ℕ} (edge : Fin n × Fin n) (i : Fin m) :
    Fin (k + 2) → Fin (n + m * k) :=
  Fin.cons (gadgetOld edge.1) (Fin.cons (gadgetOld edge.2) (gadgetInner i))

/-- The edges of the substituted graph, in occurrence-major order. -/
def gadgetEdges {n k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (edges : List (Fin n × Fin n)) :
    List (Fin (n + edges.length * k) × Fin (n + edges.length * k)) :=
  (List.ofFn fun i : Fin edges.length =>
    gadget.map fun e => (gadgetSlots edges[i] i e.1, gadgetSlots edges[i] i e.2)).flatten

/-- The graph code obtained by substituting the gadget for every edge. -/
def gadgetCode {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2))) (source : Code) : Code :=
  ofEdges (source.val.variableCount + (edgesOfCode source).length * k)
    (gadgetEdges gadget (edgesOfCode source))

/-- Separate colourings of the old vertices and of the inner vertices of each
copy of the gadget. -/
def gadgetAssignmentEquiv (n m k d : ℕ) :
    (Fin (n + m * k) → Fin d) ≃ (Fin n → Fin d) × (Fin m → Fin k → Fin d) :=
  (seriesSquareAssignmentEquiv n (m * k) d).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        (Equiv.curry _ _ _)))

theorem gadgetAssignmentEquiv_old {n m k d : ℕ} (σ : Fin (n + m * k) → Fin d)
    (v : Fin n) : (gadgetAssignmentEquiv n m k d σ).1 v = σ (gadgetOld v) := rfl

theorem gadgetAssignmentEquiv_inner {n m k d : ℕ} (σ : Fin (n + m * k) → Fin d)
    (i : Fin m) (t : Fin k) :
    (gadgetAssignmentEquiv n m k d σ).2 i t = σ (gadgetInner i t) := by
  simp [gadgetAssignmentEquiv, gadgetInner, seriesSquareAssignmentEquiv,
    Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow, finSumFinEquiv_apply_right]

/-- One colouring of the substituted graph factors over the copies. -/
theorem gadget_edge_weight {R : Type*} [CommMonoid R] {n d k : ℕ}
    (M : Fin d → Fin d → R) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (edges : List (Fin n × Fin n)) (σ : Fin (n + edges.length * k) → Fin d) :
    edgeWeight M (gadgetEdges gadget edges) σ =
      ∏ i : Fin edges.length,
        edgeWeight M gadget
          (Fin.cons ((gadgetAssignmentEquiv n edges.length k d σ).1 edges[i].1)
            (Fin.cons ((gadgetAssignmentEquiv n edges.length k d σ).1 edges[i].2)
              ((gadgetAssignmentEquiv n edges.length k d σ).2 i))) := by
  simp only [edgeWeight, gadgetEdges, List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  have hslots : (σ ∘ gadgetSlots edges[i] i) =
      Fin.cons ((gadgetAssignmentEquiv n edges.length k d σ).1 edges[i].1)
        (Fin.cons ((gadgetAssignmentEquiv n edges.length k d σ).1 edges[i].2)
          ((gadgetAssignmentEquiv n edges.length k d σ).2 i)) := by
    funext s
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun t => ?_) s) s
    · rfl
    · rfl
    · simp only [Function.comp_apply, gadgetSlots, Fin.cons_succ]
      exact (gadgetAssignmentEquiv_inner σ i t).symm
  rw [← hslots]
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- Gadget substitution on an edge list. -/
theorem value_ofEdges_gadgetEdges {R : Type*} [CommSemiring R] {d k n : ℕ}
    (M : Fin d → Fin d → R) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges (n + edges.length * k) (gadgetEdges gadget edges)) =
      value (gadgetMatrix M gadget) (ofEdges n edges) := by
  classical
  rw [value_ofEdges_eq_list, value_ofEdges_eq_list]
  calc
    (∑ σ : Fin (n + edges.length * k) → Fin d,
        edgeWeight M (gadgetEdges gadget edges) σ) =
      ∑ pair : (Fin n → Fin d) × (Fin edges.length → Fin k → Fin d),
        ∏ i : Fin edges.length,
          edgeWeight M gadget
            (Fin.cons (pair.1 edges[i].1) (Fin.cons (pair.1 edges[i].2) (pair.2 i))) := by
      apply Fintype.sum_equiv (gadgetAssignmentEquiv n edges.length k d)
      intro σ
      exact gadget_edge_weight M gadget edges σ
    _ = ∑ old : Fin n → Fin d, ∑ inner : Fin edges.length → Fin k → Fin d,
          ∏ i : Fin edges.length,
            edgeWeight M gadget
              (Fin.cons (old edges[i].1) (Fin.cons (old edges[i].2) (inner i))) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ old : Fin n → Fin d,
          ∏ i : Fin edges.length, gadgetMatrix M gadget (old edges[i].1) (old edges[i].2) := by
      apply Finset.sum_congr rfl
      intro old _
      simpa only [gadgetMatrix] using
        (Fintype.prod_sum (fun i : Fin edges.length => fun τ : Fin k → Fin d =>
          edgeWeight M gadget
            (Fin.cons (old edges[i].1) (Fin.cons (old edges[i].2) τ)))).symm
    _ = ∑ old : Fin n → Fin d, edgeWeight (gadgetMatrix M gadget) edges old := by
      apply Finset.sum_congr rfl
      intro old _
      exact Fin.prod_univ_fun_getElem edges
        (fun edge => gadgetMatrix M gadget (old edge.1) (old edge.2))

/-- **Gadget substitution.** For every graph code, the value of `M` on the
graph with the gadget substituted for every edge is the value of the gadget
matrix on the graph. -/
theorem gadgetCode_value {R : Type*} [CommSemiring R] {d k : ℕ}
    (M : Fin d → Fin d → R) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (source : Code) :
    value M (gadgetCode gadget source) = value (gadgetMatrix M gadget) source := by
  unfold gadgetCode
  rw [value_ofEdges_gadgetEdges, ofEdges_edgesOfCode]

end SymPlGH.Paper.AllGraphs
