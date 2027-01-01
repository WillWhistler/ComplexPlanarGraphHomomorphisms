module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRepeatedSweep
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convergence of finite component-label relaxation

This semantic layer works with finite vertex functions. A separate
bridge relates its update to the costed list-row machine. The proof
uses a natural potential, so it needs no shortest-path estimate or
edge-order convention beyond scanning each stored occurrence.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

variable {n : ℕ}

/-- Relax one undirected edge, assigning both endpoints the smaller
of their current labels. A loop changes nothing. -/
def relaxVertexLabels (labels : Fin n → Fin n)
    (edge : Fin n × Fin n) : Fin n → Fin n :=
  let minimum := min (labels edge.1) (labels edge.2)
  fun vertex => if vertex = edge.1 ∨ vertex = edge.2
    then minimum else labels vertex

/-- Scan the ordered edge occurrences once. -/
def sweepVertexLabels (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n) : Fin n → Fin n :=
  edges.foldl relaxVertexLabels labels

/-- The labels after a specified number of full sweeps. -/
def vertexLabelsAfter (edges : List (Fin n × Fin n)) :
    ℕ → Fin n → Fin n
  | 0 => id
  | rounds + 1 => sweepVertexLabels edges
      (vertexLabelsAfter edges rounds)

/-- Relaxing an edge never increases a vertex label. -/
theorem relaxVertexLabels_le
    (labels : Fin n → Fin n) (edge : Fin n × Fin n)
    (vertex : Fin n) :
    relaxVertexLabels labels edge vertex ≤ labels vertex := by
  by_cases hfirst : vertex = edge.1
  · subst vertex
    simp [relaxVertexLabels]
  · by_cases hsecond : vertex = edge.2
    · subst vertex
      simp [relaxVertexLabels, hfirst]
    · simp [relaxVertexLabels, hfirst, hsecond]

/-- A sweep never increases a vertex label. -/
theorem sweepVertexLabels_le
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n) (vertex : Fin n) :
    sweepVertexLabels edges labels vertex ≤ labels vertex := by
  induction edges generalizing labels with
  | nil => rfl
  | cons edge rest ih =>
      change sweepVertexLabels rest
          (relaxVertexLabels labels edge) vertex ≤ labels vertex
      exact (ih _).trans (relaxVertexLabels_le labels edge vertex)

/-- Relaxing an edge keeps every label in the component of its vertex. -/
theorem relaxVertexLabels_preserves_component
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hinvariant : ∀ vertex,
      edgeComponentRoot edges (labels vertex) =
        edgeComponentRoot edges vertex)
    (edge : Fin n × Fin n) (hmem : edge ∈ edges) :
    ∀ vertex,
      edgeComponentRoot edges (relaxVertexLabels labels edge vertex) =
        edgeComponentRoot edges vertex := by
  have hedge : edgeComponentRoot edges edge.1 =
      edgeComponentRoot edges edge.2 :=
    (edgeComponentRoot_eq_iff edges edge.1 edge.2).mpr
      (Relation.EqvGen.rel _ _ (Or.inl hmem))
  have hminimum : edgeComponentRoot edges
      (min (labels edge.1) (labels edge.2)) =
        edgeComponentRoot edges edge.1 := by
    rcases le_total (labels edge.1) (labels edge.2) with h | h
    · simp [min_eq_left h, hinvariant edge.1]
    · rw [min_eq_right h, hinvariant edge.2]
      exact hedge.symm
  intro vertex
  by_cases hfirst : vertex = edge.1
  · subst vertex
    simpa [relaxVertexLabels] using hminimum
  · by_cases hsecond : vertex = edge.2
    · subst vertex
      simpa [relaxVertexLabels, hfirst] using hminimum.trans hedge
    · simpa [relaxVertexLabels, hfirst, hsecond] using
        hinvariant vertex

/-- A sweep keeps every label in the component of its vertex. -/
theorem sweepVertexLabels_preserves_component
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hinvariant : ∀ vertex,
      edgeComponentRoot edges (labels vertex) =
        edgeComponentRoot edges vertex) :
    ∀ vertex,
      edgeComponentRoot edges (sweepVertexLabels edges labels vertex) =
        edgeComponentRoot edges vertex := by
  have hprefix (consumed : List (Fin n × Fin n))
      (hsub : ∀ edge ∈ consumed, edge ∈ edges)
      (state : Fin n → Fin n)
      (hstate : ∀ vertex,
        edgeComponentRoot edges (state vertex) =
          edgeComponentRoot edges vertex) :
      ∀ vertex,
        edgeComponentRoot edges
            (consumed.foldl relaxVertexLabels state vertex) =
          edgeComponentRoot edges vertex := by
    induction consumed generalizing state with
    | nil => exact hstate
    | cons edge rest ih =>
        have hstep := relaxVertexLabels_preserves_component
          edges state hstate edge (hsub edge (by simp))
        have hrest : ∀ item ∈ rest, item ∈ edges := by
          intro item hitem
          exact hsub item (by simp [hitem])
        simpa [List.foldl_cons] using
          ih hrest (relaxVertexLabels state edge) hstep
  exact hprefix edges (by intros; assumption) labels hinvariant

/-- A sweep that leaves the row unchanged forces equal labels along
every stored edge. The proof uses the fact that all intermediate
updates are pointwise decreasing. -/
theorem edgeLabels_eq_of_sweep_stable
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hstable : sweepVertexLabels edges labels = labels) :
    ∀ edge ∈ edges, labels edge.1 = labels edge.2 := by
  induction edges generalizing labels with
  | nil => simp
  | cons edge rest ih =>
      let after := relaxVertexLabels labels edge
      have hhead : after = labels := by
        funext vertex
        have hle := relaxVertexLabels_le labels edge vertex
        have htail := sweepVertexLabels_le rest after vertex
        have hfinal := congrFun hstable vertex
        change sweepVertexLabels rest after vertex = labels vertex at hfinal
        exact le_antisymm hle (hfinal ▸ htail)
      have hendpoints : labels edge.1 = labels edge.2 := by
        have hu := congrFun hhead edge.1
        have hv := congrFun hhead edge.2
        simp only [after, relaxVertexLabels, ite_eq_left (Or.inl rfl)] at hu
        have hcond : edge.2 = edge.1 ∨ edge.2 = edge.2 := Or.inr rfl
        simp only [after, relaxVertexLabels, ite_eq_left hcond] at hv
        exact hu.symm.trans hv
      intro item hitem
      rcases List.mem_cons.mp hitem with rfl | hrest
      · exact hendpoints
      · have hrestStable : sweepVertexLabels rest labels = labels := by
          change sweepVertexLabels rest after = labels at hstable
          rw [hhead] at hstable
          exact hstable
        exact ih labels hrestStable item hrest

/-- At a stable sweep, labels are constant on each generated source
component. -/
theorem labels_eq_of_connected_and_stable
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hstable : sweepVertexLabels edges labels = labels)
    {first last : Fin n}
    (hconnected : Relation.EqvGen
      (EdgeAdjacent edges) first last) :
    labels first = labels last := by
  have hedge := edgeLabels_eq_of_sweep_stable edges labels hstable
  induction hconnected with
  | rel first last hstep =>
      rcases hstep with h | h
      · exact hedge (first, last) h
      · exact (hedge (last, first) h).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A natural potential for the bounded label row. -/
def vertexLabelPotential (labels : Fin n → Fin n) : ℕ :=
  ∑ vertex : Fin n, (labels vertex).val

/-- A sweep that changes the labels strictly decreases the label potential. -/
theorem vertexLabelPotential_lt_of_sweep_changed
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hchanged : sweepVertexLabels edges labels ≠ labels) :
    vertexLabelPotential (sweepVertexLabels edges labels) <
      vertexLabelPotential labels := by
  have hle (vertex : Fin n) :
      (sweepVertexLabels edges labels vertex).val ≤
        (labels vertex).val :=
    sweepVertexLabels_le edges labels vertex
  have hstrict : ∃ vertex : Fin n,
      (sweepVertexLabels edges labels vertex).val <
        (labels vertex).val := by
    by_contra hnone
    push_neg at hnone
    apply hchanged
    funext vertex
    exact Fin.ext (Nat.le_antisymm (hle vertex) (hnone vertex))
  exact Finset.sum_lt_sum
    (by intro vertex _; exact hle vertex)
    (by obtain ⟨vertex, hvertex⟩ := hstrict
        exact ⟨vertex, Finset.mem_univ _, hvertex⟩)

private theorem vertexLabelsAfter_potential_bound_of_unstable
    (edges : List (Fin n × Fin n)) (rounds : ℕ)
    (hunstable : sweepVertexLabels edges
      (vertexLabelsAfter edges rounds) ≠
        vertexLabelsAfter edges rounds) :
    vertexLabelPotential (vertexLabelsAfter edges rounds) + rounds ≤
      vertexLabelPotential (id : Fin n → Fin n) := by
  induction rounds with
  | zero => simp [vertexLabelsAfter]
  | succ rounds ih =>
      have hprev : sweepVertexLabels edges
          (vertexLabelsAfter edges rounds) ≠
            vertexLabelsAfter edges rounds := by
        intro hstable
        have hnext : vertexLabelsAfter edges (rounds + 1) =
            vertexLabelsAfter edges rounds := by
          change sweepVertexLabels edges
              (vertexLabelsAfter edges rounds) = _
          exact hstable
        apply hunstable
        rw [hnext]
        exact hstable
      have hdrop := vertexLabelPotential_lt_of_sweep_changed
        edges (vertexLabelsAfter edges rounds) hprev
      change vertexLabelPotential
        (sweepVertexLabels edges
          (vertexLabelsAfter edges rounds)) + (rounds + 1) ≤ _
      have hprevBound := ih hprev
      omega

/-- The initial potential fits strictly below the `n²` sweep
budget whenever a vertex exists. -/
private theorem initialVertexLabelPotential_lt_square
    (n : ℕ) (hn : 0 < n) :
    vertexLabelPotential (id : Fin n → Fin n) < n * n := by
  have hbound : vertexLabelPotential (id : Fin n → Fin n) ≤
      n * (n - 1) := by
    unfold vertexLabelPotential
    calc
      (∑ vertex : Fin n, vertex.val) ≤
          ∑ _vertex : Fin n, (n - 1 : ℕ) := by
            apply Finset.sum_le_sum
            intro vertex _
            exact Nat.le_pred_of_lt vertex.isLt
      _ = n * (n - 1) := by simp
  have hlt : n - 1 < n := by omega
  exact lt_of_le_of_lt hbound
    (Nat.mul_lt_mul_of_pos_left hlt hn)

/-- The bounded sweep is stable after `n²` rounds, independently of
edge order, loops and repeated occurrences. -/
theorem vertexLabelsAfter_square_stable
    (edges : List (Fin n × Fin n)) :
    sweepVertexLabels edges
        (vertexLabelsAfter edges (n * n)) =
      vertexLabelsAfter edges (n * n) := by
  by_cases hn : n = 0
  · subst n
    funext vertex
    exact vertex.elim0
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    by_contra hchange
    have hbound := vertexLabelsAfter_potential_bound_of_unstable
      edges (n * n) hchange
    have hinitial := initialVertexLabelPotential_lt_square n hpos
    omega

/-- The bounded path solver chooses no later than the vertex itself,
which passes the same connectivity predicate. -/
theorem edgeComponentRoot_le_vertex
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    edgeComponentRoot edges vertex ≤ vertex := by
  let source := occurrenceSource edges
  let target := occurrenceTarget edges
  let rows := List.ofFn (fun i : Fin edges.length => i)
  let vertices := List.ofFn (fun i : Fin n => i)
  have hsome := SymPlGH.Algorithm.Pfaffian.componentRootSearch_isSome
    source target rows vertices (by intro i; simp [vertices]) vertex
  have hfind : vertices.find?
      (SymPlGH.Algorithm.Pfaffian.componentRootPredicate
        source target rows vertex) =
      some (edgeComponentRoot edges vertex) := by
    change SymPlGH.Algorithm.Pfaffian.componentRootSearch
      source target rows vertices vertex =
        some (edgeComponentRoot edges vertex)
    exact (Option.some_get hsome).symm
  obtain ⟨_, i, hi, hbefore⟩ :=
    (List.find?_ofFn_eq_some.mp hfind)
  by_contra hnot
  have hvlt : vertex < i := by
    have hlt : vertex < edgeComponentRoot edges vertex := lt_of_not_ge hnot
    simpa using hi ▸ hlt
  exact hbefore vertex hvlt
    (SymPlGH.Algorithm.Pfaffian.componentRootPredicate_self
      source target rows vertex)

/-- Every sweep stays below the initial vertex-number row. -/
theorem vertexLabelsAfter_le_vertex
    (edges : List (Fin n × Fin n)) (rounds : ℕ)
    (vertex : Fin n) :
    vertexLabelsAfter edges rounds vertex ≤ vertex := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      exact (sweepVertexLabels_le edges _ vertex).trans ih

/-- Every sweep preserves the component of each label. -/
theorem vertexLabelsAfter_preserves_component
    (edges : List (Fin n × Fin n)) (rounds : ℕ) :
    ∀ vertex,
      edgeComponentRoot edges (vertexLabelsAfter edges rounds vertex) =
        edgeComponentRoot edges vertex := by
  induction rounds with
  | zero => intro vertex; rfl
  | succ rounds ih =>
      exact sweepVertexLabels_preserves_component edges _ ih

/-- A stable, component-preserving row below the vertex-number row
must consist of the canonical component roots. -/
theorem stableVertexLabels_eq_componentRoot
    (edges : List (Fin n × Fin n))
    (labels : Fin n → Fin n)
    (hstable : sweepVertexLabels edges labels = labels)
    (hinvariant : ∀ vertex,
      edgeComponentRoot edges (labels vertex) =
        edgeComponentRoot edges vertex)
    (hbelow : ∀ vertex, labels vertex ≤ vertex) :
    labels = edgeComponentRoot edges := by
  funext vertex
  let root := edgeComponentRoot edges vertex
  have hroot : edgeComponentRoot edges root = root :=
    edgeComponentRoot_idempotent edges vertex
  have hconn : Relation.EqvGen (EdgeAdjacent edges) root vertex :=
    (edgeComponentRoot_eq_iff edges root vertex).mp hroot
  have hsamelabel := labels_eq_of_connected_and_stable
    edges labels hstable hconn
  have hlower : root ≤ labels root := by
    have h := edgeComponentRoot_le_vertex edges (labels root)
    rwa [hinvariant root, hroot] at h
  have heq : labels root = root := le_antisymm (hbelow root) hlower
  calc
    labels vertex = labels root := hsamelabel.symm
    _ = root := heq
    _ = edgeComponentRoot edges vertex := rfl

/-- After `n²` complete ordered sweeps, every vertex stores exactly
the first vertex in its component. This includes loops, repeated
edge occurrences and isolated vertices. -/
theorem vertexLabelsAfter_square_eq_componentRoot
    (edges : List (Fin n × Fin n)) :
    vertexLabelsAfter edges (n * n) = edgeComponentRoot edges := by
  exact stableVertexLabels_eq_componentRoot edges _
    (vertexLabelsAfter_square_stable edges)
    (vertexLabelsAfter_preserves_component edges (n * n))
    (vertexLabelsAfter_le_vertex edges (n * n))

end SymPlGH.Problem.GraphMatrix
