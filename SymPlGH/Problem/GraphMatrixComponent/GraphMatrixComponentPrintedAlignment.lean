module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentLocalRenumber

/-!
# Exact printed edge list and local value alignment

The costed writer prints raw binary-CSP constraints. This module
identifies those constraints occurrence by occurrence with the typed
sorted-fiber edge list, then transfers the semantic component-value
theorem. No literal equality with the `Fintype.equivFin` code
word is assumed.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

variable {n d : ℕ} {K : Type*} [CommSemiring K]

/-- Public binary-constraint serialization of a typed graph edge. -/
def encodedEdge {m : ℕ}
    (edge : Fin m × Fin m) : CSP.RawConstraint :=
  { label := 0, scope := [edge.1.val, edge.2.val] }

/-- The index of the value of a vertex in the list of values is the index of the vertex in the
    list. -/
theorem idxOf_map_fin_val {m : ℕ}
    (vertices : List (Fin m)) (vertex : Fin m) :
    (vertices.map Fin.val).idxOf vertex.val =
      vertices.idxOf vertex := by
  induction vertices with
  | nil => rfl
  | cons first rest ih =>
      by_cases hsame : first = vertex
      · subst first
        simp [List.idxOf_cons_eq]
      · have hval : first.val ≠ vertex.val := by
          intro heq
          exact hsame (Fin.ext heq)
        rw [List.map_cons,
          List.idxOf_cons_ne _ hval,
          List.idxOf_cons_ne _ hsame,
          ih]

private theorem rawCompactEdge_at_occurrence
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (i : Fin edges.length) :
    rawCompactEdge
        ((compactFiberVertices edges root).map Fin.val)
        (encodedEdge edges[i]) =
      ((compactFiberEdge? edges root i).map encodedEdge).toList := by
  let origins := (compactFiberVertices edges root).map Fin.val
  let source := occurrenceSource edges i
  let target := occurrenceTarget edges i
  by_cases hsource : edgeComponentRoot edges source = root
  · have htarget : edgeComponentRoot edges target = root :=
      (edgeComponentRoot_eq_on_occurrence edges i).symm.trans hsource
    have hsourceMem : source.val ∈ origins :=
      (compactFiberOrigins_mem_iff edges root source).mpr hsource
    have htargetMem : target.val ∈ origins :=
      (compactFiberOrigins_mem_iff edges root target).mpr htarget
    have hfirst : origins.idxOf source.val < origins.length :=
      List.idxOf_lt_length_of_mem hsourceMem
    have hsecond : origins.idxOf target.val < origins.length :=
      List.idxOf_lt_length_of_mem htargetMem
    have hfirst' : origins.idxOf source.val <
        (compactFiberVertices edges root).length := by
      simpa [origins] using hfirst
    have hsecond' : origins.idxOf target.val <
        (compactFiberVertices edges root).length := by
      simpa [origins] using hsecond
    change (List.map Fin.val
      (compactFiberVertices edges root)).idxOf edges[i].1.val <
        (compactFiberVertices edges root).length at hfirst'
    change (List.map Fin.val
      (compactFiberVertices edges root)).idxOf edges[i].2.val <
        (compactFiberVertices edges root).length at hsecond'
    have hleft : rawCompactEdge origins (encodedEdge edges[i]) =
        [{ label := 0,
           scope := [origins.idxOf source.val,
             origins.idxOf target.val] }] := by
      simp [rawCompactEdge, encodedEdge, source, target,
        occurrenceSource, occurrenceTarget, origins,
        hfirst', hsecond']
      exact ⟨hfirst', hsecond'⟩
    rw [hleft]
    unfold compactFiberEdge?
    rw [dite_eq_left hsource]
    simp [encodedEdge, compactFiberEquiv_apply_val,
      origins, source, target, occurrenceSource,
      occurrenceTarget, idxOf_map_fin_val]
  · have hsourceNot : source.val ∉ origins := by
      intro hmem
      exact hsource ((compactFiberOrigins_mem_iff
        edges root source).mp hmem)
    have hfirst : ¬ origins.idxOf source.val < origins.length := by
      simpa only [List.idxOf_lt_length_iff] using hsourceNot
    have hfirst' : ¬ origins.idxOf source.val <
        (compactFiberVertices edges root).length := by
      simpa [origins] using hfirst
    change ¬ (List.map Fin.val
      (compactFiberVertices edges root)).idxOf edges[i].1.val <
        (compactFiberVertices edges root).length at hfirst'
    have hleft : rawCompactEdge origins (encodedEdge edges[i]) = [] := by
      simp [rawCompactEdge, encodedEdge, source,
        occurrenceSource, origins, hfirst']
      intro h
      exact False.elim (hfirst' h)
    rw [hleft]
    unfold compactFiberEdge?
    rw [dite_eq_right hsource]
    rfl

private theorem flatMap_eq_indexed_ofFn
    {α β : Type*} (values : List α) (f : α → List β) :
    (values.map f).flatten =
      (List.ofFn (fun i : Fin values.length => i)).flatMap
        (fun i => f values[i.val]) := by
  rw [List.flatMap_def]
  have hlist :
      (List.ofFn (fun i : Fin values.length => i)).map
          (fun i => f values[i.val]) =
        values.map f := by
    rw [List.map_ofFn]
    have hget := congrArg (List.map f)
      (List.ofFn_getElem (xs := values))
    simpa only [List.map_ofFn, Function.comp_def] using hget
  rw [hlist]

/-- The raw writer's ordered edge occurrences are precisely the
typed compact-fiber edge occurrences with their canonical public
binary-constraint serialization. -/
theorem rawCompactEdges_eq_compactFiberEdges
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    ((edges.map encodedEdge).map
      (rawCompactEdge
        ((compactFiberVertices edges root).map Fin.val))).flatten =
      (compactFiberEdges edges root).map encodedEdge := by
  let origins := (compactFiberVertices edges root).map Fin.val
  calc
    ((edges.map encodedEdge).map (rawCompactEdge origins)).flatten =
        (List.ofFn (fun i : Fin edges.length => i)).flatMap
          (fun i => rawCompactEdge origins (encodedEdge edges[i.val])) := by
      rw [List.map_map]
      exact flatMap_eq_indexed_ofFn edges
        (fun edge => rawCompactEdge origins (encodedEdge edge))
    _ = (List.ofFn (fun i : Fin edges.length => i)).flatMap
          (fun i =>
            ((compactFiberEdge? edges root i).map encodedEdge).toList) := by
      apply List.flatMap_congr
      intro i _
      exact rawCompactEdge_at_occurrence edges root i
    _ = (compactFiberEdges edges root).map encodedEdge := by
      rw [compactFiberEdges, List.map_filterMap,
        List.filterMap_eq_flatMap_toList]

/-- The actual checked printer's graph word is the sorted-fiber
typed graph code, including its unary isolated-vertex count. -/
theorem compactCheckedCode_eq_compactFiberCode
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    compactCheckedCode
        ((compactFiberVertices edges root).map Fin.val)
        (edges.map encodedEdge) =
      ofEdges (compactFiberVertices edges root).length
        (compactFiberEdges edges root) := by
  apply Subtype.ext
  apply CSP.RawInstance.ext
  · simp [compactCheckedCode, rawCompactCode, ofEdges]
  · change ((edges.map encodedEdge).map
        (rawCompactEdge
          ((compactFiberVertices edges root).map Fin.val))).flatten =
        (compactFiberEdges edges root).map encodedEdge
    exact rawCompactEdges_eq_compactFiberEdges edges root

/-- The compact checked code of a component has the same value as the component code. -/
theorem value_compactCheckedCode_eq_componentCode
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    value M (compactCheckedCode
      ((compactFiberVertices edges root).map Fin.val)
      (edges.map encodedEdge)) =
        value M (componentCode edges root) := by
  rw [compactCheckedCode_eq_compactFiberCode]
  exact value_compactFiberEdges_eq_componentCode M edges root

/-- The positive code at a fixed root has the same value as the component code of that root. -/
theorem value_positiveCodeAtFixedRoot_eq_componentCode
    (M : Fin d → Fin d → K) (code : Code)
    (root : { root : Fin code.val.variableCount //
      root ∈ fixedComponentRoots (edgesOfCode code) }) :
    value M (positiveCodeAtFixedRoot code root).val =
      value M (componentCode (edgesOfCode code) root.val) := by
  have hconstraints : code.val.constraints =
      (edgesOfCode code).map encodedEdge := by
    have h := congrArg
      (fun next : Code => next.val.constraints)
      (ofEdges_edgesOfCode code)
    change (edgesOfCode code).map
      (fun edge =>
        ({ label := 0,
           scope := [edge.1.val, edge.2.val] } : CSP.RawConstraint)) =
        code.val.constraints at h
    exact h.symm
  change value M (compactCheckedCode
      ((compactFiberVertices (edgesOfCode code) root.val).map Fin.val)
      code.val.constraints) = _
  rw [hconstraints]
  exact value_compactCheckedCode_eq_componentCode M
    (edgesOfCode code) root.val

private theorem fixedComponentRoots_toFinset
    (edges : List (Fin n × Fin n)) :
    (fixedComponentRoots edges).toFinset =
      activeComponentRoots edges := by
  ext root
  simpa using mem_fixedComponentRoots_iff edges root

/-- The printed positive connected component codes multiply to the
original graph-matrix value. This holds also at domain size `0` and
for the empty graph; no oracle query is needed in the empty product. -/
theorem value_eq_prod_compactPositiveComponents
    (M : Fin d → Fin d → K) (code : Code) :
    value M code =
      ((compactPositiveComponentList code).map fun component =>
        value M component.val).prod := by
  let edges := edgesOfCode code
  have hprinted :
      ((compactPositiveComponentList code).map fun component =>
        value M component.val).prod =
      ((fixedComponentRoots edges).map fun root =>
        value M (componentCode edges root)).prod := by
    unfold compactPositiveComponentList
    have hmap :
        ((fixedComponentRoots edges).attach.map fun root =>
          value M (positiveCodeAtFixedRoot code root).val) =
        ((fixedComponentRoots edges).attach.map fun root =>
          value M (componentCode edges root.val)) := by
      apply List.map_congr_left
      intro root _
      exact value_positiveCodeAtFixedRoot_eq_componentCode M
        code root
    simp only [List.map_map, Function.comp_def]
    rw [hmap]
    exact congrArg List.prod
      (List.attach_map_val (f := fun root =>
        value M (componentCode edges root)))
  calc
    value M code =
        ∏ root : ActiveComponentRoot edges,
          value M (componentCode edges root.val) := by
      calc
        value M code =
            value M (ofEdges code.val.variableCount edges) :=
          congrArg (value M) (ofEdges_edgesOfCode code).symm
        _ = _ := value_eq_prod_componentCodes M edges
    _ = ∏ root ∈ activeComponentRoots edges,
          value M (componentCode edges root) := by
      exact Finset.prod_coe_sort
        (activeComponentRoots edges)
        (fun root => value M (componentCode edges root))
    _ = ((fixedComponentRoots edges).map fun root =>
          value M (componentCode edges root)).prod := by
      rw [← fixedComponentRoots_toFinset edges]
      exact List.prod_toFinset _ (fixedComponentRoots_nodup edges)
    _ = _ := hprinted.symm

end SymPlGH.Problem.GraphMatrix
