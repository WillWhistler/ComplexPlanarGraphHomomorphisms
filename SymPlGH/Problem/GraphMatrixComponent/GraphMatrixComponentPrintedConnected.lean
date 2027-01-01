module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPrintedAlignment

/-!
# Connectedness of the printed component codes

The compact writer's sorted-fiber numbering is a permutation of the
semantic connected component numbering. The public positive code
therefore satisfies the connected-source predicate used by rooted
pinning, including singleton isolated vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped BigOperators

variable {n : ℕ}

/-- Connectedness survives a bijective renumbering of the vertices. -/
theorem edgeConnected_relabel
    {a b : ℕ} (σ : Fin a ≃ Fin b)
    (edges : List (Fin a × Fin a))
    (hconnected : EdgeConnected edges) :
    EdgeConnected (edges.map fun edge =>
      (σ edge.1, σ edge.2)) := by
  let mapped := edges.map fun edge => (σ edge.1, σ edge.2)
  have hstep {u v : Fin a} (hadj : EdgeAdjacent edges u v) :
      EdgeAdjacent mapped (σ u) (σ v) := by
    rcases hadj with hforward | hreverse
    · exact Or.inl (List.mem_map.mpr
        ⟨(u, v), hforward, rfl⟩)
    · exact Or.inr (List.mem_map.mpr
        ⟨(v, u), hreverse, rfl⟩)
  have hpath {u v : Fin a}
      (path : Relation.EqvGen (EdgeAdjacent edges) u v) :
      Relation.EqvGen (EdgeAdjacent mapped) (σ u) (σ v) := by
    induction path with
    | rel u v hadj =>
        exact Relation.EqvGen.rel _ _ (hstep hadj)
    | refl => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 =>
        exact Relation.EqvGen.trans _ _ _ ih1 ih2
  intro u v
  simpa [mapped] using
    (hpath (hconnected (σ.symm u) (σ.symm v)))

/-- The writer's typed sorted-fiber edge list is connected. -/
theorem compactFiberEdges_connected
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    EdgeConnected (compactFiberEdges edges root) := by
  rw [compactFiberEdges_eq_relabel]
  exact edgeConnected_relabel
    (semanticToCompactEquiv edges root)
    (componentEdges edges root)
    (componentEdges_connected edges root)

private theorem edgesOfCode_ofEdges_compact
    {m : ℕ} (edges : List (Fin m × Fin m)) :
    edgesOfCode (ofEdges m edges) = edges := by
  apply List.ext_getElem
  · rw [edgesOfCode_length]
    simp [ofEdges]
  · intro i hi hj
    simp [edgesOfCode, ofEdges, CSP.RawInstance.variableAt,
      CSP.RawInstance.constraintAt, Encoding.Table.entry,
      Encoding.Table.boundedEntry]
    rfl

/-- Every printed positive code is connected in the public source
predicate, after the required positive-count cast. -/
theorem positiveCodeAtFixedRoot_connected
    (code : Code)
    (root : { root : Fin code.val.variableCount //
      root ∈ fixedComponentRoots (edgesOfCode code) }) :
    EdgeConnected (positiveEdges
      (positiveCodeAtFixedRoot code root)) := by
  let edges := edgesOfCode code
  let origins := (compactFiberVertices edges root.val).map Fin.val
  have hconstraints : code.val.constraints =
      edges.map encodedEdge := by
    have h := congrArg
      (fun next : Code => next.val.constraints)
      (ofEdges_edgesOfCode code)
    change edges.map encodedEdge = code.val.constraints at h
    exact h.symm
  have hbase : EdgeConnected
      (edgesOfCode (positiveCodeAtFixedRoot code root).val) := by
    change EdgeConnected
      (edgesOfCode (compactCheckedCode origins code.val.constraints))
    rw [hconstraints]
    change EdgeConnected (edgesOfCode (compactCheckedCode
      ((compactFiberVertices edges root.val).map Fin.val)
      (edges.map encodedEdge)))
    rw [compactCheckedCode_eq_compactFiberCode,
      edgesOfCode_ofEdges_compact]
    exact compactFiberEdges_connected edges root.val
  have hcount :
      (positiveCodeAtFixedRoot code root).val.val.variableCount - 1 + 1 =
        (positiveCodeAtFixedRoot code root).val.val.variableCount :=
    Nat.sub_add_cancel (positiveCodeAtFixedRoot code root).prop
  change EdgeConnected ((edgesOfCode
    (positiveCodeAtFixedRoot code root).val).map fun edge =>
      (Fin.cast hcount.symm edge.1,
        Fin.cast hcount.symm edge.2))
  exact edgeConnected_relabel (Fin.castOrderIso hcount.symm).toEquiv
    _ hbase

/-- The writer's ordered output, equipped with erased connectedness
proofs. The underlying public code word is unchanged. -/
def compactConnectedComponentList (code : Code) :
    List ConnectedPositiveCode :=
  (fixedComponentRoots (edgesOfCode code)).attach.map fun root =>
    ⟨positiveCodeAtFixedRoot code root,
      positiveCodeAtFixedRoot_connected code root⟩

/-- Forgetting connectedness yields exactly the positive public list. -/
theorem compactConnectedComponentList_erase (code : Code) :
    (compactConnectedComponentList code).map Subtype.val =
      compactPositiveComponentList code := by
  simp [compactConnectedComponentList,
    compactPositiveComponentList, List.map_map,
    Function.comp_def]

/-- The connected-code list uses the same source-paid TM2 writer:
connectedness proofs have no serialized payload. -/
noncomputable def compactConnectedComponentListProgram :
    Program Code (List ConnectedPositiveCode) bitEncoding
      (listBitEncoding connectedPositiveBitEncoding) := by
  have hpoly : PolytimeComputable bitEncoding
      (listBitEncoding connectedPositiveBitEncoding)
      compactConnectedComponentList := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := compactConnectedComponentList)
      (raw := compactPositiveComponentListProgram.polytime)
    · intro _; rfl
    · intro code
      have hword := listBitEncoding_encode_map_of_encode_eq
        connectedPositiveBitEncoding positiveBitEncoding
        Subtype.val (by intro value; rfl)
        (compactConnectedComponentList code)
      rw [compactConnectedComponentList_erase] at hword
      simpa only [id_eq,
        compactPositiveComponentListProgram_run] using hword
  exact Program.ofPolytime bitEncoding
    (listBitEncoding connectedPositiveBitEncoding)
    compactConnectedComponentList hpoly

/-- `compactConnectedComponentListProgram` computes `compactConnectedComponentList`. -/
@[simp] theorem compactConnectedComponentListProgram_run
    (code : Code) :
    compactConnectedComponentListProgram.run code =
      compactConnectedComponentList code := rfl

/-- The original value is the product of the actual printed,
positive connected public component queries. -/
theorem value_eq_prod_compactConnectedComponents
    {d : ℕ} {K : Type*} [CommSemiring K]
    (M : Fin d → Fin d → K) (code : Code) :
    value M code =
      ((compactConnectedComponentList code).map fun component =>
        value M component.val.val).prod := by
  rw [value_eq_prod_compactPositiveComponents]
  rw [← compactConnectedComponentList_erase code]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
