module

public import SymPlGH.Problem.Components
public import SymPlGH.Problem.Bipartite.BipartiteConnectedPublicReduction
public import SymPlGH.Problem.Planar.PlanarHomReverseInputWriter
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# Connected source components as public GH inputs

The source component machine certifies connectivity in the loopless
simple-graph support. Public GH connectivity uses occurrence steps in a
multigraph. Each support edge comes from an actual occurrence, so the
first certificate supplies the second without changing the graph word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

noncomputable section

/-- The public input of a connected source component is connected. -/
theorem ofPlanarHomMixedInput_connected
    (code : {g : MixedCode // g.PlanarValid 1 0})
    (hconnected : (PlanarHom.GraphComponentCode.support code.val).Connected) :
    ConnectedPublicGraph
      (PlaneGraphInput.ofPlanarHomMixedInput code) := by
  let input := PlaneGraphInput.ofPlanarHomMixedInput code
  let source := PlanarHom.GraphComponentCode.support code.val
  let G := input.val.toGraph (Classical.choose input.property)
  change G.Preconnected
  have hstep {u v : Fin code.val.vertices}
      (h : source.Adj u v) : G.EdgeStep u v := by
    obtain ⟨hne, edge, hedge, hforward | hback⟩ := h
    · obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hedge
      let publicIndex : Fin input.val.edges.length := ⟨index.val, by
        change index.val <
          (code.val.edges.map fun edge => (edge.1, edge.2.1)).length
        simpa only [List.length_map] using index.isLt⟩
      refine ⟨publicIndex, Or.inl ?_⟩
      constructor
      · apply Fin.ext
        simpa [G, input, PlaneGraphInput.ofPlanarHomMixedInput,
          PlaneGraphInput.ofPlanarHomPlanarValid,
          GraphCode.ofPlanarHomCode, MixedCode.underlying,
          GraphCode.toGraph] using hforward.1
      · apply Fin.ext
        simpa [G, input, PlaneGraphInput.ofPlanarHomMixedInput,
          PlaneGraphInput.ofPlanarHomPlanarValid,
          GraphCode.ofPlanarHomCode, MixedCode.underlying,
          GraphCode.toGraph] using hforward.2
    · obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hedge
      let publicIndex : Fin input.val.edges.length := ⟨index.val, by
        change index.val <
          (code.val.edges.map fun edge => (edge.1, edge.2.1)).length
        simpa only [List.length_map] using index.isLt⟩
      refine ⟨publicIndex, Or.inr ?_⟩
      constructor
      · apply Fin.ext
        simpa [G, input, PlaneGraphInput.ofPlanarHomMixedInput,
          PlaneGraphInput.ofPlanarHomPlanarValid,
          GraphCode.ofPlanarHomCode, MixedCode.underlying,
          GraphCode.toGraph] using hback.1
      · apply Fin.ext
        simpa [G, input, PlaneGraphInput.ofPlanarHomMixedInput,
          PlaneGraphInput.ofPlanarHomPlanarValid,
          GraphCode.ofPlanarHomCode, MixedCode.underlying,
          GraphCode.toGraph] using hback.2
  intro u v
  have hpath : Relation.ReflTransGen source.Adj u v :=
    (SimpleGraph.reachable_iff_reflTransGen u v).mp
      (hconnected u v)
  induction hpath with
  | refl => exact .refl
  | tail hpath hadj ih => exact ih.tail (hstep hadj)

/-- A connected source component has a public GH code with the same
occurrences and a proof-erased connectedness certificate. -/
def connectedComponentPublicInput
    (code : {g : MixedCode //
      g.PlanarValid 1 0 ∧
        (PlanarHom.GraphComponentCode.support g).Connected}) :
    ConnectedPublicGraphInput :=
  ⟨PlaneGraphInput.ofPlanarHomMixedInput
    ⟨code.val, code.property.1⟩,
    ofPlanarHomMixedInput_connected
      ⟨code.val, code.property.1⟩ code.property.2⟩

/-- The source component list with its mathematically proved promises
attached at each entry; proofs add no encoded payload. -/
def certifiedComponentMixedCodes (input : PlaneGraphInput) :
    List {g : MixedCode // g.PlanarValid 1 0 ∧
      (PlanarHom.GraphComponentCode.support g).Connected} :=
  SymPlGH.Complexity.Structured.listSubtypeOfForall
    (fun g => g.PlanarValid 1 0 ∧
      (PlanarHom.GraphComponentCode.support g).Connected)
    (componentMixedCodes input)
    (by
      intro code hmem
      have h := componentMixedCodes_promises input code hmem
      exact ⟨h.1, h.2.1⟩)

/-- The connected components of a public input, as connected public inputs. -/
def componentPublicInputs (input : PlaneGraphInput) :
    List ConnectedPublicGraphInput :=
  (certifiedComponentMixedCodes input).map
    connectedComponentPublicInput

/-- Every public component evaluates to the corresponding promised
mixed-source value, including singleton isolated vertices. -/
theorem value_eq_componentPublicProduct {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    value P input =
      ((componentPublicInputs input).map
        (fun code => value P code.val)).prod := by
  rw [value_eq_componentProduct]
  unfold componentPublicInputs
  have hlist : (certifiedComponentMixedCodes input).map Subtype.val =
      componentMixedCodes input := by
    exact SymPlGH.Complexity.Structured.listSubtypeOfForall_map_val
      _ _ _
  rw [← hlist]
  rw [List.map_map]
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro code _
  have hp := code.property
  let certified : {g : MixedCode // g.PlanarValid 1 0 ∧
      (PlanarHom.GraphComponentCode.support g).Connected} :=
    code
  change MixedCode.totalEvaluation _ _ _ code =
    value P (connectedComponentPublicInput certified).val
  simp only [MixedCode.totalEvaluation, dite_eq_left hp.1.1]
  exact planarHomMixed_value_eq_public P
    ⟨code, hp.1⟩

end
end SymPlGH.GHStatement
