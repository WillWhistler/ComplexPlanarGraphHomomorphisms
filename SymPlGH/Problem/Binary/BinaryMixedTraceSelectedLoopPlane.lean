module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoops
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import PlanarHom.LoopAdditionMachines

/-!
# Planarity of selected-site private loops

The paid selected-index list from the mixed trace roster is a list of
valid physical vertices. Rooted single-loop attachment preserves the
given planar embedding even when a selected vertex is isolated or
incident with existing loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

set_option backward.isDefEq.respectTransparency false

def selectedMixedLoops (input : PlaneGraphInput)
    (labels : List ℕ) (complete : labels.length = input.val.vertices) :
    {g : MixedCode // g.PlanarValid 1 0} := by
  let selected := binaryMixedTraceSelectedVertices labels
  have inBounds : ∀ r ∈ selected,
      r < input.toPlanarHomMixedInput.val.vertices := by
    intro r present
    have bounded := binaryMixedTraceSelectedVertices_lt labels r present
    simpa [PlaneGraphInput.toPlanarHomMixedInput,
      GraphCode.toPlanarHomMixedCode, complete] using bounded
  exact ⟨MixedCode.addLoopsAt 0 selected input.toPlanarHomMixedInput.val,
    MixedCode.addLoopsAt_planar 0 (by decide) selected
      input.toPlanarHomMixedInput.val input.toPlanarHomMixedInput.property inBounds⟩

theorem selectedMixedLoops_public_eq (input : PlaneGraphInput)
    (labels : List ℕ) (complete : labels.length = input.val.vertices) :
    (PlaneGraphInput.ofPlanarHomMixedInput
      (selectedMixedLoops input labels complete)).val =
        ⟨input.val.vertices,
          input.val.edges ++
            (binaryMixedTraceSelectedVertices labels).map
              (fun vertex => (vertex, vertex))⟩ := by
  simp [PlaneGraphInput.ofPlanarHomMixedInput,
    PlaneGraphInput.ofPlanarHomPlanarValid,
    GraphCode.ofPlanarHomCode, MixedCode.underlying,
    MixedCode.addLoopsAt, selectedMixedLoops,
    PlaneGraphInput.toPlanarHomMixedInput,
    GraphCode.toPlanarHomMixedCode, List.map_append,
    List.map_map, Function.comp_def]

/-- Exact plane graph with only the second-roster vertices looped.
The original edge prefix, vertex count, and selected loop order are
literal. -/
def appendSelectedMixedTraceLoops (input : PlaneGraphInput)
    (labels : List ℕ) (complete : labels.length = input.val.vertices) :
    PlaneGraphInput :=
  ⟨⟨input.val.vertices,
      input.val.edges ++ (binaryMixedTraceSelectedVertices labels).map
        (fun vertex => (vertex, vertex))⟩,
    (selectedMixedLoops_public_eq input labels complete) ▸
      (PlaneGraphInput.ofPlanarHomMixedInput
        (selectedMixedLoops input labels complete)).property⟩

/-- Appending the selected trace loops keeps the vertices and adds one loop at each selected
    vertex. -/
@[simp] theorem appendSelectedMixedTraceLoops_graph
    (input : PlaneGraphInput) (labels : List ℕ)
    (complete : labels.length = input.val.vertices) :
    (appendSelectedMixedTraceLoops input labels complete).val.vertices =
      input.val.vertices ∧
    (appendSelectedMixedTraceLoops input labels complete).val.edges =
      input.val.edges ++ (binaryMixedTraceSelectedVertices labels).map
        (fun vertex => (vertex, vertex)) := by
  exact ⟨rfl, rfl⟩

end SymPlGH.GHStatement
