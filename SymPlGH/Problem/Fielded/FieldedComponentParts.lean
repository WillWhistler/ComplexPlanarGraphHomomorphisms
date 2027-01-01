module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletionAnchors
public import SymPlGH.Problem.ShoreRestriction

/-!
# Read the original vertex components of the public shore graph

The component machine partitions the numbered source
vertices, including all isolated vertices. Its written parts
define closed selections of the same original graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement PlanarHom.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian (EndpointStep)

namespace PlaneInput

/-- The actual original vertex lists of all graph components,
in the component machine's order. -/
def completionComponentPartsProgram :
    Program PlaneInput (List (List ℕ)) publicInputBits
      (SymPlGH.listBitEncoding (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)) := by
  have inverse : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneInput (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  let raw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses inverse public_to_markedMixed_polytime
  have mixed : FP (BitEncoding.ofLocal publicInputBits) MixedCode.encoding markedMixedCode := raw
  let partition := mixed.comp PlanarHom.GraphComponentMachines.fp_parts
  let source := partition.toLocalProgram PlanarHom.GraphComponentMachines.partsCode.toFinEncoding (fun _ => rfl)
  let framed := PlanarHom.LocalListRecode.localProgram BitEncoding.nat.list
  let row := PlanarHom.LocalListRecode.localProgram BitEncoding.nat
  exact (mapFramedList row).comp (framed.comp source)

/-- The program computes the completion component parts of a plane input. -/
@[simp] theorem completionComponentPartsProgram_run (input : PlaneInput) :
    completionComponentPartsProgram.run input = input.completionComponentParts := by
  change input.completionComponentParts.map (fun row : List ℕ => row) = _
  exact List.map_id _

/-- The printed numerical index selects an entire component in
the original shore coordinates. -/
def completionComponentSelection (input : PlaneInput) (i : Fin input.completionComponentParts.length) :
    input.val.ClosedSelection (Classical.choose input.property) where
  vertices := {v | (input.completionVertexNumber v).val ∈ input.completionComponentParts.get i}
  edgeClosed e := by
    let G := input.val.toGraph (Classical.choose input.property)
    change ((input.completionVertexNumber (G.src e)).val ∈ input.completionComponentParts.get i) ↔
      ((input.completionVertexNumber (G.dst e)).val ∈ input.completionComponentParts.get i)
    rw [input.completionComponentParts_mem_iff_connected_anchor,
      input.completionComponentParts_mem_iff_connected_anchor]
    have edge : input.CompletionConnected (G.src e) (G.dst e) :=
      Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩
    exact ⟨fun reach => .trans _ _ _ (.symm _ _ edge) reach,fun reach => .trans _ _ _ edge reach⟩

/-- The original incidence relation on every numbered part
reduces to the paths of the selected subgraph. -/
theorem completionComponentSelection_connected (input : PlaneInput)
    (i : Fin input.completionComponentParts.length) :
    let S := input.completionComponentSelection i
    ∀ a b, Relation.EqvGen
      (EndpointStep (S.code.toGraph S.code_valid).src (S.code.toGraph S.code_valid).dst) a b := by
  let S := input.completionComponentSelection i
  change ∀ a b, Relation.EqvGen (EndpointStep (S.code.toGraph S.code_valid).src
    (S.code.toGraph S.code_valid).dst) a b
  intro a b
  apply S.lift_reachability
  have near (v : Fin S.code.leftVertices ⊕ Fin S.code.rightVertices) :
      input.CompletionConnected (S.vertexLift v) (input.completionComponentAnchor i) :=
    (input.completionComponentParts_mem_iff_connected_anchor i _).mp (S.vertexLift_mem v)
  exact .trans _ _ _ (near a) (.symm _ _ (near b))

/-- Every original vertex belongs to exactly one returned selection. -/
theorem existsUnique_completionComponentSelection (input : PlaneInput)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    ∃! i : Fin input.completionComponentParts.length, v ∈ (input.completionComponentSelection i).vertices :=
  input.existsUnique_completionComponent v

end PlaneInput

end SymPlGH.TwoSorted
