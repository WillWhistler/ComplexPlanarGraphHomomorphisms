module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedComponents
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphWalkConnectivity
public import PlanarHom.ListDecompositionMachines

/-!
# Component anchors in the original shore numbering

The component machine partitions the original vertex numbers. Each
nonempty part supplies its first vertex as an anchor for a coupon
attachment. The selected anchors preserve the order of the returned
parts and include singleton isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian (EndpointStep)

namespace PlaneInput

/-- The component parts expressed in the original consecutive shore numbering. -/
def completionComponentParts (input : PlaneInput) : List (List ℕ) :=
  PlanarHom.GraphComponentCode.parts input.markedMixedCode

/-- One original vertex number for each nonempty component part. -/
def completionAnchorNumbers (input : PlaneInput) : List ℕ :=
  input.completionComponentParts.map (fun part => part.headD 0)

/-- There is one anchor per component. -/
@[simp] theorem completionAnchorNumbers_length (input : PlaneInput) :
    input.completionAnchorNumbers.length = input.completionComponentParts.length :=
  List.length_map _

/-- Left vertices begin at zero and right vertices begin at the left
shore size in the exact mixed word supplied to the component machine. -/
def completionVertexNumber (input : PlaneInput) :
    (Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) ≃
      Fin input.markedMixedCode.vertices :=
  finSumFinEquiv

/-- A left vertex keeps its number in the completion. -/
@[simp] theorem completionVertexNumber_left (input : PlaneInput)
    (u : Fin input.val.leftVertices) :
    (input.completionVertexNumber (.inl u)).val = u.val := by
  change (finSumFinEquiv (n := input.val.rightVertices) (.inl u)).val = u.val
  rw [finSumFinEquiv_apply_left]
  rfl

/-- A right vertex is numbered after the left vertices in the completion. -/
@[simp] theorem completionVertexNumber_right (input : PlaneInput)
    (v : Fin input.val.rightVertices) :
    (input.completionVertexNumber (.inr v)).val = input.val.leftVertices + v.val := by
  change (finSumFinEquiv (m := input.val.leftVertices) (.inr v)).val = _
  rw [finSumFinEquiv_apply_right]
  rfl

theorem completionAnchorNumber_mem_part (input : PlaneInput)
    (i : Fin input.completionComponentParts.length) :
    (input.completionComponentParts.get i).headD 0 ∈ input.completionComponentParts.get i := by
  have h : input.completionComponentParts.get i ≠ [] :=
    PlanarHom.GraphComponentCode.parts_nonempty input.markedMixedCode
      _ (List.get_mem input.completionComponentParts i)
  cases hp : input.completionComponentParts.get i with
  | nil => exact (h hp).elim
  | cons v vs => simp

/-- The printed anchors can be read as vertices of the original graph. -/
def completionComponentAnchor (input : PlaneInput) (i : Fin input.completionComponentParts.length) :
    Fin input.val.leftVertices ⊕ Fin input.val.rightVertices :=
  input.completionVertexNumber.symm
    ⟨(input.completionComponentParts.get i).headD 0,
      PlanarHom.GraphComponentCode.part_vertex_lt input.markedMixedCode
        _ (List.get_mem _ _) _ (input.completionAnchorNumber_mem_part i)⟩

/-- Each component anchor has its anchor number. -/
@[simp] theorem completionComponentAnchor_number (input : PlaneInput)
    (i : Fin input.completionComponentParts.length) :
    (input.completionVertexNumber (input.completionComponentAnchor i)).val =
      input.completionAnchorNumbers.get (Fin.cast input.completionAnchorNumbers_length.symm i) := by
  rw [completionComponentAnchor, Equiv.apply_symm_apply]
  simp only [completionAnchorNumbers, List.get_eq_getElem, List.getElem_map]
  rfl

private theorem completionComponentParts_get_injective (input : PlaneInput) :
    Function.Injective input.completionComponentParts.get :=
  (PlanarHom.GraphComponentCode.parts_nodup input.markedMixedCode).injective_get

/-- Each original vertex has one component index in the returned part
list. This also applies to an isolated vertex. -/
theorem existsUnique_completionComponent (input : PlaneInput)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    ∃! i : Fin input.completionComponentParts.length,
      (input.completionVertexNumber v).val ∈ input.completionComponentParts.get i := by
  let n := input.completionVertexNumber v
  obtain ⟨part, hpart, hv⟩ :=
    PlanarHom.GraphComponentCode.vertex_mem_part input.markedMixedCode n.val n.isLt
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hpart
  have hi' : input.completionComponentParts.get i = part := hi
  have hv' : n.val ∈ input.completionComponentParts.get i := hi'.symm ▸ hv
  refine ⟨i, hv', ?_⟩
  intro j hj
  apply input.completionComponentParts_get_injective
  exact PlanarHom.GraphComponentCode.part_eq_of_common input.markedMixedCode
    _ _ (List.get_mem _ _) (List.get_mem _ _) n.val hj hv'

/-- Connectivity generated by the original labelled edge occurrences. -/
def CompletionConnected (input : PlaneInput)
    (u v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) : Prop :=
  let G := input.val.toGraph (Classical.choose input.property)
  Relation.EqvGen (EndpointStep G.src G.dst) u v

private theorem mem_anchorSourceEdge (input : PlaneInput) (edge : PlanarHom.GraphComponentCode.Edge) :
    let G := input.val.toGraph (Classical.choose input.property)
    edge ∈ input.markedMixedCode.edges ↔
      ∃ e : Fin input.val.edges.length, edge =
        ((input.completionVertexNumber (G.src e)).val,
          ((input.completionVertexNumber (G.dst e)).val, 0)) := by
  dsimp only
  rw [← congrArg MixedCode.edges input.numericMarkedCode_eq_markedMixedCode]
  simp only [GraphCode.numericMarkedCode, GraphCode.toOrdinaryCode, List.map_map,
    List.mem_map, Function.comp_apply, GraphCode.toGraph,
    completionVertexNumber_left, completionVertexNumber_right]
  constructor
  · rintro ⟨ends, hends, rfl⟩
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp hends
    exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨input.val.edges.get e, List.get_mem _ _, rfl⟩

/-- Reachability in the computed numeric partition agrees with the
endpoint relation on the literal two-sorted graph. -/
theorem completionConnected_iff_numberedReach (input : PlaneInput)
    (u v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    input.CompletionConnected u v ↔ PlanarHom.GraphComponentCode.Reach
      input.markedMixedCode.edges
      (input.completionVertexNumber u).val (input.completionVertexNumber v).val := by
  let G := input.val.toGraph (Classical.choose input.property)
  let N := input.completionVertexNumber
  change Relation.EqvGen (EndpointStep G.src G.dst) u v ↔
    PlanarHom.GraphComponentCode.Reach input.markedMixedCode.edges (N u).val (N v).val
  constructor
  · intro h
    induction h with
    | rel u v h =>
      obtain ⟨e, rfl, rfl⟩ := h
      let edge := ((N (G.src e)).val, ((N (G.dst e)).val, 0))
      exact PlanarHom.GraphComponentCode.edge_reach input.markedMixedCode.edges edge
        ((input.mem_anchorSourceEdge edge).mpr ⟨e, rfl⟩)
    | refl u => exact .refl
    | symm u v _ ih => exact PlanarHom.GraphComponentCode.reach_symm _ ih
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    let support := PlanarHom.GraphComponentCode.support input.markedMixedCode
    have hs : support.Reachable (N u) (N v) :=
      (PlanarHom.GraphComponentCode.support_reachable_iff input.markedMixedCode
        input.markedMixedCode_valid (N u) (N v)).mpr h
    have occurrence {a b : Fin input.markedMixedCode.vertices}
        (e : Fin input.val.edges.length) (ha : (N (G.src e)).val = a.val)
        (hb : (N (G.dst e)).val = b.val) :
        Relation.EqvGen (EndpointStep G.src G.dst) (N.symm a) (N.symm b) := by
      refine .rel _ _ ⟨e, ?_, ?_⟩
      · exact N.symm_apply_eq.mpr (Fin.ext ha.symm) |>.symm
      · exact N.symm_apply_eq.mpr (Fin.ext hb.symm) |>.symm
    have ofAdjacent {a b : Fin input.markedMixedCode.vertices} (h : support.Adj a b) :
        Relation.EqvGen (EndpointStep G.src G.dst) (N.symm a) (N.symm b) := by
      obtain ⟨_, edge, hedge, hdir⟩ := h
      obtain ⟨e, rfl⟩ := (input.mem_anchorSourceEdge edge).mp hedge
      rcases hdir with h | h
      · exact occurrence e h.1 h.2
      · exact (occurrence e h.1 h.2).symm
    have hlift :
        ∀ {a b : Fin input.markedMixedCode.vertices}, Relation.ReflTransGen support.Adj a b →
          Relation.EqvGen (EndpointStep G.src G.dst) (N.symm a) (N.symm b) := by
      intro a b h
      induction h with
      | refl => exact .refl _
      | tail _ hstep ih => exact .trans _ _ _ ih (ofAdjacent hstep)
    simpa only [Equiv.symm_apply_apply] using
      hlift ((SimpleGraph.reachable_iff_reflTransGen (N u) (N v)).mp hs)

/-- Each indexed part contains exactly the original vertices reachable
from its printed anchor. -/
theorem completionComponentParts_mem_iff_connected_anchor (input : PlaneInput)
    (i : Fin input.completionComponentParts.length)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    (input.completionVertexNumber v).val ∈ input.completionComponentParts.get i ↔
      input.CompletionConnected v (input.completionComponentAnchor i) := by
  rw [input.completionConnected_iff_numberedReach]
  let part := input.completionComponentParts.get i
  have hpart : part ∈ PlanarHom.GraphComponentCode.parts input.markedMixedCode :=
    List.get_mem input.completionComponentParts i
  have hanchor :
      (input.completionVertexNumber (input.completionComponentAnchor i)).val ∈ part := by
    rw [completionComponentAnchor, Equiv.apply_symm_apply]
    exact input.completionAnchorNumber_mem_part i
  constructor
  · intro hv
    exact PlanarHom.GraphComponentCode.together_reach input.markedMixedCode
      ⟨part, hpart, hv, hanchor⟩
  · intro hv
    exact PlanarHom.GraphComponentCode.part_reach_closed input.markedMixedCode
      input.markedMixedCode_valid part hpart hanchor
      (PlanarHom.GraphComponentCode.reach_symm _ hv)

/-- The printed list supplies one anchor per component for the actual
two-sorted graph, including components with no edge occurrences. -/
theorem existsUnique_completionAnchor (input : PlaneInput)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    ∃! i : Fin input.completionComponentParts.length,
      input.CompletionConnected v (input.completionComponentAnchor i) := by
  simpa only [← input.completionComponentParts_mem_iff_connected_anchor] using
    input.existsUnique_completionComponent v

private theorem completionComponentAnchor_get_number (input : PlaneInput)
    (i : Fin input.completionAnchorNumbers.length) :
    (input.completionVertexNumber
      (input.completionComponentAnchor (Fin.cast input.completionAnchorNumbers_length i))).val =
        input.completionAnchorNumbers.get i := by
  rw [input.completionComponentAnchor_number]
  rfl

/-- Every printed natural is in the original numbered vertex range. -/
theorem completionAnchorNumbers_get_lt (input : PlaneInput)
    (i : Fin input.completionAnchorNumbers.length) :
    input.completionAnchorNumbers.get i < input.val.leftVertices + input.val.rightVertices := by
  rw [← input.completionComponentAnchor_get_number i]
  exact (input.completionVertexNumber
    (input.completionComponentAnchor (Fin.cast input.completionAnchorNumbers_length i))).isLt

/-- Decoding a raw printed anchor gives exactly the typed anchor of its part. -/
theorem completionAnchorNumbers_readback (input : PlaneInput)
    (i : Fin input.completionAnchorNumbers.length) :
    finSumFinEquiv.symm ⟨input.completionAnchorNumbers.get i,
      input.completionAnchorNumbers_get_lt i⟩ =
        input.completionComponentAnchor (Fin.cast input.completionAnchorNumbers_length i) := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (input.completionComponentAnchor_get_number i).symm

/-- Each original vertex reaches the decoded anchor at exactly one
printed position. The graph and the vertex numbering are those of the
public two-sorted input. -/
theorem existsUnique_completionAnchorNumbers (input : PlaneInput)
    (v : Fin input.val.leftVertices ⊕ Fin input.val.rightVertices) :
    let G := input.val.toGraph (Classical.choose input.property)
    ∃! i : Fin input.completionAnchorNumbers.length,
      Relation.EqvGen (EndpointStep G.src G.dst) v
        (finSumFinEquiv.symm ⟨input.completionAnchorNumbers.get i,
          input.completionAnchorNumbers_get_lt i⟩) := by
  change ∃! i : Fin input.completionAnchorNumbers.length, input.CompletionConnected v
    (finSumFinEquiv.symm ⟨input.completionAnchorNumbers.get i, input.completionAnchorNumbers_get_lt i⟩)
  obtain ⟨j, hj, hu⟩ := input.existsUnique_completionAnchor v
  refine ⟨Fin.cast input.completionAnchorNumbers_length.symm j, ?_, ?_⟩
  · dsimp only
    rw [input.completionAnchorNumbers_readback]
    exact hj
  · intro k hk
    rw [input.completionAnchorNumbers_readback] at hk
    have h := congrArg (fun i : Fin input.completionComponentParts.length => i.val) (hu _ hk)
    exact Fin.ext h

/-- Print the original number of one anchor per connected component. The
unary shore headers pay for the vertex partitions and their anchors. -/
def completionAnchorNumbersProgram :
    Program PlaneInput (List ℕ) publicInputBits
      (SymPlGH.listBitEncoding SymPlGH.natBitEncoding) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneInput (id : PlaneInput → PlaneInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective⟩
  have hraw := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit PlaneInput.public_to_markedMixed_polytime
  change FP (BitEncoding.ofLocal publicInputBits) MixedCode.encoding
      (PlaneInput.markedMixedCode ∘ id) at hraw
  have hparts := hraw.comp PlanarHom.GraphComponentMachines.fp_parts
  have hheads := PlanarHom.ListMapMachines.fp_map
    BitEncoding.nat.list BitEncoding.nat (fun part => part.headD 0)
    (PlanarHom.ListDecompositionMachines.fp_headD BitEncoding.nat 0)
  have hsource := (hparts.comp hheads).comp
    (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      publicInputBits (SymPlGH.listBitEncoding SymPlGH.natBitEncoding)
      completionAnchorNumbers := hsource
  exact Program.ofPolytime _ _ completionAnchorNumbers hpoly

/-- Running `completionAnchorNumbersProgram` on `input` returns `input.completionAnchorNumbers`. -/
@[simp] theorem completionAnchorNumbersProgram_run (input : PlaneInput) :
    completionAnchorNumbersProgram.run input = input.completionAnchorNumbers :=
  rfl

end PlaneInput

end SymPlGH.TwoSorted
