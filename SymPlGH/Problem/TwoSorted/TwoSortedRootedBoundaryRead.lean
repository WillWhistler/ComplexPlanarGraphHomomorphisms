module

public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead
public import PlanarHom.RootedAttachmentTransport

/-!
# Rooted occurrence form of a one-port residue gadget

The port becomes the identified root. All other sites retain their
degrees and field rows. Reading a correctly typed root colour
gives the same pinned tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv boundaryVertexDegree)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {side : Bool} (U : ResidueBoundaryGadget R (fun _ : Fin 1 => side))

/-- The private vertices of a one-port gadget: all vertices but the port. -/
abbrev OneRootPrivate := {v : ShoreVertices U.input.graph.val // v ≠ U.ports 0}

/-- A one-port gadget as a rooted graph at its port. -/
def oneRootGraph : RootedGraph U.OneRootPrivate (Fin U.input.graph.val.edges.length) :=
  (toPlanarHomGraph (U.input.graph.val.toGraph (Classical.choose U.input.graph.property))).atRoot (U.ports 0)

/-- The graph of a one-port gadget is isomorphic to its rooted form. -/
def oneRootIncidence :
    IncidenceEquiv (toPlanarHomGraph (U.input.graph.val.toGraph (Classical.choose U.input.graph.property)))
      U.oneRootGraph :=
  (toPlanarHomGraph (U.input.graph.val.toGraph (Classical.choose U.input.graph.property))).reindexEquiv
    (rootEquiv (U.ports 0)) (Equiv.refl _)

/-- Private vertices of the one-root gadget are not ports. -/
theorem oneRootPrivate_offBoundary (v : U.OneRootPrivate) : v.val ∉ Set.range U.ports := by
  rintro ⟨i,eq⟩
  have root : i = 0 := Subsingleton.elim _ _
  subst i
  exact v.property eq.symm

/-- The same half-plane drawing, now with the literal root port. -/
theorem oneRootGraph_ordered : Nonempty (OrderedBoundaryDrawing (rootedPortGraph U.oneRootGraph)) := by
  obtain ⟨drawing,nonnegative,curves,axis,order⟩ := U.ordered
  let ports : OrderedPortDrawing
      (toPlanarHomGraph (U.input.graph.val.toGraph (Classical.choose U.input.graph.property))) U.ports :=
    ⟨drawing,nonnegative,curves,axis,order⟩
  let rename := U.oneRootIncidence.trans (rootedPortEquiv U.oneRootGraph)
  let placed := ports.transport rename
  have exactPort (i : Fin 1) : rename.vertex (U.ports i) = .inl i := by
    have unique : i = 0 := Subsingleton.elim _ _
    subst i
    change (rootedPortEquiv U.oneRootGraph).vertex (rootEquiv (U.ports 0) (U.ports 0)) = _
    rw [rootEquiv_root]
    rfl
  exact ⟨OrderedBoundaryDrawing.ofNonnegative placed.drawing placed.nonnegative placed.curves
    (fun i => exactPort i ▸ placed.axis i)
    (fun i j lt => by simpa only [OrderedPortDrawing.renamedPorts_apply,exactPort] using placed.order lt)⟩

/-- Every edge occurrence in this rooted graph has the original
incidence degree at each endpoint. -/
theorem oneRootGraph_degree (v : PUnit ⊕ U.OneRootPrivate) :
    U.oneRootGraph.degree v =
      boundaryVertexDegree U.input.graph.val (U.oneRootIncidence.vertex.symm v) := by
  let raw := U.input.graph.val
  let valid := Classical.choose U.input.graph.property
  let a := U.oneRootIncidence.vertex.symm v
  have read := U.oneRootIncidence.degree_eq a
  rw [Equiv.apply_symm_apply] at read
  refine read.trans ?_
  change (toPlanarHomGraph (raw.toGraph valid)).degree a = boundaryVertexDegree raw a
  cases a with
  | inl x => exact (raw.leftDegree_eq_multigraphDegree valid x).symm
  | inr y => exact (raw.rightDegree_eq_multigraphDegree valid y).symm

/-- The original field-weight function in the combined colours. -/
def oneRootWeight (v : ShoreVertices U.input.graph.val) (x : Fin (l+r)) : P.field.K :=
  mergeShoreWeights
    (fun a => gradedProductTable P.leftFields (U.input.leftMarks a))
    (fun b => gradedProductTable P.rightFields (U.input.rightMarks b)) v x

/-- The weight of a private vertex of a one-port gadget, supported on its shore. -/
def oneRootPrivateWeight (v : U.OneRootPrivate) : Fin (l+r) → P.field.K :=
  sideSupportedWeight (shoreSide v.val) (U.oneRootWeight v.val)

set_option backward.isDefEq.respectTransparency false in
/-- An unmarked root supplies no scalar at a colour on its shore. -/
theorem oneRootWeight_eq_one_at_root (bare : U.UnmarkedTerminals)
    (x : Fin l ⊕ Fin r) (typed : shoreSide x = side) :
    sideSupportedWeight (shoreSide (U.ports 0)) (U.oneRootWeight (U.ports 0)) (finSumFinEquiv x) = 1 := by
  have tag := congrArg boolShoreTag (typed.trans (U.typed 0).symm)
  unfold sideSupportedWeight
  rw [nativeColourTag_finSumFinEquiv,ite_eq_left tag]
  have matchSide := typed.trans (U.typed 0).symm
  rcases hv : U.ports 0 with a | b <;> rcases x with i | j
  · have empty := bare.1 a ⟨0,hv⟩
    rw [oneRootWeight,mergeShoreWeights_left,empty]
    rfl
  · simp [hv,shoreSide] at matchSide
  · simp [hv,shoreSide] at matchSide
  · have empty := bare.2 b ⟨0,hv⟩
    rw [oneRootWeight,mergeShoreWeights_right,empty]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unmarked unary tensor is the rooted weighted sum over
all private occurrences with the same fixed root colour. -/
theorem oneRootedWeightedValue_eq_tensor (bare : U.UnmarkedTerminals)
    (x : Fin l ⊕ Fin r) (typed : shoreSide x = side) :
    rootedWeightedValue U.oneRootGraph (symmetricBlock P.block) U.oneRootPrivateWeight
      (finSumFinEquiv x) = U.tensor (fun _ => x) := by
  let atNewRoot := sideSupportedWeight (shoreSide (U.ports 0)) (U.oneRootWeight (U.ports 0))
  let original (v : ShoreVertices U.input.graph.val) := sideSupportedWeight (shoreSide v) (U.oneRootWeight v)
  have mapped : original ∘ U.oneRootIncidence.vertex.symm =
      Sum.elim (fun _ => atNewRoot) U.oneRootPrivateWeight := by
    funext v
    cases v <;> rfl
  have ports : U.oneRootIncidence.vertex ∘ U.ports = fun _ : Fin 1 => .inl PUnit.unit := by
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    exact rootEquiv_root (U.ports 0)
  have partition := weightedPinnedGraphValue_reindex U.oneRootIncidence (symmetricBlock P.block)
    original U.ports (fun _ => finSumFinEquiv x)
  rw [mapped,ports,weightedPinnedGraphValue_atRoot] at partition
  have rootOne : atNewRoot (finSumFinEquiv x) = 1 := U.oneRootWeight_eq_one_at_root bare x typed
  rw [rootOne,one_mul] at partition
  exact partition.symm.trans (U.occurrenceSum_eq_tensor (fun _ => x))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
