module

public import SymPlGH.Evaluation.Parity.LoopPorts
public import SymPlGH.FiniteType.Powers
public import SymPlGH.Problem.Reverse.ReverseFaceOrderedTensor
public import PlanarHom.RootedSinglePendant

/-!
# Right leaves on a paid block query

See Lemma 16.7: at any left inner vertex the degree increases by one, at cost
`√q`, by adding a new right leaf. For a two-sorted plane input with two ordered left-shore ports, attach
`k a` pendant edges at every left vertex `a` (`leafGraph`). The pendants are
rooted single edges attached in the vertex sectors
(`OrderedPortDrawing.nonempty_attachFamily`), so the result keeps an ordered
boundary drawing with the same two ports (`leafGraph_drawing`); planarity is
used exactly there. The sorted tensor of the leaf graph at two row-shore marks
is a sorted marked tensor (`leafTensor_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.FiniteType unitInterval
open SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- The rooted single pendant with its root as the only port, drawn above the
axis (from `RootedGraph.singlePendantDrawing`, coordinates exchanged). -/
def pendantPortDrawing : OrderedBoundaryDrawing (rootedPortGraph RootedGraph.singlePendant) := by
  let D := RootedGraph.singlePendantDrawing.transport (rootedPortEquiv RootedGraph.singlePendant)
  refine ⟨{
    point := fun v => (D.point v).swap
    point_injective := fun _ _ h => D.point_injective (congrArg Prod.swap h)
    curve := fun e => ⟨fun t => (D.curve e t).swap, continuous_swap.comp (D.curve e).continuous⟩
    curve_zero := fun e => congrArg Prod.swap (D.curve_zero e)
    curve_one := fun e => congrArg Prod.swap (D.curve_one e)
    interior_injective := fun e f s t hs ht h => D.interior_injective e f s t hs ht (congrArg Prod.swap h)
    interior_avoids := fun e t ht v h => D.interior_avoids e t ht v (congrArg Prod.swap h)
  }, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro p q h
    rw [Subsingleton.elim p q] at h
    exact (lt_irrefl q h).elim
  · intro v
    change (0 : ℝ) < 1
    exact one_pos
  · intro e t inside
    change (0 : ℝ) < t
    exact inside.1

variable (query : PlaneInput) (ports : Fin 2 ↪ Fin query.val.leftVertices)
  (k : Fin query.val.leftVertices → ℕ)

/-- The plane graph of the query. -/
abbrev queryGraph : PlanarHom.MultiGraph (ShoreVertices query.val) (Fin query.val.edges.length) :=
  PlanarCounting.Statement.toPlanarHomGraph (query.val.toGraph (Classical.choose query.property))

/-- The leaf sites: `k a` pendants at the left vertex `a`. -/
abbrev LeafSite := Σ a : Fin query.val.leftVertices, Fin (k a)

/-- The query with `k a` right leaves at every left vertex `a`. -/
abbrev leafGraph := (queryGraph query).attachFamily (fun s : LeafSite query k => Sum.inl s.1)
  (fun _ => RootedGraph.singlePendant)

/-- The two ports of the leaf graph. -/
abbrev leafPorts : Fin 2 ↪ ShoreVertices query.val ⊕ Σ _ : LeafSite query k, Fin 1 :=
  OrderedPortDrawing.renamedPorts (ports.trans Function.Embedding.inl) Sum.inl Sum.inl_injective

/-- **The leaf graph keeps an ordered boundary drawing.** -/
theorem leafGraph_drawing (ordered : query.HasOrderedBoundary (ports.trans Function.Embedding.inl)) :
    Nonempty (OrderedBoundaryDrawing (reindexOrderedPorts (leafGraph query k) (leafPorts query ports k))) := by
  obtain ⟨d, nonnegative, inside, axis, order⟩ := ordered
  let D1 : OrderedPortDrawing (queryGraph query) (ports.trans Function.Embedding.inl) :=
    ⟨d, nonnegative, inside, axis, order⟩
  obtain ⟨D2⟩ := D1.nonempty_attachFamily (fun s : LeafSite query k => Sum.inl s.1)
    (fun _ => RootedGraph.singlePendant) (fun _ => ⟨pendantPortDrawing⟩)
  exact ⟨OrderedBoundaryDrawing.ofPorts D2.drawing _ D2.nonnegative D2.curves D2.axis D2.order⟩

/-- The sorts of the leaf graph: left vertices on the row shore, right
vertices and leaves on the column shore. -/
def leafSort : ShoreVertices query.val ⊕ (Σ _ : LeafSite query k, Fin 1) → Fin 2 :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 1)

/-- The sorted tensor of the leaf graph at its two ports. -/
def leafTensor {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K) :
    (Fin 2 → L ⊕ R) → K :=
  typedBoundaryGraphValue (reindexOrderedPorts (leafGraph query k) (leafPorts query ports k))
    (fun _ => doubleTable B) shoreOf (Sum.elim (fun _ => 0) (fun v => leafSort query k v.val))

/-- The leaf tensor of an ordered block query lies in the block family. -/
theorem leafTensor_mem {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)
    (ordered : query.HasOrderedBoundary (ports.trans Function.Embedding.inl)) :
    leafTensor query ports k B ∈ rowTensors B 2 :=
  ⟨_, _, inferInstance, inferInstance, _, leafGraph_drawing query ports k ordered, _, rfl⟩

end SymPlGH.Evaluation.Parity
