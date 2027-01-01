module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopRoster
public import PlanarHom.PlanarStretchDegree

/-!
# Exact public value for the two-label trace roster

The graph printer appends one loop at each second-label site. Its
incidence equivalence and the selected-loop contraction identify the
mixed `[f, trace(f)]` value with a regular one-label `f` value on a
public planar graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

/-- Symmetric regular Holant values transport across an exact
incidence equivalence, including loop ends and isolated vertices. -/
theorem binaryMixedTraceRegularValue_transport
    {K V Edge W F : Type} [Field K] [Fintype V] [Fintype Edge]
    [Fintype W] [Fintype F]
    {G : MultiGraph V Edge} {H : MultiGraph W F}
    (incidence : PlanarHom.MultiGraph.IncidenceEquiv
      (toPlanarHomGraph G) (toPlanarHomGraph H))
    (f : Statement.Signature K 2) (symmetric : IsBinarySymmetric f)
    (regular : ∀ v, G.degree v = f.arity)
    (regular' : ∀ v, H.degree v = f.arity) :
    graphRegularBinarySignatureValue G f regular =
      graphRegularBinarySignatureValue H f regular' := by
  rw [regularSignatureValue_eq_coordinates G f regular symmetric,
    regularSignatureValue_eq_coordinates H f regular' symmetric]
  let assignments := incidence.edge.arrowCongr (Equiv.refl (Fin 2))
  apply Fintype.sum_equiv assignments
  intro assignment
  apply Finset.prod_equiv incidence.vertex
    (fun v => iff_of_true (Finset.mem_univ v) (Finset.mem_univ (incidence.vertex v)))
  intro v _
  congr 1
  let ports : GraphVertexPort G v ≃ GraphVertexPort H (incidence.vertex v) :=
    Equiv.subtypeEquiv (Equiv.sumCongr incidence.edge incidence.edge) (by
      rintro (e | e)
      · change G.src e = v ↔ H.src (incidence.edge e) = incidence.vertex v
        rw [show H.src (incidence.edge e) = incidence.vertex (G.src e)
          from incidence.src_eq e]
        exact incidence.vertex.injective.eq_iff.symm
      · change G.dst e = v ↔ H.dst (incidence.edge e) = incidence.vertex v
        rw [show H.dst (incidence.edge e) = incidence.vertex (G.dst e)
          from incidence.dst_eq e]
        exact incidence.vertex.injective.eq_iff.symm)
  unfold binaryMixedHolantIncidentOneCount
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv ports ?_
  rintro ⟨(e | e), hv⟩ <;>
    change assignment e = 1 ↔ assignments assignment (incidence.edge e) = 1 <;>
    simp [assignments, Equiv.arrowCongr]

/-- The paid loop graph is regular of the original arity. -/
theorem binaryMixedTraceSelected_publicRegular
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (arity : f.arity = n + 2) :
    PublicRegular f.arity
      (appendSelectedMixedTraceLoops input.val.1 input.val.2 input.property.1) := by
  intro vertex
  have same := (binaryMixedTraceSelectedLoopIncidence
    input.val.1 input.val.2 input.property.1).degree_eq vertex
  change
    ((appendSelectedMixedTraceLoops input.val.1 input.val.2 input.property.1).val.toGraph
      (Classical.choose (appendSelectedMixedTraceLoops
        input.val.1 input.val.2 input.property.1).property)).degree vertex =
      (addSelectedRegularLoops
        (input.val.1.val.toGraph (Classical.choose input.val.1.property))
        (binaryMixedTraceSelectedPublic input.val.1 input.val.2 input.property.1)).degree vertex at same
  exact same.trans (binaryMixedTraceSelected_regular E n f input arity vertex)

/-- Proof-erased public regular graph after paid selected-loop insertion. -/
def binaryMixedTraceSelectedPublicInput
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (arity : f.arity = n + 2) :
    RegularPlaneGraphInput f.arity :=
  ⟨appendSelectedMixedTraceLoops input.val.1 input.val.2 input.property.1,
    binaryMixedTraceSelected_publicRegular E n f input arity⟩

/-- Exact original-field value equality for the literal two-label
source, before packaging the graph writer as a `Program`. -/
theorem binaryMixedTraceSelected_publicValue
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (arity : f.arity = n + 2) (symmetric : IsBinarySymmetric f) :
    binaryMixedHolantValue E [f, binaryRegularLoopTrace n f] input =
      regularBinarySignatureValue E f
        (binaryMixedTraceSelectedPublicInput E n f input arity) := by
  let source := input.val.1.val.toGraph (Classical.choose input.val.1.property)
  let selected := binaryMixedTraceSelectedPublic input.val.1 input.val.2 input.property.1
  let target := (appendSelectedMixedTraceLoops input.val.1 input.val.2 input.property.1).val.toGraph
    (Classical.choose (appendSelectedMixedTraceLoops
      input.val.1 input.val.2 input.property.1).property)
  let incidence := binaryMixedTraceSelectedLoopIncidence
    input.val.1 input.val.2 input.property.1
  calc
    _ = graphRegularBinarySignatureValue
          (addSelectedRegularLoops source selected) f
          (binaryMixedTraceSelected_regular E n f input arity) :=
        binaryMixedTraceSelected_abstractValue E n f input arity symmetric
    _ = graphRegularBinarySignatureValue target f
          (binaryMixedTraceSelected_publicRegular E n f input arity) :=
        binaryMixedTraceRegularValue_transport incidence f symmetric
          (binaryMixedTraceSelected_regular E n f input arity)
          (binaryMixedTraceSelected_publicRegular E n f input arity)
    _ = _ := rfl

end SymPlGH.GHStatement
