module

public import SymPlGH.Statement.BinaryPlanarCSPDefs
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph
public import SymPlGH.Statement.PlaneGraphUnsubdivide
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse

/-!
# The graph under a planar unary/binary CSP instance

Unary occurrences are pendant leaves in the incidence graph. Restricting
to binary occurrences and suppressing their degree-two constraint vertices
produces a plane multigraph. The occurrence order remains available as an
edge label, and an occurrence with equal endpoints becomes a loop.
-/

@[expose] public section

namespace BinaryPlanarCSP.Statement

open PlanarCounting.Statement

/-- The constraint occurrences with two arguments. -/
abbrev BinaryOccurrence (code : RawCode) :=
  {c : Fin code.constraints.length //
    (code.constraints.get c).args.length = 2}

/-- The argument slot of a binary occurrence on a side. -/
def RawCode.binarySlot (code : RawCode)
    (c : BinaryOccurrence code) (side : Bool) :
    Fin (code.constraints.get c.1).args.length :=
  Fin.cast c.2.symm (finTwoEquiv.symm side)

/-- The variable of a binary occurrence on a side. -/
def RawCode.binaryEndpoint (code : RawCode)
    (c : BinaryOccurrence code) (side : Bool) :
    Fin code.variableCount :=
  (code.constraints.get c.1).args.get (code.binarySlot c side)

/-- The graph with an edge for each binary occurrence. -/
def RawCode.binaryGraph (code : RawCode) :
    MultiGraph (Fin code.variableCount) (BinaryOccurrence code) where
  src c := code.binaryEndpoint c false
  dst c := code.binaryEndpoint c true

private def binaryVertexInjection (code : RawCode) :
    (Fin code.variableCount ⊕ BinaryOccurrence code) →
      (Fin code.variableCount ⊕ Fin code.constraints.length) :=
  Sum.map id Subtype.val

private theorem binaryVertexInjection_injective (code : RawCode) :
    Function.Injective (binaryVertexInjection code) := by
  intro first second h
  cases first with
  | inl vertex =>
    cases second with
    | inl other => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr other => cases h
  | inr occurrence =>
    cases second with
    | inl other => cases h
    | inr other =>
      exact congrArg Sum.inr
        (Subtype.ext (Sum.inr.inj h))

private def binaryEdgeInjection (code : RawCode) :
    BinaryOccurrence code × Bool → IncidenceEdge code :=
  fun pair => ⟨pair.1.val, code.binarySlot pair.1 pair.2⟩

private theorem binaryEdgeInjection_injective (code : RawCode) :
    Function.Injective (binaryEdgeInjection code) := by
  intro first second h
  have hfirst : first.1 = second.1 :=
    Subtype.ext (congrArg Sigma.fst h)
  cases first with
  | mk occurrence side =>
    cases second with
    | mk other otherSide =>
      dsimp at hfirst
      subst other
      have hvalue :
          (code.binarySlot occurrence side).val =
            (code.binarySlot occurrence otherSide).val :=
        congrArg (fun entry : IncidenceEdge code => entry.2.val) h
      have hside : side = otherSide := by
        cases side <;> cases otherSide <;>
          simp [RawCode.binarySlot, finTwoEquiv] at hvalue ⊢
      exact congrArg (Prod.mk occurrence) hside

private def binaryHalfGraph (code : RawCode) :
    MultiGraph (Fin code.variableCount ⊕ BinaryOccurrence code)
      (BinaryOccurrence code × Bool) :=
  code.binaryGraph.subdivide.reorient (fun pair => pair.2)

private theorem binaryHalfGraph_src (code : RawCode)
    (pair : BinaryOccurrence code × Bool) :
    code.incidenceGraph.src (binaryEdgeInjection code pair) =
      binaryVertexInjection code ((binaryHalfGraph code).src pair) := by
  cases pair with
  | mk occurrence side =>
    cases side <;>
      simp [RawCode.incidenceGraph, binaryEdgeInjection,
        binaryVertexInjection, binaryHalfGraph, MultiGraph.reorient,
        MultiGraph.subdivide, RawCode.binaryGraph,
        RawCode.binaryEndpoint]

private theorem binaryHalfGraph_dst (code : RawCode)
    (pair : BinaryOccurrence code × Bool) :
    code.incidenceGraph.dst (binaryEdgeInjection code pair) =
      binaryVertexInjection code ((binaryHalfGraph code).dst pair) := by
  cases pair with
  | mk occurrence side =>
    cases side <;>
      simp [RawCode.incidenceGraph, binaryEdgeInjection,
        binaryVertexInjection, binaryHalfGraph, MultiGraph.reorient,
        MultiGraph.subdivide, RawCode.binaryGraph,
        RawCode.binaryEndpoint]

/-- The binary occurrences of a planar unary/binary CSP form a plane
multigraph. Unary leaves are omitted, and each binary constraint is
suppressed to one graph edge. -/
theorem RawCode.IsPlane.binaryGraph (code : RawCode)
    (hplane : code.IsPlane) : code.binaryGraph.IsPlane := by
  have hhalves : (binaryHalfGraph code).IsPlane :=
    MultiGraph.IsPlane.of_injectiveGraphMap hplane
      (binaryVertexInjection code) (binaryEdgeInjection code)
      (binaryVertexInjection_injective code)
      (binaryEdgeInjection_injective code)
      (binaryHalfGraph_src code) (binaryHalfGraph_dst code)
  have hsubdiv := MultiGraph.IsPlane.of_reorient
    (fun pair : BinaryOccurrence code × Bool => pair.2) hhalves
  exact hsubdiv.of_subdivide

end BinaryPlanarCSP.Statement
