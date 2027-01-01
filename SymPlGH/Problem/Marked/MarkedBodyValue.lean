module

public import SymPlGH.Problem.Marked.MarkedBodyWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceValues
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import PlanarHom.GraphComponentSemantics

/-!
# Exact value readback for a marked two-shore body

Grouping unary occurrences by their incident vertex preserves the
product. Reserved tags restrict each assignment to its original shore.
Reorienting cross edges in the symmetric block then gives the official
rectangular sum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedBodyCode

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph (IncidenceEquiv)
open PlanarHom.FixedRealRootRestrictions.Bipartite (domains)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag nativeColourTag_eq_iff)
open scoped BigOperators Classical Matrix

variable {l r : ℕ}

private abbrev fields (P : Presentation l r) := P.leftFields.length + P.rightFields.length

private def ordinaryMark (P : Presentation l r) (n : ℕ) (x : Fin (l+r)) : P.field.K :=
  if h : n < fields P then P.fieldUnary ⟨n,h⟩ x else 1

private def ordinaryWeight (P : Presentation l r) (g : MixedCode) (v : ℕ) (x : Fin (l+r)) :
    P.field.K :=
  ((labelsAt (fields P) g v).map (fun n => ordinaryMark P n x)).prod

private abbrev side {P : Presentation l r} (input : MarkedBodyCode P) :
    Fin input.val.vertices → Bool :=
  fun v => numericSide (fields P) input.val v.val

private def occurrence {P : Presentation l r} (input : MarkedBodyCode P) :
    ShoreOccurrenceGraph (Fin input.val.vertices) (Fin input.ordinaryInput.val.edges.length) where
  graph := toPlanarHomGraph (orientedGraph input.ordinaryInput (side input))
  side := side input
  sourceLeft := orientedGraph_src_false input.ordinaryInput (side input) input.ordinaryInput_proper
  targetRight := orientedGraph_dst_true input.ordinaryInput (side input) input.ordinaryInput_proper

private def numberedIncidence {P : Presentation l r} (input : MarkedBodyCode P) :
    IncidenceEquiv (occurrence input).graph
      (toPlanarHomGraph (input.numbered.val.toGraph (Classical.choose input.numbered.property))) where
  vertex := input.oldVertex.symm
  edge := numberedEdgeEquiv input.ordinaryInput (side input)
  src_eq := by
    intro e
    change ((numberedCode input.ordinaryInput (side input)).toGraph
      (numberedCode_valid input.ordinaryInput (side input) input.ordinaryInput_proper)).src
        (numberedEdgeEquiv input.ordinaryInput (side input) e) = _
    rw [numberedCode_graph input.ordinaryInput (side input) input.ordinaryInput_proper]
    simp [PlanarCounting.Statement.MultiGraph.relabel, occurrence, toPlanarHomGraph, oldVertex]
    rfl
  dst_eq := by
    intro e
    change ((numberedCode input.ordinaryInput (side input)).toGraph
      (numberedCode_valid input.ordinaryInput (side input) input.ordinaryInput_proper)).dst
        (numberedEdgeEquiv input.ordinaryInput (side input) e) = _
    rw [numberedCode_graph input.ordinaryInput (side input) input.ordinaryInput_proper]
    simp [PlanarCounting.Statement.MultiGraph.relabel, occurrence, toPlanarHomGraph, oldVertex]
    rfl

end SymPlGH.TwoSorted.MarkedBodyCode
