module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopIncidence
public import SymPlGH.Problem.Binary.BinaryMixedHolantSymmetricPorts

/-!
# The literal two-label trace roster

For the roster `[f, trace(f)]`, the physical selected subtype is
exactly the second label. Its local degree is the trace arity; every
other degree is the original arity. No source labels or isolates are
discarded.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

abbrev traceSelected {E : ExactFieldPresentation}
    {n : ℕ} {f : Statement.Signature E.K 2}
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f]) :=
  binaryMixedTraceSelectedPublic input.val.1 input.val.2 input.property.1

/-- The selected subtype is literally the label-one portion of the
complete source roster. -/
theorem binaryMixedTraceSelected_mem_iff_label
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (vertex : Fin input.val.1.val.vertices) :
    vertex ∈ traceSelected input ↔
      binaryMixedHolantLabel input.val vertex = 1 := by
  have inside : vertex.val < input.val.2.length := by
    rw [input.property.1]
    exact vertex.isLt
  simp [traceSelected, binaryMixedTraceSelectedPublic,
    binaryMixedHolantLabel, List.getElem?_eq_getElem inside]

/-- The chosen roster signature at a marked site is the literal
two-port trace, independently of witness proof choices. -/
theorem binaryMixedTraceSelected_signatureAt
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (vertex : Fin input.val.1.val.vertices)
    (marked : vertex ∈ traceSelected input) :
    binaryMixedHolantSignatureAt E [f, binaryRegularLoopTrace n f]
      input vertex = binaryRegularLoopTrace n f := by
  have chosen := (Classical.choose_spec (input.property.2 vertex)).1
  have markedLabel := (binaryMixedTraceSelected_mem_iff_label E n f input vertex).mp marked
  have indexValue : (Classical.choose (input.property.2 vertex)).val = 1 := by
    omega
  have index : Classical.choose (input.property.2 vertex) =
      (⟨1, by simp⟩ : Fin [f, binaryRegularLoopTrace n f].length) :=
    Fin.ext indexValue
  simp [binaryMixedHolantSignatureAt, index]

/-- An unmarked physical site uses the original `f` table. -/
theorem binaryMixedTraceUnselected_signatureAt
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (vertex : Fin input.val.1.val.vertices)
    (unmarked : vertex ∉ traceSelected input) :
    binaryMixedHolantSignatureAt E [f, binaryRegularLoopTrace n f]
      input vertex = f := by
  have chosen := (Classical.choose_spec (input.property.2 vertex)).1
  have notOne : binaryMixedHolantLabel input.val vertex ≠ 1 := by
    exact mt (binaryMixedTraceSelected_mem_iff_label E n f input vertex).mpr unmarked
  have indexValue : (Classical.choose (input.property.2 vertex)).val = 0 := by
    have bound := (Classical.choose (input.property.2 vertex)).isLt
    simp only [List.length_cons, List.length_nil] at bound
    omega
  have index : Classical.choose (input.property.2 vertex) =
      (⟨0, by simp⟩ : Fin [f, binaryRegularLoopTrace n f].length) :=
    Fin.ext indexValue
  simp [binaryMixedHolantSignatureAt, index]

/-- The trace-labelled sites have the trace arity. -/
theorem binaryMixedTraceSelected_degree
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (vertex : Fin input.val.1.val.vertices)
    (marked : vertex ∈ traceSelected input) :
    (input.val.1.val.toGraph (Classical.choose input.val.1.property)).degree vertex = n := by
  rw [binaryMixedHolantSignatureAt_arity E _ input vertex,
    binaryMixedTraceSelected_signatureAt E n f input vertex marked]
  rfl

/-- Adding the selected private loops makes the graph regular at the
original arity. -/
theorem binaryMixedTraceSelected_regular
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (arity : f.arity = n + 2)
    (vertex : Fin input.val.1.val.vertices) :
    (addSelectedRegularLoops
      (input.val.1.val.toGraph (Classical.choose input.val.1.property))
      (traceSelected input)).degree vertex = f.arity := by
  rw [addSelectedRegularLoops_degree]
  by_cases marked : vertex ∈ traceSelected input
  · simp [marked, binaryMixedTraceSelected_degree E n f input vertex marked, arity]
  · simp [marked, binaryMixedHolantSignatureAt_arity E _ input vertex,
      binaryMixedTraceUnselected_signatureAt E n f input vertex marked]

/-- Exact two-label value equals the abstract private-loop realization
of the original regular signature. -/
theorem binaryMixedTraceSelected_abstractValue
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
    (arity : f.arity = n + 2) (symmetric : IsBinarySymmetric f) :
    binaryMixedHolantValue E [f, binaryRegularLoopTrace n f] input =
    graphRegularBinarySignatureValue
      (addSelectedRegularLoops
        (input.val.1.val.toGraph (Classical.choose input.val.1.property))
        (traceSelected input)) f
      (binaryMixedTraceSelected_regular E n f input arity) := by
  have symmetricRoster : BinaryMixedHolantSymmetric E
      [f, binaryRegularLoopTrace n f] := by
    intro index
    fin_cases index
    · exact symmetric
    · exact binaryRegularLoopTrace_symmetric n f
  rw [binaryMixedHolantValue_eq_incidentCoordinates E _ symmetricRoster input]
  rw [addSelectedRegularLoops_value_eq_mixedTrace n _ (traceSelected input) f
    symmetric (binaryMixedTraceSelected_degree E n f input)
      (binaryMixedTraceSelected_regular E n f input arity)]
  apply Finset.sum_congr (by ext; simp)
  intro assignment _
  apply Finset.prod_congr rfl
  intro vertex _
  by_cases marked : vertex ∈ traceSelected input
  · simp [marked, binaryMixedTraceSelected_signatureAt E n f input vertex marked]
  · simp [marked, binaryMixedTraceUnselected_signatureAt E n f input vertex marked]

end SymPlGH.GHStatement
