module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSingletonProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPResponseSize

/-!
# The mixed Boolean Holant source as a fixed-language CSP

Each graph edge becomes one Boolean CSP variable, and each numbered
graph vertex becomes one constraint. The scope of a vertex lists its
incident edge IDs in the graph's actual port order. This includes
repeated edge IDs at loop ports and nullary isolated vertices.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem

/-- The fixed CSP language denoted by a mixed Holant roster. -/
def binaryMixedHolantLanguage
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2)) :
    WeightedLanguage E.K 2 where
  signatureCount := roster.length
  arity j := (roster.get j).arity
  signature j := (roster.get j).table

/-- The exact numeric edge-variable, vertex-constraint incidence code. -/
def binaryMixedHolantCSPCode
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    CSP.RawInstance := by
  classical
  let graph := input.val.1.val.toGraph (Classical.choose input.val.1.property)
  exact {
    variableCount := input.val.1.val.edges.length
    constraints := List.ofFn fun v : Fin input.val.1.val.vertices =>
      { label := (Classical.choose (input.property.2 v)).val
        scope := List.ofFn fun p : Fin (graph.degree v) =>
          (graphFactorEdgeAt graph v p).val }
  }

/-- The mixed Holant CSP has one variable per edge of the input graph. -/
@[simp] theorem binaryMixedHolantCSPCode_variableCount
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedHolantCSPCode E roster input).variableCount =
      input.val.1.val.edges.length := rfl

/-- The mixed Holant CSP has one constraint per vertex of the input graph. -/
@[simp] theorem binaryMixedHolantCSPCode_constraints_length
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedHolantCSPCode E roster input).constraints.length =
      input.val.1.val.vertices := by
  simp [binaryMixedHolantCSPCode]

end SymPlGH.GHStatement
