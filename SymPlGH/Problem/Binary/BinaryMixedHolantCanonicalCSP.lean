module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalScope

/-!
# Canonical numeric CSP for a symmetric mixed Boolean Holant source

The public graph edge list determines each local scope in source-end
order followed by target-end order. The table labels remain the literal
input label word. This numeric instance is independent of the
noncomputable semantic port enumeration.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem.CSP
open scoped Classical

/-- The canonical numeric CSP of a mixed Holant input. -/
def binaryMixedCanonicalCSPCode
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) : RawInstance where
  variableCount := input.val.1.val.edges.length
  constraints := List.ofFn fun vertex : Fin input.val.1.val.vertices =>
    { label := binaryMixedHolantLabel input.val vertex
      scope := (binaryMixedCanonicalScope input.val.1.val vertex.val).map Fin.val }

/-- The canonical CSP code has one variable per edge. -/
@[simp] theorem binaryMixedCanonicalCSPCode_variableCount
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedCanonicalCSPCode E roster input).variableCount =
      input.val.1.val.edges.length := rfl

/-- The canonical CSP code has one constraint per vertex. -/
@[simp] theorem binaryMixedCanonicalCSPCode_constraints_length
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedCanonicalCSPCode E roster input).constraints.length =
      input.val.1.val.vertices := by
  simp [binaryMixedCanonicalCSPCode]

/-- The canonical mixed CSP code is well formed. -/
theorem binaryMixedCanonicalCSPCode_wellFormed
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (input : BinaryMixedHolantInput E roster) :
    (binaryMixedCanonicalCSPCode E roster input).WellFormed
      (binaryMixedHolantLanguage E roster).toIndexedArityFamily := by
  classical
  constructor
  intro item hitem
  change item ∈ List.ofFn (fun vertex : Fin input.val.1.val.vertices =>
    ({ label := binaryMixedHolantLabel input.val vertex
       scope := (binaryMixedCanonicalScope input.val.1.val vertex.val).map Fin.val } :
      RawConstraint)) at hitem
  obtain ⟨vertex, _, rfl⟩ := List.mem_ofFn.mp hitem
  let chosen := Classical.choose (input.property.2 vertex)
  have hchosen := Classical.choose_spec (input.property.2 vertex)
  refine {
    label_lt := by
      change binaryMixedHolantLabel input.val vertex < roster.length
      rw [hchosen.1]
      exact chosen.isLt
    scopeLength := ?_
    variables_lt := ?_
  }
  · rw [List.length_map,
      binaryMixedCanonicalScope_length input.val.1.val
        (Classical.choose input.val.1.property) vertex]
    change (input.val.1.val.toGraph
      (Classical.choose input.val.1.property)).degree vertex =
        (roster.get ⟨binaryMixedHolantLabel input.val vertex, by
          rw [hchosen.1]; exact chosen.isLt⟩).arity
    have hlabel : (⟨binaryMixedHolantLabel input.val vertex, by
          rw [hchosen.1]; exact chosen.isLt⟩ : Fin roster.length) = chosen :=
      Fin.ext hchosen.1
    rw [hlabel]
    exact hchosen.2
  · intro edge hedge
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp hedge
    exact index.isLt

end SymPlGH.GHStatement
