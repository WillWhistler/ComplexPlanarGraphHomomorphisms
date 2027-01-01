module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeEdgeCorrect

/-!
# Printed parity edges recognize product-type binary constraints

The physically printed numeric edge list is a complete representation
of the binary equality/disequality constraints of a checked source.
The lookup at an out-of-range variable ID is total, but no such ID is
produced on a checked input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Satisfaction of a physical numeric parity edge by a Boolean
variable assignment. The list lookup makes this a total predicate on
unchecked numeric edges. -/
def NumericProductTypeEdgeHolds
    {variableCount : ℕ} (assignment : Fin variableCount → Fin 2)
    (edge : ℕ × (ℕ × Bool)) : Prop :=
  if edge.2.2 then
    (List.ofFn assignment).getD edge.1 0 ≠
      (List.ofFn assignment).getD edge.2.1 0
  else
    (List.ofFn assignment).getD edge.1 0 =
      (List.ofFn assignment).getD edge.2.1 0

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- One semantic port relation and its printed numeric edge have the
same truth value, including a repeated variable at both ends. -/
theorem numericProductTypeEdgeHolds_checked
    (assignment : Fin code.variableCount → Fin 2)
    (constraint : Fin code.constraints.length)
    (relation : BooleanPortParity
      (language.arity (code.labelAt hwell constraint))) :
    NumericProductTypeEdgeHolds assignment
      ((code.variableAt hwell constraint relation.left).val,
       ((code.variableAt hwell constraint relation.right).val,
         relation.unequal)) ↔
      relation.Holds
        ((code.denoteWeighted language hwell).localAssignment
          assignment constraint) := by
  simp [NumericProductTypeEdgeHolds, BooleanPortParity.Holds,
    WeightedInstance.localAssignment, RawInstance.denoteWeighted]

/-- The fixed local factorization's global consistency predicate is
exactly satisfaction of every physical edge printed from the numeric
source word. No planar embedding is needed for this identity. -/
theorem fixedProductTypeConsistent_iff_printedEdges
    (assignment : Fin code.variableCount → Fin 2) :
    (data.instanceFactorization P language code hwell).Consistent
      (code.denoteWeighted language hwell) assignment ↔
        ∀ edge ∈ (fixedProductTypeAllEdgesProgram P language data).run code,
          NumericProductTypeEdgeHolds assignment edge := by
  rw [fixedProductTypeAllEdgesProgram_checked P language data code hwell]
  constructor
  · intro h edge hedge
    obtain ⟨row, hrow, hedge⟩ := List.mem_flatten.mp hedge
    obtain ⟨constraint, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨relation, hrelation, rfl⟩ := List.mem_map.mp hedge
    exact (numericProductTypeEdgeHolds_checked
      P language code hwell assignment constraint relation).2
        (h constraint relation hrelation)
  · intro h constraint relation hrelation
    apply (numericProductTypeEdgeHolds_checked
      P language code hwell assignment constraint relation).1
    apply h
    exact List.mem_flatten.mpr
      ⟨_, List.mem_ofFn.mpr ⟨constraint, rfl⟩,
        List.mem_map.mpr ⟨relation, hrelation, rfl⟩⟩

end SymPlGH.Bridge
