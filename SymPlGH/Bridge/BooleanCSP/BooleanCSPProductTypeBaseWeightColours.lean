module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeSolverBase
public import SymPlGH.Problem.BooleanCSPProductTypeWeightedParityValue

/-!
# Physical base bits and the two semantic unary weights

At a source variable, the Boolean solver bit selects one of the two
printed unary weights. Adding one in `ZMod 2` selects the other.
These identities remain valid when either weight is zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (bits : List Bool) (vertex : Fin code.variableCount)

noncomputable abbrev BooleanCSPProductTypeBaseWeightColours.problem :=
  code.denoteWeighted language hwell
open BooleanCSPProductTypeBaseWeightColours
noncomputable abbrev BooleanCSPProductTypeBaseWeightColours.factors :=
  data.instanceFactorization P language code hwell
abbrev BooleanCSPProductTypeBaseWeightColours.base :=
  fixedProductTypeBaseAssignment code bits

/-- The base colour at a variable selects the corresponding fixed
unary weight. -/
theorem fixedProductTypeBaseWeight_zero :
    (factors P language data code hwell).zmodVertexWeight
      (problem P language code hwell) vertex
      (booleanColourZModEquiv
        (problem P language code hwell)
        (base code bits) vertex) =
      if bits.getD vertex.val false then
        (factors P language data code hwell).variableWeight
          (problem P language code hwell) vertex 1
      else
        (factors P language data code hwell).variableWeight
          (problem P language code hwell) vertex 0 := by
  change (factors P language data code hwell).variableWeight
      (problem P language code hwell) vertex
      ((ZMod.finEquiv 2).symm
        ((ZMod.finEquiv 2)
          (if bits.getD vertex.val false then 1 else 0))) = _
  cases bits.getD vertex.val false <;> simp

/-- Flipping the component choice swaps the two unary weights. -/
theorem fixedProductTypeBaseWeight_one :
    (factors P language data code hwell).zmodVertexWeight
      (problem P language code hwell) vertex
      (booleanColourZModEquiv
        (problem P language code hwell)
        (base code bits) vertex + 1) =
      if bits.getD vertex.val false then
        (factors P language data code hwell).variableWeight
          (problem P language code hwell) vertex 0
      else
        (factors P language data code hwell).variableWeight
          (problem P language code hwell) vertex 1 := by
  change (factors P language data code hwell).variableWeight
      (problem P language code hwell) vertex
      ((ZMod.finEquiv 2).symm
        ((ZMod.finEquiv 2)
          (if bits.getD vertex.val false then 1 else 0) + 1)) = _
  cases bits.getD vertex.val false <;> simp

end SymPlGH.Bridge
