module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeWeight

/-!
# Exact partition value of a numeric right-equality merge

Deleting an equality constraint, redirecting its second endpoint and
retaining the now isolated variable slot multiplies a Boolean CSP
partition value by two. This includes repeated scopes, loops,
nullary factors and other isolated variables. The theorem concerns the
numeric CSP. A paid planar rotation splice is a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Problem
open scoped BigOperators

variable {K : Type} [CommSemiring K]

def RawInstance.survivorWeight
    (L : WeightedLanguage K 2) (code : RawInstance)
    (selected : Fin code.constraints.length)
    (assignment : Fin code.variableCount → Fin 2) : K :=
  ((code.constraints.eraseIdx selected.val).map
    (fun item => item.weightAt L code.variableCount assignment)).prod

/-- The equality row is the sole extra factor of the original code.
Its local table is stipulated by the selected-row hypothesis. -/
theorem RawInstance.assignmentWeight_eq_equality_mul_survivor
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hselected : ∀ assignment : Fin code.variableCount → Fin 2,
      (code.constraints.get selected).weightAt L code.variableCount assignment =
        (if assignment first = assignment second then 1 else 0 : K))
    (assignment : Fin code.variableCount → Fin 2) :
    (code.denoteWeighted L hwell).assignmentWeight assignment =
      (if assignment first = assignment second then 1 else 0 : K) *
        code.survivorWeight L selected assignment := by
  rw [RawInstance.assignmentWeight_eq_rawProduct L code hwell assignment]
  have hprod := List.CommMonoid.mul_prod_eraseIdx
    (l := code.constraints.map
      (fun item => item.weightAt L code.variableCount assignment))
    (i := selected.val) (by simp [selected.isLt])
  rw [← hselected assignment]
  simp only [List.eraseIdx_map, List.getElem_map] at hprod
  exact hprod.symm

end SymPlGH.Problem.CSP
