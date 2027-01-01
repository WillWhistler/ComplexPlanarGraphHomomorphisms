module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeVariableWeights
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParitySolverCorrect

/-!
# A concrete base assignment from the source-paid parity solver

The Boolean solver's returned bit row is used as the base assignment
for weighted component evaluation. Its decoded entry at each declared
source variable satisfies all binary equality/disequality factors.
The fallback bit for a short malformed row is only a totalization;
the solver's soundness theorem proves the row is full-width.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

/-- Decode a physical Boolean row to an assignment on the source's
declared variable range. -/
def fixedProductTypeBaseAssignment
    (code : RawInstance) (bits : List Bool) :
    Fin code.variableCount → Fin 2 :=
  fun vertex => if bits.getD vertex.val false then 1 else 0

private theorem bits_of_base_assignment
    (code : RawInstance) (bits : List Bool)
    (hlen : bits.length = code.variableCount) :
    List.ofFn (fun vertex : Fin code.variableCount =>
      decide (fixedProductTypeBaseAssignment code bits vertex = 1)) =
        bits := by
  apply List.ext_getElem
  · simp [hlen]
  · intro index hleft hright
    simp [fixedProductTypeBaseAssignment, hright]

/-- Every returned row of the costed Boolean solver decodes to a
specific binary-parity-consistent source assignment. -/
theorem fixedProductTypeBaseAssignment_consistent
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (bits : List Bool)
    (hresult : (fixedProductTypeParitySolverProgram
      P language data).run code = some bits) :
    (data.instanceFactorization P language code hwell).Consistent
      (code.denoteWeighted language hwell)
      (fixedProductTypeBaseAssignment code bits) := by
  rw [fixedProductTypeParitySolverProgram_run] at hresult
  obtain ⟨hlen, hrows⟩ := boolSolveRows_sound code.variableCount
    ((fixedProductTypeParityRowsProgram P language data).run code)
    (fixedProductTypeParityRowsProgram_width P language data code)
    bits hresult
  apply (fixedProductTypeParityRowsSatisfied_iff_consistent
    P language data code hwell
      (fixedProductTypeBaseAssignment code bits)).1
  change ∀ row ∈ (fixedProductTypeParityRowsProgram
      P language data).run code,
      BoolParityRow.Satisfied row
        (List.ofFn fun vertex : Fin code.variableCount =>
          decide (fixedProductTypeBaseAssignment
            code bits vertex = 1))
  rw [bits_of_base_assignment code bits hlen]
  exact hrows

end SymPlGH.Bridge
