module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParitySolverProgram

/-!
# Exact parity-feasibility decision for fixed product-type Boolean CSPs

The costed Boolean row solver returns a satisfying source assignment
exactly when the equality/disequality factors are consistent. This is
an exact parity-feasibility decision, independent of planarity. Unary
weights may still vanish on every feasible assignment. Computing the
weighted sum still requires a source-paid component packet.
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
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

private def colourOfBit (bit : Bool) : Fin 2 :=
  if bit then 1 else 0

private theorem bit_of_colour_of_bit (bit : Bool) :
    decide (colourOfBit bit = 1) = bit := by
  cases bit <;> decide

private theorem bits_of_assignment_of_bits
    (bits : List Bool) (hlen : bits.length = code.variableCount) :
    List.ofFn (fun vertex : Fin code.variableCount =>
      decide (colourOfBit
        (bits.get (Fin.cast hlen.symm vertex)) = 1)) = bits := by
  simp only [bit_of_colour_of_bit]
  apply List.ext_getElem
  · simp [hlen]
  · intro index hleft hright
    simp [List.getElem_ofFn]

/-- A returned Boolean solution denotes a genuine assignment to
the checked numeric CSP source satisfying every binary parity factor. -/
theorem fixedProductTypeParitySolverProgram_sound
    (bits : List Bool)
    (hresult : (fixedProductTypeParitySolverProgram
      P language data).run code = some bits) :
    ∃ assignment : Fin code.variableCount → Fin 2,
      (data.instanceFactorization P language code hwell).Consistent
        (code.denoteWeighted language hwell) assignment := by
  rw [fixedProductTypeParitySolverProgram_run] at hresult
  obtain ⟨hlen, hrows⟩ := boolSolveRows_sound code.variableCount
    ((fixedProductTypeParityRowsProgram P language data).run code)
    (fixedProductTypeParityRowsProgram_width P language data code)
    bits hresult
  let assignment : Fin code.variableCount → Fin 2 :=
    fun vertex => colourOfBit (bits.get (Fin.cast hlen.symm vertex))
  refine ⟨assignment, ?_⟩
  have hrowConsistency :=
    (fixedProductTypeParityRowsSatisfied_iff_consistent
      P language data code hwell assignment).1
  apply hrowConsistency
  change ∀ row ∈ (fixedProductTypeParityRowsProgram
      P language data).run code,
      BoolParityRow.Satisfied row
        (List.ofFn fun vertex : Fin code.variableCount =>
          decide (assignment vertex = 1))
  rw [show (List.ofFn fun vertex : Fin code.variableCount =>
      decide (assignment vertex = 1)) = bits from
    bits_of_assignment_of_bits code bits hlen]
  exact hrows

/-- A consistent source assignment makes solver failure impossible.
Together with soundness, this decides parity feasibility of the fixed
product-type CSP in source-paid polynomial time. -/
theorem fixedProductTypeParitySolverProgram_isSome_iff :
    ((fixedProductTypeParitySolverProgram
      P language data).run code).isSome ↔
      ∃ assignment : Fin code.variableCount → Fin 2,
        (data.instanceFactorization P language code hwell).Consistent
          (code.denoteWeighted language hwell) assignment := by
  constructor
  · cases hresult : (fixedProductTypeParitySolverProgram
        P language data).run code with
    | none => simp
    | some bits =>
        intro _
        exact fixedProductTypeParitySolverProgram_sound
          P language data code hwell bits hresult
  · rintro ⟨assignment, hassignment⟩
    cases hresult : (fixedProductTypeParitySolverProgram
        P language data).run code with
    | some bits => simp
    | none =>
        exfalso
        rw [fixedProductTypeParitySolverProgram_run] at hresult
        have hnone := boolSolveRows_none_no_solution
          code.variableCount
          ((fixedProductTypeParityRowsProgram P language data).run code)
          (fixedProductTypeParityRowsProgram_width
            P language data code) hresult
        apply hnone
        refine ⟨List.ofFn fun vertex : Fin code.variableCount =>
          decide (assignment vertex = 1), by simp, ?_⟩
        exact (fixedProductTypeParityRowsSatisfied_iff_consistent
          P language data code hwell assignment).2 hassignment

end SymPlGH.Bridge
