module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWordTraceAll
public import SymPlGH.Problem.CSPEncoding

/-!
# Complete actual word for a public weighted CSP instance

A list of actual global-cable diagonal letters, one for each public
constraint position, has exactly the CSP assignment product. The
source-paid capped word fold and full trace therefore return the
partition function times the product of the explicit letter scalars.
The theorem takes the complete placed-letter codes and a prefix cap
as resources; constructing those codes uniformly from the public
instance remains a separate costed translation step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

private theorem diagonalWordTable_apply_eq_list_prod
    {palette : Palette F d} {width : ℕ}
    (initialTable : (Fin width → Domain d) → F)
    (letters : List (ActualDiagonalWordLetter palette width))
    (assignment : Fin width → Domain d) :
    diagonalWordTable initialTable letters assignment =
      (letters.map fun letter => letter.table assignment).prod *
        initialTable assignment := by
  induction letters generalizing initialTable with
  | nil => simp [diagonalWordTable]
  | cons letter rest ih =>
      change diagonalWordTable
          (fun input => letter.table input * initialTable input)
            rest assignment = _
      rw [ih]
      simp only [List.map_cons, List.prod_cons]
      ring

/-- A chronological diagonal word indexed by the public constraint
positions has pointwise table equal to the corresponding finite
product. The empty constraint list evaluates to one. -/
theorem diagonalWordTable_ofFn_eq_prod
    {palette : Palette F d} {width count : ℕ}
    (letters : Fin count → ActualDiagonalWordLetter palette width)
    (assignment : Fin width → Domain d) :
    diagonalWordTable (fun _ => 1) (List.ofFn letters) assignment =
      ∏ index : Fin count, (letters index).table assignment := by
  rw [diagonalWordTable_apply_eq_list_prod]
  simp only [List.map_ofFn, mul_one]
  exact List.prod_ofFn

/-- The exact public weighted-CSP value of a supplied list of
placed actual constraints. All scalar corrections remain in the
output, and the raw instance's unary variable count is the operator
width, so isolated variables are summed by the final trace. -/
theorem actualPalettePublicCSPWordTrace_value
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (language : WeightedLanguage F d)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (cap : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette
      code.variableCount)
    (hinitial : initial.val.operatorMatrix =
      Matrix.diagonal (fun _ => (1 : F)))
    (letters : Fin code.constraints.length →
      ActualDiagonalWordLetter palette code.variableCount)
    (hletter : ∀ index assignment,
      (letters index).table assignment =
        (code.denoteWeighted language hwell).signature index
          ((code.denoteWeighted language hwell).localAssignment
            assignment index))
    (hprefix : ∀ consumed remaining,
      ((List.ofFn letters).map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤ cap) :
    ∃ product : ActualPaletteFixedWidthOperator palette
        code.variableCount,
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, initial.asAnyWidth),
            ((List.ofFn letters).map (·.gadget)).map
              ActualPaletteFixedWidthOperator.asAnyWidth) =
        (cap, product.asAnyWidth) ∧
      ((actualPaletteTraceAllProgram palette
        signatureEncoding).run product.asAnyWidth).val.evaluate
          Fin.elim0 =
        diagonalWordScalar 1 (List.ofFn letters) *
          (code.denoteWeighted language hwell).partitionFunction := by
  obtain ⟨product, hrun, hvalue⟩ :=
    actualPaletteDiagonalWordTraceAll_value
      palette signatureEncoding code.variableCount cap initial
      1 (fun _ => 1) (by simpa using hinitial)
      (List.ofFn letters) hprefix
  refine ⟨product, hrun, ?_⟩
  rw [hvalue]
  congr 1
  unfold WeightedInstance.partitionFunction
  apply Finset.sum_congr rfl
  intro assignment _
  rw [diagonalWordTable_ofFn_eq_prod]
  unfold WeightedInstance.assignmentWeight
  apply Finset.prod_congr rfl
  intro index _
  exact hletter index assignment

end SymPlGH.Bridge
