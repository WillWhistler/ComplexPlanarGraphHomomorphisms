module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentRootsCorrect
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Source-paid local scalars for a fixed Boolean product-type language

The fixed table of local scalars is part of one program for one fixed
weighted language. Every constraint label is read from the physical
numeric CSP; malformed labels receive a default value. On checked
sources the printed product is exactly the semantic scalar factor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

/-- Fixed scalar table in numeric language-label order. -/
noncomputable def FixedLanguageProductTypeData.scalarTable : List P.K :=
  List.ofFn data.scalar

/-- Source-paid lookup of a local scalar by its physical label. -/
noncomputable def fixedProductTypeScalarLookupProgram :
    Program ℕ P.K natBitEncoding P.bitEncoding :=
  (selectFramedListGetD P.bitEncoding 1).comp
    ((Program.identity natBitEncoding).fanout
      (constant natBitEncoding (listBitEncoding P.bitEncoding)
        (data.scalarTable P language)))

/-- The scalar lookup program reads the scalar table. -/
@[simp] theorem fixedProductTypeScalarLookupProgram_run
    (label : ℕ) :
    (fixedProductTypeScalarLookupProgram P language data).run label =
      (data.scalarTable P language).getD label 1 := rfl

/-- On a valid label the scalar lookup returns the scalar of the label. -/
theorem fixedProductTypeScalarLookupProgram_valid
    (label : Fin language.signatureCount) :
    (fixedProductTypeScalarLookupProgram P language data).run label.val =
      data.scalar label := by
  rw [fixedProductTypeScalarLookupProgram_run]
  simp [FixedLanguageProductTypeData.scalarTable]

/-- Multiply a physically selected scalar for every constraint,
including every nullary constraint. -/
noncomputable def fixedProductTypeAllScalarsProgram :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList
      ((fixedProductTypeScalarLookupProgram P language data).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)

/-- The all-scalars program multiplies the scalars of all constraints. -/
@[simp] theorem fixedProductTypeAllScalarsProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllScalarsProgram P language data).run code =
      (code.constraints.map fun item =>
        (fixedProductTypeScalarLookupProgram P language data).run
          item.label).prod := rfl

/-- The scalars program computes the product of the scalars of a well-formed instance. -/
theorem fixedProductTypeAllScalarsProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (fixedProductTypeAllScalarsProgram P language data).run code =
      ∏ constraint : Fin code.constraints.length,
        data.scalar (code.labelAt hwell constraint) := by
  rw [fixedProductTypeAllScalarsProgram_run]
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro constraint _
  exact fixedProductTypeScalarLookupProgram_valid P language data
    (code.labelAt hwell constraint)

end SymPlGH.Bridge
