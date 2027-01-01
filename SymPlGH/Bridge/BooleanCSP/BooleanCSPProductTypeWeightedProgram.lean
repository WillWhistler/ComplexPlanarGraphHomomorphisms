module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentWeightsProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeScalarProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid weighted Boolean product-type evaluator

The physical root-index list drives one retained component-weight
scan per parity component. Exact fixed-field multiplication combines
the component sums with all local scalars. The Boolean solver gates
the result to zero when its binary parity system is inconsistent.

The source-to-semantic correctness theorem is separate: it must
identify printed root indices with the endpoint-component quotient.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private noncomputable abbrev PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
private noncomputable abbrev AnnotatedBits :=
  prodBitEncoding (prodBitEncoding N B) (PairBits P)
private noncomputable abbrev AnnotatedListBits :=
  listBitEncoding (AnnotatedBits P)

/-- Multiply the two-choice values printed at all canonical
component roots of the physical parity graph. -/
noncomputable def fixedProductTypeAllComponentValuesProgram :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    ((retainedWordRow
      (productTypeOneComponentValueProgram P)).comp
        ((fixedProductTypeAnnotatedVariablesProgram
          P language data).fanout
            (fixedProductTypeRootIndicesProgram
              P language data)))

/-- The component values program returns the product of the values of all components. -/
@[simp] theorem fixedProductTypeAllComponentValuesProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllComponentValuesProgram
      P language data).run code =
      (((fixedProductTypeRootIndicesProgram
        P language data).run code).map
          fun root => (productTypeOneComponentValueProgram P).run
            ((fixedProductTypeAnnotatedVariablesProgram
              P language data).run code, root)).prod := rfl

/-- A standard-TM2 exact-field program for the whole weighted
product-type factorization, totalized on arbitrary raw numeric words. -/
noncomputable def fixedProductTypeWeightedProgram :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding P.bitEncoding := by
  let solver := (optionIsSomeProgram
    (listBitEncoding boolBitEncoding)).comp
      (fixedProductTypeParitySolverProgram P language data)
  let scalar := fixedProductTypeAllScalarsProgram P language data
  let component := fixedProductTypeAllComponentValuesProgram
    P language data
  let value := P.multiplicationProgram.comp (scalar.fanout component)
  let zero := constant RawInstance.complexityBitEncoding P.bitEncoding
    (0 : P.K)
  exact (selectByBool P.bitEncoding).comp
    (solver.fanout (value.fanout zero))

/-- The weighted program computes the value of a product-type instance. -/
@[simp] theorem fixedProductTypeWeightedProgram_run
    (code : RawInstance) :
    (fixedProductTypeWeightedProgram P language data).run code =
      if ((fixedProductTypeParitySolverProgram
        P language data).run code).isSome then
        (fixedProductTypeAllScalarsProgram P language data).run code *
          (fixedProductTypeAllComponentValuesProgram
            P language data).run code
      else 0 := rfl

end SymPlGH.Bridge
