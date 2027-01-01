module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeSolverBase
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeComponentRootsCorrect
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.Option

/-!
# Source-paid annotated variables for weighted Boolean product type

The parity solver supplies a base bit row, the bounded graph scanner
supplies one least component root per declared variable, and the
unary printer supplies two exact field weights per variable. Two
framed-list zips combine these physical rows in variable-ID order.
The fallback entries totalize malformed or inconsistent raw words;
checked consistent sources have equal row lengths.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev N_booleanCSPProductTypeAnnotatedVariablesProgram := natBitEncoding
abbrev B_booleanCSPProductTypeAnnotatedVariablesProgram := boolBitEncoding
noncomputable abbrev BooleanCSPProductTypeAnnotatedVariablesProgram.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPProductTypeAnnotatedVariablesProgram
noncomputable abbrev BooleanCSPProductTypeAnnotatedVariablesProgram.RootBitBits :=
  prodBitEncoding N_booleanCSPProductTypeAnnotatedVariablesProgram B_booleanCSPProductTypeAnnotatedVariablesProgram
noncomputable abbrev BooleanCSPProductTypeAnnotatedVariablesProgram.AnnotatedBits :=
  prodBitEncoding (RootBitBits) (PairBits P)

/-- Extract the solver's physical base bit row, with an empty
totalization for inconsistent parity systems. -/
noncomputable def fixedProductTypeSolverBitsProgram :
    Program RawInstance (List Bool)
      RawInstance.complexityBitEncoding
      (listBitEncoding B_booleanCSPProductTypeAnnotatedVariablesProgram) :=
  (optionGetD (listBitEncoding B_booleanCSPProductTypeAnnotatedVariablesProgram) []).comp
    (fixedProductTypeParitySolverProgram P language data)

/-- The solver bits program computes the solution bits of the parity system. -/
@[simp] theorem fixedProductTypeSolverBitsProgram_run
    (code : RawInstance) :
    (fixedProductTypeSolverBitsProgram P language data).run code =
      ((fixedProductTypeParitySolverProgram
        P language data).run code).getD [] := rfl

/-- Pair each physical component root with the solver bit at the
same declared variable position. -/
noncomputable def fixedProductTypeRootBitRowsProgram :
    Program RawInstance (List (ℕ × Bool))
      RawInstance.complexityBitEncoding
      (listBitEncoding RootBitBits) :=
  (zipFramedListsWithDefault N_booleanCSPProductTypeAnnotatedVariablesProgram B_booleanCSPProductTypeAnnotatedVariablesProgram false).comp
    ((fixedProductTypeAllComponentRootsProgram
      P language data).fanout
        (fixedProductTypeSolverBitsProgram P language data))

/-- The root bit rows program computes the bit rows of the component roots. -/
@[simp] theorem fixedProductTypeRootBitRowsProgram_run
    (code : RawInstance) :
    (fixedProductTypeRootBitRowsProgram P language data).run code =
      ((fixedProductTypeAllComponentRootsProgram
        P language data).run code).mapIdx
          fun vertex root =>
            (root, ((fixedProductTypeSolverBitsProgram
              P language data).run code)[vertex]?.getD false) := rfl

/-- Add the physical unary-weight pair to each numbered root/bit
entry. The first list supplies all variable positions. -/
noncomputable def fixedProductTypeAnnotatedVariablesProgram :
    Program RawInstance (List ((ℕ × Bool) × (P.K × P.K)))
      RawInstance.complexityBitEncoding
      (listBitEncoding (AnnotatedBits P)) :=
  (zipFramedListsWithDefault RootBitBits (PairBits P)
    (1, 1)).comp
      ((fixedProductTypeRootBitRowsProgram P language data).fanout
        (fixedProductTypeAllVariableWeightsProgram P language data))

/-- The annotated variables program annotates each variable with its root and weights. -/
@[simp] theorem fixedProductTypeAnnotatedVariablesProgram_run
    (code : RawInstance) :
    (fixedProductTypeAnnotatedVariablesProgram
      P language data).run code =
      ((fixedProductTypeRootBitRowsProgram
        P language data).run code).mapIdx
          fun vertex rootBit =>
            (rootBit, ((fixedProductTypeAllVariableWeightsProgram
              P language data).run code)[vertex]?.getD (1, 1)) := rfl

end SymPlGH.Bridge
