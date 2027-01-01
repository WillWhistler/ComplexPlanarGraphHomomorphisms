module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeAnnotatedVariablesCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryProductPacketProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed weighted component scan for Boolean product type

For one supplied numeric component root, an annotated source variable
contributes its base-colour unary weight and its flipped-colour unary
weight when it lies in that component. Every other variable
contributes `(1, 1)`. A retained scan multiplies both coordinates,
then exact fixed-field addition sums the two possible component
choices. Zero weights remain zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)

abbrev N_booleanCSPProductTypeComponentWeightsProgram := natBitEncoding
abbrev B_booleanCSPProductTypeComponentWeightsProgram := boolBitEncoding
noncomputable abbrev BooleanCSPProductTypeComponentWeightsProgram.PairBits :=
  prodBitEncoding P.bitEncoding P.bitEncoding
open BooleanCSPProductTypeComponentWeightsProgram
noncomputable abbrev BooleanCSPProductTypeComponentWeightsProgram.RootBitBits :=
  prodBitEncoding N_booleanCSPProductTypeComponentWeightsProgram B_booleanCSPProductTypeComponentWeightsProgram
noncomputable abbrev BooleanCSPProductTypeComponentWeightsProgram.AnnotatedBits :=
  prodBitEncoding RootBitBits (PairBits P)
noncomputable abbrev BooleanCSPProductTypeComponentWeightsProgram.AnnotatedListBits :=
  listBitEncoding (AnnotatedBits P)

/-- Select and orient one variable's unary pair for the current
component root. -/
noncomputable def productTypeSelectedWeightedVariableProgram :
    Program (ℕ × ((ℕ × Bool) × (P.K × P.K)))
      (P.K × P.K)
      (prodBitEncoding N_booleanCSPProductTypeComponentWeightsProgram (AnnotatedBits P))
      (PairBits P) := by
  let input := prodBitEncoding N_booleanCSPProductTypeComponentWeightsProgram (AnnotatedBits P)
  let root := projectFirst N_booleanCSPProductTypeComponentWeightsProgram (AnnotatedBits P)
  let item := projectSecond N_booleanCSPProductTypeComponentWeightsProgram (AnnotatedBits P)
  let rootBit := (projectFirst RootBitBits (PairBits P)).comp item
  let itemRoot := (projectFirst N_booleanCSPProductTypeComponentWeightsProgram B_booleanCSPProductTypeComponentWeightsProgram).comp rootBit
  let bit := (projectSecond N_booleanCSPProductTypeComponentWeightsProgram B_booleanCSPProductTypeComponentWeightsProgram).comp rootBit
  let weights := (projectSecond RootBitBits (PairBits P)).comp item
  let flipped := (swapProduct P.bitEncoding P.bitEncoding).comp weights
  let oriented := (selectByBool (PairBits P)).comp
    (bit.fanout (flipped.fanout weights))
  let equal := equal.comp (root.fanout itemRoot)
  let one := constant input (PairBits P) (1, 1)
  exact (selectByBool (PairBits P)).comp
    (equal.fanout (oriented.fanout one))

/-- The selected weighted variable program returns the weight pair of a variable in the given
    component, swapped when its bit is set, and `(1, 1)` for a variable of another component. -/
@[simp] theorem productTypeSelectedWeightedVariableProgram_run
    (root itemRoot : ℕ) (bit : Bool)
    (weights : P.K × P.K) :
    (productTypeSelectedWeightedVariableProgram P).run
      (root, ((itemRoot, bit), weights)) =
      if root = itemRoot then
        if bit then (weights.2, weights.1) else weights
      else (1, 1) := by
  rcases weights with ⟨left, right⟩
  simp [productTypeSelectedWeightedVariableProgram]

/-- Sum the two weighted choices in one numeric component root. -/
noncomputable def productTypeOneComponentValueProgram :
    Program
      (List ((ℕ × Bool) × (P.K × P.K)) × ℕ) P.K
      (prodBitEncoding (AnnotatedListBits P) N_booleanCSPProductTypeComponentWeightsProgram)
      P.bitEncoding :=
  P.additionProgram.comp
    ((fixedUnaryProductPairRowProductProgram P).comp
      ((retainedWordRow
        (productTypeSelectedWeightedVariableProgram P)).comp
          (swapProduct (AnnotatedListBits P) N_booleanCSPProductTypeComponentWeightsProgram)))

/-- The component value program computes the value of one component. -/
@[simp] theorem productTypeOneComponentValueProgram_run
    (annotated : List ((ℕ × Bool) × (P.K × P.K)))
    (root : ℕ) :
    (productTypeOneComponentValueProgram P).run
      (annotated, root) =
      ((annotated.map fun item =>
        if root = item.1.1 then
          if item.1.2 then item.2.2 else item.2.1
        else 1).prod +
       (annotated.map fun item =>
        if root = item.1.1 then
          if item.1.2 then item.2.1 else item.2.2
        else 1).prod) := by
  simp only [productTypeOneComponentValueProgram,
    Program.comp_run, swapProduct_run, retainedWordRow_run,
    fixedUnaryProductPairRowProductProgram_run,
    Presentation.additionProgram_run,
    List.map_map, Function.comp_def]
  congr 1
  · congr 1
    apply List.map_congr_left
    rintro ⟨⟨itemRoot, bit⟩, weights⟩ _
    simp [productTypeSelectedWeightedVariableProgram_run]
    split_ifs <;> rfl
  · congr 1
    apply List.map_congr_left
    rintro ⟨⟨itemRoot, bit⟩, weights⟩ _
    simp [productTypeSelectedWeightedVariableProgram_run]
    split_ifs <;> rfl

end SymPlGH.Bridge
