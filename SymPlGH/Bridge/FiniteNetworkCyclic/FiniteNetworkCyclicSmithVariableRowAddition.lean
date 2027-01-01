module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSelectedAddProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithVariableScaleProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid scalar in a fixed-modulus cyclic row addition

The scalar, pivot row and target row occupy the encoded input. The
pivot's framed term list pays for the scaled terms; the two source
rows pay for the appended output. The modulus remains a fixed program
parameter.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithVariableRowAddition.N := natBitEncoding
open FiniteNetworkCyclicSmithVariableRowAddition
abbrev FiniteNetworkCyclicSmithVariableRowAddition.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithVariableRowAddition.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithVariableRowAddition.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithVariableRowAddition.ScalarRow := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithVariableRowAddition.Input := prodBitEncoding ScalarRow Row

/-- Add a source-encoded scalar multiple of a source-encoded pivot
row to a source-encoded target row, modulo the fixed modulus. -/
noncomputable def cyclicVariableAddPivotRowProgram
    (modulus : ℕ) :
    Program ((ℕ × NumericRow) × NumericRow) NumericRow
      Input Row := by
  let first : Program _ (ℕ × NumericRow) Input ScalarRow :=
    projectFirst ScalarRow Row
  let target : Program _ NumericRow Input Row :=
    projectSecond ScalarRow Row
  let scalar : Program _ ℕ Input N :=
    (projectFirst N Row).comp first
  let pivot : Program _ NumericRow Input Row :=
    (projectSecond N Row).comp first
  let pivotTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp pivot
  let targetTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp target
  let scaledTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (retainedWordRow
      (cyclicVariableScaleTermProgram modulus)).comp
        (scalar.fanout pivotTerms)
  let joinedTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (appendFramedList Term).comp
      (targetTerms.fanout scaledTerms)
  let pivotRhs : Program _ ℕ Input N :=
    (projectSecond Terms N).comp pivot
  let targetRhs : Program _ ℕ Input N :=
    (projectSecond Terms N).comp target
  let scaledRhs : Program _ ℕ Input N :=
    multiplication.comp (scalar.fanout pivotRhs)
  let sumRhs : Program _ ℕ Input N :=
    add.comp (targetRhs.fanout scaledRhs)
  let remainderRhs : Program _ ℕ Input N :=
    (projectSecond N N).comp
      (naturalDivMod.comp
        (sumRhs.fanout (constant Input N modulus)))
  exact joinedTerms.fanout remainderRhs

/-- The variable pivot row addition program computes the row addition. -/
@[simp] theorem cyclicVariableAddPivotRowProgram_run
    (modulus scalar : ℕ)
    (pivot target : NumericRow) :
    (cyclicVariableAddPivotRowProgram modulus).run
        ((scalar, pivot), target) =
      addPivotRow modulus scalar pivot target := by
  simp [cyclicVariableAddPivotRowProgram, addPivotRow]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
