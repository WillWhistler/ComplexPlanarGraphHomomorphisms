module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithScaleProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed row addition for fixed cyclic systems

The two framed numeric rows pay for the output terms. A fixed scalar
and modulus are compiled into the standard-TM2 program. The exact
numeric output is the elementary row addition used in the Smith
solution-set theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithRowAdditionProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithRowAdditionProgram
abbrev FiniteNetworkCyclicSmithRowAdditionProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithRowAdditionProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithRowAdditionProgram.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithRowAdditionProgram.Input := prodBitEncoding Row Row

/-- Add a compiled multiple of the pivot row to the target row. -/
noncomputable def cyclicAddPivotRowProgram
    (modulus scalar : ℕ) :
    Program (NumericRow × NumericRow) NumericRow Input Row := by
  let pivot : Program _ NumericRow Input Row :=
    projectFirst Row Row
  let target : Program _ NumericRow Input Row :=
    projectSecond Row Row
  let pivotTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp pivot
  let targetTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp target
  let scaledTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (mapFramedList
      (cyclicScaleTermProgram modulus scalar)).comp pivotTerms
  let joinedTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (appendFramedList Term).comp
      (targetTerms.fanout scaledTerms)
  let pivotRhs : Program _ ℕ Input N :=
    (projectSecond Terms N).comp pivot
  let targetRhs : Program _ ℕ Input N :=
    (projectSecond Terms N).comp target
  let scaledRhs : Program _ ℕ Input N :=
    multiplication.comp
      ((constant Input N scalar).fanout pivotRhs)
  let sumRhs : Program _ ℕ Input N :=
    add.comp (targetRhs.fanout scaledRhs)
  let remainderRhs : Program _ ℕ Input N :=
    (projectSecond N N).comp
      (naturalDivMod.comp
        (sumRhs.fanout (constant Input N modulus)))
  exact joinedTerms.fanout remainderRhs

/-- The pivot row addition program computes the row addition. -/
@[simp] theorem cyclicAddPivotRowProgram_run
    (modulus scalar : ℕ)
    (pivot target : NumericRow) :
    (cyclicAddPivotRowProgram modulus scalar).run
        (pivot, target) =
      addPivotRow modulus scalar pivot target := by
  simp [cyclicAddPivotRowProgram, addPivotRow]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
