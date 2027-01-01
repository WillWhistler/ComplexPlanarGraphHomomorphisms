module

public import SymPlGH.Bridge.XZZExplicitHistogramCoefficient
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Paid selected XZZ coefficient positions from physical exponent rows

The input consists of the two already printed exponent-word lists.
The machine enumerates their physical frames, keeps the cycle words
whose middle exponent is empty and the cross words whose zero
exponent is empty, then prints their row-major flattened positions.
All loops and the cross dimension are read from those input frames.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZSelectedIndexListProgram := listBitEncoding unitBitEncoding
abbrev XZZSelectedIndexListProgram.W := (List Unit × List Unit) × List Unit
open XZZSelectedIndexListProgram
abbrev XZZSelectedIndexListProgram.WE := prodBitEncoding (prodBitEncoding U_xZZSelectedIndexListProgram U_xZZSelectedIndexListProgram) U_xZZSelectedIndexListProgram
abbrev XZZSelectedIndexListProgram.WL := listBitEncoding WE
abbrev NL_xZZSelectedIndexListProgram := listBitEncoding natBitEncoding
abbrev XZZSelectedIndexListProgram.NN := prodBitEncoding natBitEncoding natBitEncoding
abbrev Input_xZZSelectedIndexListProgram := prodBitEncoding WL WL

/-- A Boolean test on an indexed cycle exponent word. -/
noncomputable def xzzCycleMiddleEmptyProgram :
    Program (ℕ × W) Bool
      (prodBitEncoding natBitEncoding WE) boolBitEncoding := by
  let word := projectSecond natBitEncoding WE
  let firstTwo := (projectFirst (prodBitEncoding U_xZZSelectedIndexListProgram U_xZZSelectedIndexListProgram) U_xZZSelectedIndexListProgram).comp word
  let middle := (projectSecond U_xZZSelectedIndexListProgram U_xZZSelectedIndexListProgram).comp firstTwo
  let count := (lengthFramedList unitBitEncoding).comp middle
  let zero := constant (prodBitEncoding natBitEncoding WE)
    natBitEncoding 0
  exact equal.comp (count.fanout zero)

/-- The cycle test checks that the middle word is empty. -/
@[simp] theorem xzzCycleMiddleEmptyProgram_run
    (index : ℕ) (word : W) :
    xzzCycleMiddleEmptyProgram.run (index, word) =
      decide (word.1.2.length = 0) := by
  simp [xzzCycleMiddleEmptyProgram]

/-- A Boolean test on an indexed cross exponent word. -/
noncomputable def xzzCrossZeroEmptyProgram :
    Program (ℕ × W) Bool
      (prodBitEncoding natBitEncoding WE) boolBitEncoding := by
  let word := projectSecond natBitEncoding WE
  let firstTwo := (projectFirst (prodBitEncoding U_xZZSelectedIndexListProgram U_xZZSelectedIndexListProgram) U_xZZSelectedIndexListProgram).comp word
  let zeroExponent := (projectFirst U_xZZSelectedIndexListProgram U_xZZSelectedIndexListProgram).comp firstTwo
  let count := (lengthFramedList unitBitEncoding).comp zeroExponent
  let zero := constant (prodBitEncoding natBitEncoding WE)
    natBitEncoding 0
  exact equal.comp (count.fanout zero)

/-- The cross test checks that the first word is empty. -/
@[simp] theorem xzzCrossZeroEmptyProgram_run
    (index : ℕ) (word : W) :
    xzzCrossZeroEmptyProgram.run (index, word) =
      decide (word.1.1.length = 0) := by
  simp [xzzCrossZeroEmptyProgram]

/-- Flatten one selected pair using the physically read cross-list
length. -/
noncomputable def xzzFlattenSelectedPairProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding natBitEncoding NN) natBitEncoding := by
  let width := projectFirst natBitEncoding NN
  let pair := projectSecond natBitEncoding NN
  let left := (projectFirst natBitEncoding natBitEncoding).comp pair
  let right := (projectSecond natBitEncoding natBitEncoding).comp pair
  exact add.comp ((multiplication.comp (left.fanout width)).fanout right)

/-- The flatten program computes `left * width + right`. -/
@[simp] theorem xzzFlattenSelectedPairProgram_run
    (width left right : ℕ) :
    xzzFlattenSelectedPairProgram.run (width, (left, right)) =
      left * width + right := by
  simp [xzzFlattenSelectedPairProgram]

/-- The semantic selected positions for two framed exponent lists. -/
def xzzSelectedPositionsFromWords
    (cycleWords crossWords : List W) : List ℕ :=
  let cycleIndices :=
    ((cycleWords.mapIdx fun index word => (index, word)).filter
      (fun entry => decide (entry.2.1.2.length = 0))).map Prod.fst
  let crossIndices :=
    ((crossWords.mapIdx fun index word => (index, word)).filter
      (fun entry => decide (entry.2.1.1.length = 0))).map Prod.fst
  cycleIndices.flatMap fun left =>
    crossIndices.map fun right => left * crossWords.length + right

/-- Standard-TM2 construction of every selected row-major position
from physical exponent-list frames. -/
noncomputable def xzzSelectedPositionsFromWordsProgram :
    Program (List W × List W) (List ℕ) Input_xZZSelectedIndexListProgram NL_xZZSelectedIndexListProgram := by
  let cycleWords := projectFirst WL WL
  let crossWords := projectSecond WL WL
  let indexed := enumerateFramedList WE
  let firstIndex := projectFirst natBitEncoding WE
  let selectedCycle : Program (List W × List W) (List ℕ) Input_xZZSelectedIndexListProgram NL_xZZSelectedIndexListProgram :=
    ((mapFramedList firstIndex).comp
      ((filterFramedList xzzCycleMiddleEmptyProgram).comp
        indexed)).comp cycleWords
  let selectedCross : Program (List W × List W) (List ℕ) Input_xZZSelectedIndexListProgram NL_xZZSelectedIndexListProgram :=
    ((mapFramedList firstIndex).comp
      ((filterFramedList xzzCrossZeroEmptyProgram).comp
        indexed)).comp crossWords
  let pairs := (cartesianFramedList natBitEncoding natBitEncoding).comp
    (selectedCycle.fanout selectedCross)
  let crossLength := (lengthFramedList WE).comp crossWords
  exact ((retainedWordRow xzzFlattenSelectedPairProgram).comp
    (crossLength.fanout pairs)).transport
      (fun words => xzzSelectedPositionsFromWords words.1 words.2)
      (by
        rintro ⟨cycle, cross⟩
        have hcycle : xzzCycleMiddleEmptyProgram.run =
            (fun entry : ℕ × W =>
              decide (entry.2.1.2.length = 0)) := by
          funext entry
          exact xzzCycleMiddleEmptyProgram_run entry.1 entry.2
        have hcross : xzzCrossZeroEmptyProgram.run =
            (fun entry : ℕ × W =>
              decide (entry.2.1.1.length = 0)) := by
          funext entry
          exact xzzCrossZeroEmptyProgram_run entry.1 entry.2
        simp [xzzSelectedPositionsFromWords, selectedCycle,
          selectedCross, pairs, crossLength, firstIndex,
          indexed, cycleWords, crossWords, hcycle, hcross,
          List.flatMap_def, List.map_map, Function.comp_def])

/-- `xzzSelectedPositionsFromWordsProgram` computes `xzzSelectedPositionsFromWords`. -/
@[simp] theorem xzzSelectedPositionsFromWordsProgram_run
    (cycleWords crossWords : List W) :
    xzzSelectedPositionsFromWordsProgram.run
      (cycleWords, crossWords) =
        xzzSelectedPositionsFromWords cycleWords crossWords := rfl

private theorem filtered_indexed_of_fn
    {n : ℕ} (words : Fin n → W) (predicate : W → Bool) :
    (((List.ofFn words).mapIdx fun index word =>
        (index, word)).filter
      (fun entry => predicate entry.2)).map Prod.fst =
      ((List.finRange n).filter fun index =>
        predicate (words index)).map Fin.val := by
  simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.filter_map, List.map_map, Function.comp_def]

private theorem filterProduct
    {α β : Type*} (first : List α) (second : List β)
    (pc : α → Bool) (px : β → Bool) :
    (first ×ˢ second).filter
        (fun pair => pc pair.1 && px pair.2) =
      (first.filter pc) ×ˢ (second.filter px) := by
  induction first with
  | nil => simp
  | cons entry rest ih =>
      cases h : pc entry <;>
        simp [List.product_cons, List.filter_append,
          List.filter_map, h, ih, List.filter,
          Function.comp_def]

private theorem mapProduct
    {α β γ δ : Type*} (first : List α) (second : List β)
    (f : α → γ) (g : β → δ) :
    (first.map f) ×ˢ (second.map g) =
      (first ×ˢ second).map
        (fun pair => (f pair.1, g pair.2)) := by
  induction first with
  | nil => simp
  | cons entry rest ih =>
      simp [List.product_cons, List.map_append,
        List.map_map, ih, Function.comp_def]

private theorem selected_positions_of_fn {r s : ℕ}
    (cycle : Fin r → W) (cross : Fin s → W) :
    xzzSelectedPositionsFromWords (List.ofFn cycle) (List.ofFn cross) =
      (((List.finRange r).filter
          (fun index => decide ((cycle index).1.2.length = 0))) ×ˢ
        ((List.finRange s).filter
          (fun index => decide ((cross index).1.1.length = 0)))).map
        (fun pair => (finProdFinEquiv pair).val) := by
  let C := (List.finRange r).filter
    (fun index => decide ((cycle index).1.2.length = 0))
  let X := (List.finRange s).filter
    (fun index => decide ((cross index).1.1.length = 0))
  have hc := filtered_indexed_of_fn cycle
    (fun word => decide (word.1.2.length = 0))
  have hx := filtered_indexed_of_fn cross
    (fun word => decide (word.1.1.length = 0))
  simp only [xzzSelectedPositionsFromWords]
  rw [hc, hx]
  simp only [List.length_ofFn]
  change (C.map Fin.val).flatMap
      (fun left => (X.map Fin.val).map
        (fun right => left * s + right)) =
    (C ×ˢ X).map (fun pair => (finProdFinEquiv pair).val)
  calc
    (C.map Fin.val).flatMap
        (fun left => (X.map Fin.val).map
          (fun right => left * s + right)) =
      ((C.map Fin.val) ×ˢ (X.map Fin.val)).map
        (fun pair => pair.1 * s + pair.2) := by
          simp [SProd.sprod, List.product,
            List.flatMap_def,
            List.map_map, Function.comp_def]
    _ = ((C ×ˢ X).map
        (fun pair => (pair.1.val, pair.2.val))).map
          (fun pair => pair.1 * s + pair.2) := by
          rw [mapProduct]
    _ = (C ×ˢ X).map
        (fun pair => (finProdFinEquiv pair).val) := by
          simp [List.map_map, finProdFinEquiv,
            Nat.add_comm, Nat.mul_comm]

/-- On the explicit physical XZZ exponent rows, the paid printer
returns the exact selected positions used by the interpolation proof. -/
theorem xzzSelectedPositionsFromWords_explicit
    (nCycle nCross : ℕ) :
    xzzSelectedPositionsFromWords
        (List.ofFn (xzzExplicitExponentWords nCycle))
        (List.ofFn (xzzExplicitExponentWords nCross)) =
      (explicitSelectedCoefficientIndices nCycle nCross).map Fin.val := by
  rw [selected_positions_of_fn]
  simp only [xzzExplicitExponentWords, List.length_replicate]
  unfold explicitSelectedCoefficientIndices
  simp only [Bool.decide_and, List.map_map, Function.comp_def]
  rw [← filterProduct]
  rfl

/-- The paid program prints exactly the selected positions used by
the physical interpolation row order. -/
theorem xzzSelectedPositionsFromWordsProgram_explicit
    (nCycle nCross : ℕ) :
    xzzSelectedPositionsFromWordsProgram.run
        (List.ofFn (xzzExplicitExponentWords nCycle),
          List.ofFn (xzzExplicitExponentWords nCross)) =
      (explicitSelectedCoefficientIndices nCycle nCross).map Fin.val := by
  rw [xzzSelectedPositionsFromWordsProgram_run,
    xzzSelectedPositionsFromWords_explicit]

end SymPlGH.Bridge
