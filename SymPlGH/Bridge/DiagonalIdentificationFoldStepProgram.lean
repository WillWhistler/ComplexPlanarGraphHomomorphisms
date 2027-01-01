module

public import SymPlGH.Bridge.DiagonalIdentificationFirstStepProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One source-paid threaded identification step

The state carries the target width, the current occurrence row, and
the list of already printed inverse-route tables. A fixed unit marker
authorizes one inspection. When the current row is still wider than
the target, the checked first-step writer shortens it and appends its
route table. Otherwise the state is left unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev DiagonalIdentificationFoldStepProgram.N := natBitEncoding
open DiagonalIdentificationFoldStepProgram
abbrev DiagonalIdentificationFoldStepProgram.L := listBitEncoding N
abbrev DiagonalIdentificationFoldStepProgram.LL := listBitEncoding L
abbrev DiagonalIdentificationFoldStepProgram.State := prodBitEncoding (prodBitEncoding N L) LL
abbrev DiagonalIdentificationFoldStepProgram.Input := prodBitEncoding State unitBitEncoding

/-- One identification step: process the next source index if any remain. -/
noncomputable def numericIdentificationFoldStep
    (state : (ℕ × List ℕ) × List (List ℕ)) :
    (ℕ × List ℕ) × List (List ℕ) :=
  if state.1.1 < state.1.2.length then
    let packet := numericIdentificationFirstStep state.1.2
    ((state.1.1, packet.2), state.2 ++ [packet.1])
  else state

/-- Standard-TM2 step on a framed state and one fixed marker. -/
noncomputable def numericIdentificationFoldStepProgram :
    Program (((ℕ × List ℕ) × List (List ℕ)) × Unit)
      ((ℕ × List ℕ) × List (List ℕ))
      Input State := by
  let old : Program _ ((ℕ × List ℕ) × List (List ℕ))
      Input State := projectFirst State unitBitEncoding
  let targetRow : Program _ (ℕ × List ℕ)
      Input (prodBitEncoding N L) :=
    (projectFirst (prodBitEncoding N L) LL).comp old
  let target : Program _ ℕ Input N :=
    (projectFirst N L).comp targetRow
  let row : Program _ (List ℕ) Input L :=
    (projectSecond N L).comp targetRow
  let history : Program _ (List (List ℕ)) Input LL :=
    (projectSecond (prodBitEncoding N L) LL).comp old
  let width : Program _ ℕ Input N :=
    (lengthFramedList N).comp row
  let active : Program _ Bool Input boolBitEncoding :=
    lessThan.comp (target.fanout width)
  let packet : Program _ (List ℕ × List ℕ)
      Input (prodBitEncoding L L) :=
    numericIdentificationFirstStepProgram.comp row
  let route : Program _ (List ℕ) Input L :=
    (projectFirst L L).comp packet
  let reduced : Program _ (List ℕ) Input L :=
    (projectSecond L L).comp packet
  let updatedHistory : Program _ (List (List ℕ)) Input LL :=
    (appendSingletonFramedList L).comp (history.fanout route)
  let next := (target.fanout reduced).fanout updatedHistory
  exact (selectByBool State).comp
    (active.fanout (next.fanout old))

/-- The identification fold step program computes one fold step. -/
@[simp] theorem numericIdentificationFoldStepProgram_run
    (state : (ℕ × List ℕ) × List (List ℕ))
    (marker : Unit) :
    numericIdentificationFoldStepProgram.run (state, marker) =
      numericIdentificationFoldStep state := by
  rcases state with ⟨⟨target, row⟩, history⟩
  simp [numericIdentificationFoldStepProgram,
    numericIdentificationFoldStep]

end SymPlGH.Bridge
