module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMaskedEndpointTable
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordOriginalPortLift
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentControlsProgram

/-!
# Total numeric pair-chord update for a threaded source writer

The one-step writer takes a typed RawCode and returns a
serialized word. Iteration instead keeps the complete numeric code
in its machine state. These programs use the same framed row edits
and agree with the writer on every typed code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedNumericChord := natBitEncoding
abbrev LN_booleanCSPCaiFuOrderedNumericChord := listBitEncoding N_booleanCSPCaiFuOrderedNumericChord
abbrev R_booleanCSPCaiFuOrderedNumericChord := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedNumericChord.LR := listBitEncoding R_booleanCSPCaiFuOrderedNumericChord
open BooleanCSPCaiFuOrderedNumericChord
abbrev BooleanCSPCaiFuOrderedNumericChord.Sides := prodBitEncoding LR LR
abbrev BooleanCSPCaiFuOrderedNumericChord.Control := pairChordRowControlsBitEncoding
abbrev Input_booleanCSPCaiFuOrderedNumericChord := prodBitEncoding numericCodeBitEncoding Control

/-- The two physical left-row insertions on a complete numeric code.
All malformed controls still receive a total framed-list result. -/
noncomputable def caiFuNumericPairChordLeftRowsProgram :
    Program (NumericCode × PairChordRowControls) (List NumericRow)
      Input_booleanCSPCaiFuOrderedNumericChord LR := by
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedNumericChord numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Control
  let controls : Program _ PairChordRowControls Input_booleanCSPCaiFuOrderedNumericChord Control :=
    projectSecond numericCodeBitEncoding Control
  let edgeCount : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericChord Sides).comp code
  let sides : Program _ (List NumericRow × List NumericRow) Input_booleanCSPCaiFuOrderedNumericChord
      Sides := (projectSecond N_booleanCSPCaiFuOrderedNumericChord Sides).comp code
  let rows : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedNumericChord LR :=
    (projectFirst LR LR).comp sides
  let firstRow : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord))).comp
      controls
  let tail₁ : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuOrderedNumericChord
      (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord)) :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord))).comp
      controls
  let firstPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord)).comp tail₁
  let tail₂ : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedNumericChord
      (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord) :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericChord (prodBitEncoding N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord)).comp tail₁
  let secondRow : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord).comp tail₂
  let secondPort : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord).comp tail₂
  let first := caiFuPairChordNumericRowInsertProgram.comp
    (firstRow.fanout (firstPort.fanout (edgeCount.fanout rows)))
  exact caiFuPairChordNumericRowInsertProgram.comp
    (secondRow.fanout
      (secondPort.fanout ((successor.comp edgeCount).fanout first)))

/-- The left rows program inserts the two chord ports into the left rows. -/
@[simp] theorem caiFuNumericPairChordLeftRowsProgram_run
    (code : NumericCode)
    (firstRow firstPort secondRow secondPort : ℕ) :
    caiFuNumericPairChordLeftRowsProgram.run
      (code, (firstRow, (firstPort, (secondRow, secondPort)))) =
      caiFuPairChordNumericRowInsertProgram.run
        (secondRow, (secondPort, (code.1 + 1,
          caiFuPairChordNumericRowInsertProgram.run
            (firstRow, (firstPort, (code.1, code.2.1)))))) := by
  simp [caiFuNumericPairChordLeftRowsProgram]

/-- Complete numeric row update, including the new right binary row
and both fresh edge IDs. The original right occurrence list is a
literal unchanged prefix. -/
noncomputable def caiFuNumericPairChordProgram
    (binaryLabel : ℕ) :
    Program (NumericCode × PairChordRowControls) NumericCode
      Input_booleanCSPCaiFuOrderedNumericChord numericCodeBitEncoding := by
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedNumericChord numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Control
  let controls : Program _ PairChordRowControls Input_booleanCSPCaiFuOrderedNumericChord Control :=
    projectSecond numericCodeBitEncoding Control
  let edgeCount : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericChord Sides).comp code
  let sides : Program _ (List NumericRow × List NumericRow) Input_booleanCSPCaiFuOrderedNumericChord
      Sides := (projectSecond N_booleanCSPCaiFuOrderedNumericChord Sides).comp code
  let right : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedNumericChord LR :=
    (projectSecond LR LR).comp sides
  let two : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord := constant Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord 2
  let newCount : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord :=
    add.comp (edgeCount.fanout two)
  let newLeft := caiFuNumericPairChordLeftRowsProgram
  let label : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord := constant Input_booleanCSPCaiFuOrderedNumericChord N_booleanCSPCaiFuOrderedNumericChord binaryLabel
  let first : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedNumericChord LN_booleanCSPCaiFuOrderedNumericChord :=
    (singletonFramedList N_booleanCSPCaiFuOrderedNumericChord).comp edgeCount
  let second : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedNumericChord LN_booleanCSPCaiFuOrderedNumericChord :=
    (singletonFramedList N_booleanCSPCaiFuOrderedNumericChord).comp (successor.comp edgeCount)
  let ports : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedNumericChord LN_booleanCSPCaiFuOrderedNumericChord :=
    (appendFramedList N_booleanCSPCaiFuOrderedNumericChord).comp (first.fanout second)
  let newRow : Program _ NumericRow Input_booleanCSPCaiFuOrderedNumericChord R_booleanCSPCaiFuOrderedNumericChord := label.fanout ports
  let newRight : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedNumericChord LR :=
    (appendFramedList R_booleanCSPCaiFuOrderedNumericChord).comp
      (right.fanout ((singletonFramedList R_booleanCSPCaiFuOrderedNumericChord).comp newRow))
  exact newCount.fanout (newLeft.fanout newRight)

/-- The pair chord program adds two edges and the chord rows to a numeric code. -/
@[simp] theorem caiFuNumericPairChordProgram_run
    (binaryLabel : ℕ) (code : NumericCode)
    (controls : PairChordRowControls) :
    (caiFuNumericPairChordProgram binaryLabel).run
      (code, controls) =
      (code.1 + 2,
        (caiFuNumericPairChordLeftRowsProgram.run
          (code, controls),
          code.2.2 ++
            [(binaryLabel, [code.1, code.1 + 1])])) := by
  simp [caiFuNumericPairChordProgram]

/-- The new stateful numeric update has the exact output of the
previous one-step RawCode writer on every typed input. -/
theorem caiFuNumericPairChordProgram_toNumeric
    (binaryLabel : ℕ) (base : RawCode)
    (controls : PairChordRowControls) :
    (caiFuNumericPairChordProgram binaryLabel).run
      (base.toNumeric, controls) =
      (caiFuDoubleOnePairChordNumericProgram binaryLabel).run
        (base, controls) := by
  rcases controls with ⟨firstRow, firstPort, secondRow, secondPort⟩
  simp [caiFuNumericPairChordProgram_run,
    caiFuNumericPairChordLeftRowsProgram_run,
    caiFuDoubleOnePairChordNumericProgram_run,
    caiFuPairChordLeftRowsProgram_run, RawCode.toNumeric]

end SymPlGH.Bridge
