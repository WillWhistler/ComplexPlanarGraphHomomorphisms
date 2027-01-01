module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordNestedInsertionProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowReadout

/-!
# Costed physical variable rows after one pair chord

The writer reads an edge count and complete numeric variable rows,
then applies two source-paid row insertions from four encoded position
numbers. On named sites it prints exactly the left rows of the literal
pair-chord raw code.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPairChordRowsProgram := natBitEncoding
abbrev L_booleanCSPPairChordRowsProgram := listBitEncoding N_booleanCSPPairChordRowsProgram
abbrev BooleanCSPPairChordRowsProgram.LL := listBitEncoding L_booleanCSPPairChordRowsProgram
open BooleanCSPPairChordRowsProgram

/-- The row controls of a pair chord: four numbers. -/
abbrev PairChordRowControls := ℕ × (ℕ × (ℕ × ℕ))
/-- The bit encoding of `PairChordRowControls`. -/
abbrev pairChordRowControlsBitEncoding : BitEncoding PairChordRowControls :=
  prodBitEncoding N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram))

/-- The input of the row writer: the numbered variable rows and the row controls. -/
abbrev PairChordRowsInput := (ℕ × List (List ℕ)) × PairChordRowControls
/-- The bit encoding of `PairChordRowsInput`. -/
abbrev pairChordRowsInputBitEncoding : BitEncoding PairChordRowsInput :=
  prodBitEncoding (prodBitEncoding N_booleanCSPPairChordRowsProgram LL) pairChordRowControlsBitEncoding

/-- The program writing the variable rows after one pair chord. -/
noncomputable def pairChordRowsProgram :
    Program PairChordRowsInput (List (List ℕ))
      pairChordRowsInputBitEncoding LL := by
  let B := prodBitEncoding N_booleanCSPPairChordRowsProgram LL
  let C := pairChordRowControlsBitEncoding
  let I := pairChordRowsInputBitEncoding
  let source : Program _ (ℕ × List (List ℕ)) I B :=
    projectFirst B C
  let controls : Program _ PairChordRowControls I C :=
    projectSecond B C
  let edgeCount : Program _ ℕ I N_booleanCSPPairChordRowsProgram := (projectFirst N_booleanCSPPairChordRowsProgram LL).comp source
  let rows : Program _ (List (List ℕ)) I LL :=
    (projectSecond N_booleanCSPPairChordRowsProgram LL).comp source
  let firstRow : Program _ ℕ I N_booleanCSPPairChordRowsProgram :=
    (projectFirst N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram))).comp controls
  let tail₁ : Program _ (ℕ × (ℕ × ℕ)) I
      (prodBitEncoding N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram)) :=
    (projectSecond N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram))).comp controls
  let firstPort : Program _ ℕ I N_booleanCSPPairChordRowsProgram :=
    (projectFirst N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram)).comp tail₁
  let tail₂ : Program _ (ℕ × ℕ) I (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram) :=
    (projectSecond N_booleanCSPPairChordRowsProgram (prodBitEncoding N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram)).comp tail₁
  let secondRow : Program _ ℕ I N_booleanCSPPairChordRowsProgram := (projectFirst N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram).comp tail₂
  let secondPort : Program _ ℕ I N_booleanCSPPairChordRowsProgram := (projectSecond N_booleanCSPPairChordRowsProgram N_booleanCSPPairChordRowsProgram).comp tail₂
  let first := nestedInsertAfterProgram.comp
    (firstRow.fanout (firstPort.fanout (edgeCount.fanout rows)))
  exact nestedInsertAfterProgram.comp
    (secondRow.fanout
      (secondPort.fanout ((successor.comp edgeCount).fanout first)))

/-- The rows program inserts the two chord edges into the selected rows. -/
@[simp] theorem pairChordRowsProgram_run
    (edgeCount : ℕ) (rows : List (List ℕ))
    (firstRow firstPort secondRow secondPort : ℕ) :
    pairChordRowsProgram.run
      ((edgeCount, rows), (firstRow, (firstPort, (secondRow, secondPort)))) =
    nestedInsertAfterProgram.run
      (secondRow, (secondPort, (edgeCount + 1,
        nestedInsertAfterProgram.run
          (firstRow, (firstPort, (edgeCount, rows)))))) := by
  rfl

end SymPlGH.Bridge
