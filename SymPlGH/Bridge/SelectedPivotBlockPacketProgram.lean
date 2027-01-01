module

public import SymPlGH.Bridge.FixedTargetFeatureRowProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed selected pivot block and target row

The input supplies literal accepted-sample feature rows and binary
positions of designated pivots. A standard-TM2 selector extracts the
accepted-sample by pivot block. The fixed target matrix's complete
feature row is produced by the source-paid target machine,
then selected at the same positions. The compact state and its
sample-row writer are separate inputs to this kernel.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- Select a row of field entries at supplied binary positions.
Out-of-range positions yield the fixed-field zero, making the
program total on arbitrary encoded inputs. -/
noncomputable def selectFieldPivotRowProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × List P.K) (List P.K)
      (prodBitEncoding
        (listBitEncoding natBitEncoding)
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) :=
  (retainedWordRow
    ((selectFramedListGetD P.bitEncoding (0 : P.K)).comp
      (swapProduct (listBitEncoding P.bitEncoding)
        natBitEncoding))).comp
      (swapProduct (listBitEncoding natBitEncoding)
        (listBitEncoding P.bitEncoding))

/-- The pivot row program reads a row at the selected positions. -/
@[simp] theorem selectFieldPivotRowProgram_run
    {d : ℕ} (P : Presentation d)
    (positions : List ℕ) (row : List P.K) :
    (selectFieldPivotRowProgram P).run
      (positions, row) =
        positions.map (fun index => row[index]?.getD 0) := by
  simp [selectFieldPivotRowProgram]

/-- The accepted-sample by designated-pivot matrix, serialized as
rows of fixed-field values. -/
noncomputable def selectFieldPivotBlockProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × List (List P.K))
      (List (List P.K))
      (prodBitEncoding
        (listBitEncoding natBitEncoding)
        (listBitEncoding (listBitEncoding P.bitEncoding)))
      (listBitEncoding (listBitEncoding P.bitEncoding)) :=
  retainedWordRow (selectFieldPivotRowProgram P)

/-- The pivot block program reads each row at the selected positions. -/
@[simp] theorem selectFieldPivotBlockProgram_run
    {d : ℕ} (P : Presentation d)
    (positions : List ℕ) (rows : List (List P.K)) :
    (selectFieldPivotBlockProgram P).run
      (positions, rows) =
        rows.map (fun row =>
          positions.map (fun index => row[index]?.getD 0)) := by
  simp [selectFieldPivotBlockProgram]

/-- Serialize both selected data items from literal full sample and
target rows. The same pivot-position list feeds both selectors. -/
noncomputable def selectedPivotBlockPacketProgram
    {d : ℕ} (P : Presentation d) :
    Program (List ℕ × (List (List P.K) × List P.K))
      (List (List P.K) × List P.K)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (prodBitEncoding
          (listBitEncoding (listBitEncoding P.bitEncoding))
          (listBitEncoding P.bitEncoding)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding)) := by
  let V := listBitEncoding natBitEncoding
  let R := listBitEncoding P.bitEncoding
  let M := listBitEncoding R
  let Pair := prodBitEncoding M R
  let positions := projectFirst V Pair
  let data := projectSecond V Pair
  let samples := (projectFirst M R).comp data
  let target := (projectSecond M R).comp data
  let block := (selectFieldPivotBlockProgram P).comp
    (positions.fanout samples)
  let values := (selectFieldPivotRowProgram P).comp
    (positions.fanout target)
  exact block.fanout values

/-- The selected pivot block program writes the selected pivot block. -/
@[simp] theorem selectedPivotBlockPacketProgram_run
    {d : ℕ} (P : Presentation d)
    (positions : List ℕ)
    (sampleRows : List (List P.K))
    (targetRow : List P.K) :
    (selectedPivotBlockPacketProgram P).run
      (positions, (sampleRows, targetRow)) =
        (sampleRows.map (fun row =>
            positions.map (fun index => row[index]?.getD 0)),
          positions.map (fun index =>
            targetRow[index]?.getD 0)) := by
  simp [selectedPivotBlockPacketProgram]

/-- Complete source-paid selector with the fixed target's feature row
computed internally. The supplied sample rows and pivot indices pay
for their own physical size; no compact-state runtime is claimed. -/
noncomputable def fixedTargetSelectedPivotPacketProgram
    {d : ℕ} (P : Presentation d)
    {X : Type} [Fintype X] [DecidableEq X]
    (B : Matrix X X P.K) :
    Program (ℕ × (List ℕ × List (List P.K)))
      (List (List P.K) × List P.K)
      (prodBitEncoding unaryNatBitEncoding
        (prodBitEncoding
          (listBitEncoding natBitEncoding)
          (listBitEncoding (listBitEncoding P.bitEncoding))))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        (listBitEncoding P.bitEncoding)) := by
  let U := unaryNatBitEncoding
  let V := listBitEncoding natBitEncoding
  let R := listBitEncoding P.bitEncoding
  let M := listBitEncoding R
  let Tail := prodBitEncoding V M
  let degree := projectFirst U Tail
  let data := projectSecond U Tail
  let positions := (projectFirst V M).comp data
  let samples := (projectSecond V M).comp data
  let target := (canonicalFixedTargetFeatureRowProgram P B).comp
    degree
  exact (selectedPivotBlockPacketProgram P).comp
    (positions.fanout (samples.fanout target))

end SymPlGH.Bridge
