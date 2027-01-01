module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordRowsProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowsProgram
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram

/-!
# Complete paid labelled left rows for a parity pair chord

Two nested, source-paid row insertions produce the exact ordered
left rows of the physical pair chord, including their original labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram := natBitEncoding
abbrev R_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuDoubleOnePairChordLeftRowsProgram.LR := listBitEncoding R_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram
open BooleanCSPCaiFuDoubleOnePairChordLeftRowsProgram
abbrev BooleanCSPCaiFuDoubleOnePairChordLeftRowsProgram.Sides := prodBitEncoding LR LR
abbrev Input_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram := prodBitEncoding rawCodeBitEncoding
  pairChordRowControlsBitEncoding

/-- The program printing the labelled left rows of a parity pair chord. -/
noncomputable def caiFuPairChordLeftRowsProgram :
    Program (RawCode × PairChordRowControls) (List NumericRow)
      Input_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram LR := by
  let I := Input_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram
  let raw : Program _ RawCode I rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding pairChordRowControlsBitEncoding
  let controls : Program _ PairChordRowControls I
      pairChordRowControlsBitEncoding :=
    projectSecond rawCodeBitEncoding pairChordRowControlsBitEncoding
  let numeric : Program _ NumericCode I numericCodeBitEncoding :=
    Gaussian.rawCodeToNumericProgram.comp raw
  let edgeCount : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram Sides).comp numeric
  let sides : Program _ (List NumericRow × List NumericRow) I Sides :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram Sides).comp numeric
  let rows : Program _ (List NumericRow) I LR :=
    (projectFirst LR LR).comp sides
  let firstRow : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram))).comp controls
  let tail₁ : Program _ (ℕ × (ℕ × ℕ)) I
      (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram)) :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram))).comp controls
  let firstPort : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram)).comp tail₁
  let tail₂ : Program _ (ℕ × ℕ) I (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram) :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram (prodBitEncoding N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram)).comp tail₁
  let secondRow : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram :=
    (projectFirst N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram).comp tail₂
  let secondPort : Program _ ℕ I N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram :=
    (projectSecond N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram N_booleanCSPCaiFuDoubleOnePairChordLeftRowsProgram).comp tail₂
  let first := caiFuPairChordNumericRowInsertProgram.comp
    (firstRow.fanout (firstPort.fanout (edgeCount.fanout rows)))
  exact caiFuPairChordNumericRowInsertProgram.comp
    (secondRow.fanout
      (secondPort.fanout ((successor.comp edgeCount).fanout first)))

/-- The pair chord left rows program computes the left rows with the two chord ports attached. -/
@[simp] theorem caiFuPairChordLeftRowsProgram_run
    (base : RawCode)
    (firstRow firstPort secondRow secondPort : ℕ) :
    caiFuPairChordLeftRowsProgram.run
      (base, (firstRow, (firstPort, (secondRow, secondPort)))) =
      caiFuPairChordNumericRowInsertProgram.run
        (secondRow, (secondPort, (base.edgeCount + 1,
          caiFuPairChordNumericRowInsertProgram.run
            (firstRow, (firstPort, (base.edgeCount,
              base.left.map Row.toNumeric)))))) := by
  simp [caiFuPairChordLeftRowsProgram, RawCode.toNumeric]

private theorem pairChordInsertRow_toNumeric
    {e : ℕ} (rows : List (Row e))
    (row : Fin rows.length) (after : ℕ) (edge : Fin e) :
    (pairChordInsertRow rows row after edge).map Row.toNumeric =
      (rows.map Row.toNumeric).set row.val
        ((rows.get row).label,
          ((rows.get row).ports.map Fin.val).insertIdx
            (after + 1) edge.val) := by
  simp [pairChordInsertRow, List.map_set, List.map_insertIdx,
    Row.toNumeric, List.get_eq_getElem]

/-- For named distinct rows, the paid complete labelled left-row
writer is exactly the physical RawCode left shore. -/
theorem PairChordSelectedRows.caiFuPairChordLeftRowsProgram_exact
    {base : RawCode} (sites : PairChordSelectedRows base) :
    caiFuPairChordLeftRowsProgram.run
      (base, (sites.firstRow.val,
        (sites.firstPort.val,
          (sites.secondRow.val, sites.secondPort.val)))) =
      sites.rawCode.left.map Row.toNumeric := by
  let oldRows := base.left.map Row.toNumeric
  let firstRows := oldRows.set sites.firstRow.val
    ((base.left.get sites.firstRow).label,
      ((base.left.get sites.firstRow).ports.map Fin.val).insertIdx
        (sites.firstPort.val + 1) base.edgeCount)
  have hfirstRow : sites.firstRow.val < oldRows.length := by
    simp [oldRows]
  have hfirstPort : sites.firstPort.val <
      (oldRows[sites.firstRow.val]).2.length := by
    simp [oldRows, Row.toNumeric, List.getElem_map]
  have hfirst := caiFuPairChordNumericRowInsertProgram_exact
    sites.firstRow.val sites.firstPort.val base.edgeCount oldRows
    hfirstRow hfirstPort
  have hfirstEq :
      caiFuPairChordNumericRowInsertProgram.run
        (sites.firstRow.val, (sites.firstPort.val,
          (base.edgeCount, oldRows))) = firstRows := by
    simpa [firstRows, oldRows, List.getElem_map,
      Row.toNumeric] using hfirst
  have hsecondRow : sites.secondRow.val < firstRows.length := by
    simp [firstRows, oldRows]
  have hsecondPort : sites.secondPort.val <
      (firstRows[sites.secondRow.val]).2.length := by
    have hne : sites.firstRow.val ≠ sites.secondRow.val := by
      intro h
      exact sites.differentRows (Fin.ext h)
    simp [firstRows, oldRows, List.getElem_set_of_ne hne,
      List.getElem_map, Row.toNumeric]
  rw [caiFuPairChordLeftRowsProgram_run, hfirstEq,
    caiFuPairChordNumericRowInsertProgram_exact
      sites.secondRow.val sites.secondPort.val
      (base.edgeCount + 1) firstRows hsecondRow hsecondPort]
  change firstRows.set sites.secondRow.val
    ((firstRows[sites.secondRow.val]).1,
      (firstRows[sites.secondRow.val]).2.insertIdx
        (sites.secondPort.val + 1) (base.edgeCount + 1)) = _
  unfold PairChordSelectedRows.rawCode PairChordSelectedRows.extendedLeftRows
  rw [pairChordInsertRow_toNumeric, pairChordInsertRow_toNumeric]
  have hne : sites.firstRow.val ≠ sites.secondRow.val := by
    intro h
    exact sites.differentRows (Fin.ext h)
  simp [firstRows, oldRows, pairChordLiftedLeftRows,
    pairChordInsertRow, Row.toNumeric,
    List.getElem_set_of_ne hne,
    pairChordOldEdge, pairChordFirstEdge, pairChordSecondEdge,
    Function.comp_def]
  rfl

end SymPlGH.Bridge
