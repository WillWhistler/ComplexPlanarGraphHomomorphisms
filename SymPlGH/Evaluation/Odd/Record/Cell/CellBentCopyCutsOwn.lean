module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyCutsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostCross
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentre
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTrD
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopy
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy cut data of the copies of the centre at the cell's own codes (Section 15)

Lemmas 15.16 and 15.17.

At the cell's own codes, at every record frame, the copies of the centre at the uncut host have copy cut data with
the block dimension of the host (`rnatBentCopyCuts`, `RNatBentCopyCuts`): the copies are opened bimodule maps
(`obimod_centreCopy_cell`) passing the passages of the realized uncut host through the wire letters
(`cellWirePass₀_whole_centreCopy`), hence its crossing (`wholeHost_centreCopy_cross`); their supports cut every letter
(`wholeHost_centreSupp_letter`); they are central for the realized product (`wholeHost_centreCopy_central`) and their
copy cuts have the trace of their supports (`cellCopy_trD`); `centreCopy_copyCutData_cell` assembles the data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)

open scoped RNatCell.Notation.NO_3

set_option hygiene false in
local notation "EO" => H.refinedExtended HL LR

set_option maxHeartbeats 1500000 in
/-- **The copy cut data of the copies of the centre at the cell's own codes** (Section 15): at every
record frame, the copies of the centre at the uncut host with their supports scaled to the unit of
the host. -/
theorem rnatBentCopyCuts : RNatBentCopyCuts := by
  intro q P Rp D s C _hs finite _hroots pair _ _ S cell Lc L J own _hcodes hper Hz hLz Cd k' R' X hmem H HL LR _hHA
    _hcnt hK hO hR hE _hav _hsupp hN hNe hNm hNu hZ _hcore
  have hper1 : 1 < 2 ^ s := lt_trans one_lt_two hper
  have hF := RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell Lc) L) R' X (H.refinedExtended HL LR) hK hE
    hR hO (zs := RNatSort.centre) (hZ := hZ)
  have hc : ∀ j, (X.adjoinWireDatum (H.refinedExtended HL LR) false).OBimod
      (X.adjoinWireDatum_laws (H.refinedExtended HL LR) false)
      (RNatCell.centreCopy (H.refinedExtended HL LR) hK hO hF (RNatCell.cellBlockRoot cell X) j) := fun j =>
    own.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => by
      have hLc := h.2
      subst hLc
      kernel_exact kapp% (RNatCell.obimod_centreCopy_sortsLeftD cell L R' X (H.refinedExtended HL LR) hK hO) hF
        (RNatCell.cellBlockRoot cell X) j
  have hSself := RNatCell.cellBent_hostSelf cell (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.letterHostPass_hostLetterPassesWhole cell)
  have hXb := RNatCell.obimod_cellWireCross₀ cell (NO) R' X (EO) hK hO (RNatCell.wholeHostCode cell)
    (RNatCell.hostLetterPassesWhole cell) (RNatCell.cellSrcUL cell X) hN hper1
    (RNatCell.cellSrcU_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1)
    (RNatCell.cellSrcU_dual_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1) (RNatCell.cellSrcUL_emb cell X)
    hNe
  have hpassW := RNatCell.cellWirePass₀_whole_centreCopy cell _ L R' RNatSort.centre hZ X (EO) hK hO
    (RNatCell.cellSrcUL cell X) hper Hz hLz hF (RNatCell.cellBlockRoot cell X) hc
  have hcross := fun j => RNatCell.wholeHost_centreCopy_cross cell (NO) R' X (EO) hK hO
    (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.cellSrcUL cell X) hF hNe hN hper1
    (RNatCell.cellSrcU_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1)
    (RNatCell.cellSrcU_dual_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1)
    (RNatCell.cellSrcUL_emb cell X) hc hpassW j
  have hletter := fun j a => RNatCell.wholeHost_centreSupp_letter cell (NO) R' X (EO) hK hO
    (RNatCell.hostLetterPassesWhole cell) (RNatCell.cellSrcUL cell X)
    hF hNe hNu hN hper1
    (RNatCell.cellSrcU_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1)
    (RNatCell.cellSrcU_dual_hom cell (cellPlacement cell (cellCodes cell Lc) L) hper1) (RNatCell.cellSrcU_unitary cell)
    (RNatCell.cellSrcUL_emb cell X) hc hpassW j a
  have hcen := fun j => RNatCell.wholeHost_centreCopy_central cell (NO) R' X (EO) hK hO
    (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.cellSrcUL cell X) hF hSself hNe hNm hNu hXb hc hcross j
  have htr := fun j => RNatCell.cellCopy_trD cell (NO) R' X (EO) hK hO hNm hNu (hc j)
    (RNatCell.wholeHost_centreCopy_norm cell (NO) R' X (EO) hK hO hF hNu hc j)
  intro i
  exact RNatCell.centreCopy_copyCutData_cell cell (NO) R' X (EO) hK hO (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.cellSrcUL cell X) hE hF hSself hNe hNm hNu hXb hc hcen hcross hletter htr i

end SymPlGH.Evaluation.Odd.Record
