module

public import Mathlib

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellPin`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellPin` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.RNatCell.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.V0

set_option hygiene false in
/-- `V0` abbreviates `cellWordAtPair Y.M Y.O (cellPair₀ Y) V`. -/
scoped notation "V0" => cellWordAtPair Y.M Y.O (cellPair₀ Y) V

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.V0

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DbY

set_option hygiene false in
/-- `DbY` abbreviates a term built from `baseFrameData`. -/
scoped notation "DbY" => baseFrameData (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M)) (shoreFine Y.M Y.xfer
  (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DbY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PPY_cellPin

set_option hygiene false in
/-- `PPY` abbreviates a term built from `Fin`. -/
scoped notation "PPY" => Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PPY_cellPin

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY_cellPin

set_option hygiene false in
/-- `FObjY` abbreviates a term built from `Detectors.Alpha.lobj`. -/
scoped notation "FObjY" => Detectors.Alpha.lobj (D := famExt Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y))
  (S := famSides Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y))
  (side := id) (famVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY_cellPin

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ewY

set_option hygiene false in
/-- `ewY` abbreviates `local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep`. -/
scoped notation "ewY" => local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ewY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LfB

set_option hygiene false in
/-- `LfB a b` abbreviates a term built from `Fine.liftLeft`. -/
scoped notation "LfB" a:max b:max => Fine.liftLeft (cellAppendEquiv Y (cellWv Y) (cellW Y))
    (passageBlock (cellPairPassMat Y (cellWv Y)) a b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LfB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eI_emb

set_option hygiene false in
/-- `eI` abbreviates `Y.sortsCoordsD hper sc kc Dd`. -/
scoped notation "eI" => Y.sortsCoordsD hper sc kc Dd

set_option hygiene false in
/-- `emb` abbreviates `fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb`. -/
scoped notation "emb" => fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eI_emb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw_cellPin

set_option hygiene false in
/-- `cw` abbreviates `keptPalWord D period`. -/
scoped notation "cw" => keptPalWord D period

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw_cellPin

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrY_fullY_etc

set_option hygiene false in
/-- `CrY` abbreviates a term built from `cellPlacement`. -/
scoped notation "CrY" => (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).familyRanges Y.xfer Y.roots
  C Y.conj Y.keep

set_option hygiene false in
/-- `fullY` abbreviates a term built from `cellPlacement`. -/
scoped notation "fullY" => (cellPlacement Y (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).familyRanges_full Y.xfer
  Y.roots C Y.conj Y.keep

set_option hygiene false in
open scoped «ewY» in
/-- `WFPY` abbreviates a term built from `CrY`. -/
scoped notation "WFPY" => (CrY).adjoinWireFramePlacement (fullY) (ewY) Cd R' X E false C Y.positive

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrY_fullY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BRL

set_option hygiene false in
/-- `BRL j` abbreviates a term built from `passageBlock`. -/
scoped notation "BRL" j:max => passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
    j).pass (Sum.inl true)) (copiedPt S true) t.2 *
  passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl false))
    (copiedPt S false) t.1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BRL
