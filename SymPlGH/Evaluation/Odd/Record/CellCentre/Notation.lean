module

public import Mathlib
public import SymPlGH.Util.KernelTerms

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellCentre`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellCentre` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.RNatCell.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eBY

set_option hygiene false in
/-- `eBY` abbreviates a term built from `BimCat.centralUnit`. -/
scoped notation "eBY" => BimCat.centralUnit (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eBY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SZm_SJm

set_option hygiene false in
/-- `SJm m` abbreviates a term built from `Y.jCutWordCode`. -/
scoped notation "SJm" m:max => (Y.jCutWordCode Dm n h hs).codeR.compressPass Dd.v
  (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)

set_option hygiene false in
/-- `SZm m` abbreviates `passWc Y (zWordCode Y) (centreLetterPasses Y) m`. -/
scoped notation "SZm" m:max => passWc Y (zWordCode Y) (centreLetterPasses Y) m

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SZm_SJm

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CentresOneY

set_option hygiene false in
/-- `CentresOneY` abbreviates a term built from `cellHostCentresOne`. -/
scoped notation "CentresOneY" => cellHostCentresOne Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CentresOneY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NZ

set_option hygiene false in
/-- `NZ` abbreviates a term built from `openedNewCodes`. -/
scoped notation "NZ" => openedNewCodes (cellCodes Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp))) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHS_RVS

set_option hygiene false in
/-- `RHS` abbreviates a term built from `srcMat`. -/
scoped notation "RHS" => srcMat D (Charged.keptGradeOf period (Charged.chargeOf period
  (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))

set_option hygiene false in
/-- `RVS` abbreviates a term built from `srcMat`. -/
scoped notation "RVS" => srcMat D (Charged.keptGradeOf period (Charged.chargeOf period
  (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHS_RVS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.oldW_tupO

set_option hygiene false in
/-- `oldW` abbreviates `CopyFrame.oldWord N.τ Y.O.sort`. -/
scoped notation "oldW" => CopyFrame.oldWord N.τ Y.O.sort

set_option hygiene false in
/-- `tupO` abbreviates `CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort`. -/
scoped notation "tupO" => CopyFrame.tupWord S.outer N.G N.mixed Y.O.sort

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.oldW_tupO

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WI_cellCentre

set_option hygiene false in
/-- `WI` abbreviates `WordIdx (X.adjoinWireDatum E false).letterDim`. -/
scoped notation "WI" => WordIdx (X.adjoinWireDatum E false).letterDim

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WI_cellCentre

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NW

set_option hygiene false in
/-- `NW` abbreviates `FrameChain.newWord S.outer N.G N.mixed Cd`. -/
scoped notation "NW" => FrameChain.newWord S.outer N.G N.mixed Cd

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.OW

set_option hygiene false in
/-- `OW` abbreviates `oldWord N.τ Y.O.sort`. -/
scoped notation "OW" => oldWord N.τ Y.O.sort

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.OW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hFZ

set_option hygiene false in
open scoped «NZ» in
/-- `hFZ` abbreviates a term built from `centreCopyField_zWord`. -/
scoped notation "hFZ" => centreCopyField_zWord (NZ) R' X E hK hL hR hO (zs := RNatSort.centre) (hZ := rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hFZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JL_scL_etc

set_option hygiene false in
/-- `scL` abbreviates `Y.cellSorts Hg Hz J.comp`. -/
scoped notation "scL" => Y.cellSorts Hg Hz J.comp

set_option hygiene false in
/-- `DtL` abbreviates `cellCodes Y (Y.sortsLeftD hper (scL) kc Dd)`. -/
scoped notation "DtL" => cellCodes Y (Y.sortsLeftD hper (scL) kc Dd)

set_option hygiene false in
/-- `JL` abbreviates `J`. -/
scoped notation "JL" => J

set_option hygiene false in
/-- `KJL` abbreviates `Y.jCutWordCode (JL).Dm (JL).n (JL).h (JL).hs`. -/
scoped notation "KJL" => Y.jCutWordCode (JL).Dm (JL).n (JL).h (JL).hs

set_option hygiene false in
/-- `kgW` abbreviates a term built from `Charged.keptGradeOf`. -/
scoped notation "kgW" => Charged.keptGradeOf period (Charged.chargeOf period
  (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JL_scL_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MDL

set_option hygiene false in
open scoped JL_scL_etc in
/-- `MDL` abbreviates a term built from `Y.cellJZCutPushD`. -/
scoped notation "MDL" => Y.cellJZCutPushD (JL).Dm (JL).n (JL).h (JL).hs (JL).hE (k := kc 0) (kterm% (Dd 0))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MDL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZY

set_option hygiene false in
/-- `ZY` abbreviates `K`. -/
scoped notation "ZY" => K

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtK

set_option hygiene false in
/-- `DtK` abbreviates a term built from `t`. -/
scoped notation "DtK" => fun t => (cellLeftOpenedCode Y (Kf t) (Pwf t) hper (Hdf t)).toOpenedCode Y.M Y.conj Y.keep
  Y.xfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DtK

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HC

set_option hygiene false in
/-- `HC` abbreviates a term built from `cell_lastTwo`. -/
scoped notation "HC" => cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vL

set_option hygiene false in
/-- `vL h h'` abbreviates `(hF.vec h h').choose`. -/
scoped notation "vL " h:max h':max => (hF.vec h h').choose

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wU

set_option hygiene false in
/-- `wU` abbreviates `cellWord Y N R' X E U`. -/
scoped notation "wU" => cellWord Y N R' X E U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RNY_RAY_etc

set_option hygiene false in
/-- `RAY` abbreviates `realNatAt Y N R' X E hK hO`. -/
scoped notation "RAY" => realNatAt Y N R' X E hK hO

set_option hygiene false in
/-- `RNY` abbreviates `realNat Y N R' X E hK hO`. -/
scoped notation "RNY" => realNat Y N R' X E hK hO

set_option hygiene false in
/-- `cweY` abbreviates `cellWordEquiv Y N R' X E`. -/
scoped notation "cweY" => cellWordEquiv Y N R' X E

set_option hygiene false in
/-- `jSrcY` abbreviates `jSrc Y N R' X E`. -/
scoped notation "jSrcY" => jSrc Y N R' X E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RNY_RAY_etc
