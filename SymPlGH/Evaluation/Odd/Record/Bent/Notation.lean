module

public import Mathlib
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Bent`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Bent` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.AtC

set_option hygiene false in
/-- `AtC c` abbreviates a term built from `WireCell.lifts`. -/
scoped notation "AtC" c:max =>
  ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c

end SymPlGH.Evaluation.Odd.Record.Notation.AtC

namespace SymPlGH.Evaluation.Odd.Record.Notation.atC

set_option hygiene false in
/-- `atC c` abbreviates a term built from `WireCell.lifts`. -/
scoped notation "atC" c:max => ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC)
  (Set.range wemb)).IsAtom c

end SymPlGH.Evaluation.Odd.Record.Notation.atC

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFPB

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendAdjoinFramePlacement`. -/
scoped notation "WFPB" => Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false

end SymPlGH.Evaluation.Odd.Record.Notation.WFPB

namespace SymPlGH.Evaluation.Odd.Record.Notation.SAB

set_option hygiene false in
/-- `SAB` abbreviates a term built from `WireCell.lifts`. -/
scoped notation "SAB" => ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb))

end SymPlGH.Evaluation.Odd.Record.Notation.SAB

namespace SymPlGH.Evaluation.Odd.Record.Notation.WTR_WTL

set_option hygiene false in
/-- `WTL v` abbreviates `B.Cw.vacua.wholeTurnedL B.bp B.ξ v B.hH`. -/
scoped notation "WTL" v:max => B.Cw.vacua.wholeTurnedL B.bp B.ξ v B.hH

set_option hygiene false in
/-- `WTR v` abbreviates `B.Cw.vacua.wholeTurnedR B.bp B.ξ v B.hH`. -/
scoped notation "WTR" v:max => B.Cw.vacua.wholeTurnedR B.bp B.ξ v B.hH

end SymPlGH.Evaluation.Odd.Record.Notation.WTR_WTL

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ib

set_option hygiene false in
/-- `Ib` abbreviates `X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws`. -/
scoped notation "Ib" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

end SymPlGH.Evaluation.Odd.Record.Notation.Ib

namespace SymPlGH.Evaluation.Odd.Record.Notation.PosEY

set_option hygiene false in
/-- `PosEY` abbreviates a term built from `cellPosE`. -/
scoped notation "PosEY" => cellPosE cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

end SymPlGH.Evaluation.Odd.Record.Notation.PosEY

namespace SymPlGH.Evaluation.Odd.Record.Notation.HostYc_AZJ

set_option hygiene false in
/-- `AZJ` abbreviates a term built from `j`. -/
scoped notation "AZJ" => (fun j => RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hwZ
  ((RNatCell.zWordCode cell).a / (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
    chartUnitScale (Fin q) pair.leftSupport)) (RNatCell.zWordCode cell).eOf j)

set_option hygiene false in
/-- `HostYc` abbreviates a term built from `cellLastHostN`. -/
scoped notation "HostYc" => cellLastHostN cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
    cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw cell.symm

end SymPlGH.Evaluation.Odd.Record.Notation.HostYc_AZJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.W1

set_option hygiene false in
/-- `W1` abbreviates `wireListWord Y [false]`. -/
scoped notation "W1" => wireListWord Y [false]

end SymPlGH.Evaluation.Odd.Record.Notation.W1

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc_bent

set_option hygiene false in
/-- `Ib` abbreviates `X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws`. -/
scoped notation "Ib" => X.fusedInputsSys (E).srt (E).rs (E).readerL (E).readerLaws

set_option hygiene false in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWireSys (E).srt (E).rs (E).readerL false)

set_option hygiene false in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (E).srt (E).rs (E).readerL)
  (X.fusedWire_lawsSys (E).srt (E).rs (E).readerL false)

end SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc_bent

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rwb_lawsb

set_option hygiene false in
open scoped Ib_Wb_etc_bent in
/-- `Rwb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rwb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped Ib_Wb_etc_bent in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.Notation.Rwb_lawsb

namespace SymPlGH.Evaluation.Odd.Record.Notation.wW_dW_etc

set_option hygiene false in
open scoped Rwb_lawsb in
/-- `wW` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wW" => (RecordDatum.wire (R := X.fusedDatum (E)) : Fin (Rwb).letters)

set_option hygiene false in
open scoped Rwb_lawsb in
/-- `dW` abbreviates `((Rwb).dual wW : Fin (Rwb).letters)`. -/
scoped notation "dW" => ((Rwb).dual wW : Fin (Rwb).letters)

set_option hygiene false in
open scoped Rwb_lawsb in
/-- `HW` abbreviates a term built from `dW`. -/
scoped notation "HW" => [dW, (Rwb).dual dW, dW, (Rwb).dual dW, dW, (Rwb).dual dW, dW, (Rwb).dual dW]

end SymPlGH.Evaluation.Odd.Record.Notation.wW_dW_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.κf

set_option hygiene false in
open scoped Rwb_lawsb in
/-- `κf c` abbreviates a term built from `Y`. -/
scoped notation "κf" c:max => fun Y : RecordDatum.WordCat (lawsb) =>
  Chains.unitLeft (RecordDatum.wordCentral (lawsb) (hzl c).1) Y

end SymPlGH.Evaluation.Odd.Record.Notation.κf

namespace SymPlGH.Evaluation.Odd.Record.Notation.Wb

set_option hygiene false in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

end SymPlGH.Evaluation.Odd.Record.Notation.Wb

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rb

set_option hygiene false in
open scoped «Ib» «Wb» in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

end SymPlGH.Evaluation.Odd.Record.Notation.Rb

namespace SymPlGH.Evaluation.Odd.Record.Notation.NCD

set_option hygiene false in
/-- `NCD` abbreviates a term built from `openedNewCodes`. -/
scoped notation "NCD" => openedNewCodes (cellCodes cell (cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd)) L

end SymPlGH.Evaluation.Odd.Record.Notation.NCD

namespace SymPlGH.Evaluation.Odd.Record.Notation.RL

set_option hygiene false in
/-- `RL` abbreviates `X.adjoinWireDatum_laws E false`. -/
scoped notation "RL" => X.adjoinWireDatum_laws E false

end SymPlGH.Evaluation.Odd.Record.Notation.RL

namespace SymPlGH.Evaluation.Odd.Record.Notation.ND

set_option hygiene false in
/-- `ND` abbreviates `openedNewCodes (cellCodes cell Lc) L`. -/
scoped notation "ND" => openedNewCodes (cellCodes cell Lc) L

end SymPlGH.Evaluation.Odd.Record.Notation.ND

namespace SymPlGH.Evaluation.Odd.Record.Notation.AtC_2

set_option hygiene false in
/-- `AtC c` abbreviates a term built from `WireCell.lifts`. -/
scoped notation "AtC" c:max =>
  ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsReadingAtom c

end SymPlGH.Evaluation.Odd.Record.Notation.AtC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.AvB

set_option hygiene false in
/-- `AvB` abbreviates a term built from `FrobNewCodes.Placement.bendAvail`. -/
scoped notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

end SymPlGH.Evaluation.Odd.Record.Notation.AvB

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rwb

set_option hygiene false in
/-- `Rwb` abbreviates `ResolvedChargedData.bendWireDatum X (E) s`. -/
scoped notation "Rwb" => ResolvedChargedData.bendWireDatum X (E) s

end SymPlGH.Evaluation.Odd.Record.Notation.Rwb

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFPB_2

set_option hygiene false in
/-- `WFPB` abbreviates `Np.bendWireFramePlacement R' xfer roots C conj keep X E s`. -/
scoped notation "WFPB" => Np.bendWireFramePlacement R' xfer roots C conj keep X E s

end SymPlGH.Evaluation.Odd.Record.Notation.WFPB_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.ActB

set_option hygiene false in
/-- `ActB` abbreviates `(Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R'`. -/
scoped notation "ActB" => (Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R'

end SymPlGH.Evaluation.Odd.Record.Notation.ActB

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFPB_3

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendAdjoinFramePlacement`. -/
scoped notation "WFPB" => Np.bendAdjoinFramePlacement R' xfer roots C conj keep X E false

end SymPlGH.Evaluation.Odd.Record.Notation.WFPB_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.PFB

set_option hygiene false in
/-- `PFB` abbreviates `Np.bendWirePhysFrame R' xfer roots C conj keep X E s`. -/
scoped notation "PFB" => Np.bendWirePhysFrame R' xfer roots C conj keep X E s

end SymPlGH.Evaluation.Odd.Record.Notation.PFB

namespace SymPlGH.Evaluation.Odd.Record.Notation.eI

set_option hygiene false in
/-- `eI` abbreviates `Y.ownCoordsD hper Hg Hz comp kc Dd`. -/
scoped notation "eI" => Y.ownCoordsD hper Hg Hz comp kc Dd

end SymPlGH.Evaluation.Odd.Record.Notation.eI

namespace SymPlGH.Evaluation.Odd.Record.Notation.hWb

set_option hygiene false in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

end SymPlGH.Evaluation.Odd.Record.Notation.hWb

namespace SymPlGH.Evaluation.Odd.Record.Notation.lawsb_2

set_option hygiene false in
open scoped «Ib» «hWb» in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.Notation.lawsb_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rb_lawsb

set_option hygiene false in
open scoped Ib_Wb_etc_bent in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped Ib_Wb_etc_bent in
/-- `lawsb` abbreviates `adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.Notation.Rb_lawsb

namespace SymPlGH.Evaluation.Odd.Record.Notation.Dc_bent

set_option hygiene false in
/-- `Dc` abbreviates a term built from `RecordDatum.withCoupons`. -/
scoped notation "Dc" => RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp

end SymPlGH.Evaluation.Odd.Record.Notation.Dc_bent
