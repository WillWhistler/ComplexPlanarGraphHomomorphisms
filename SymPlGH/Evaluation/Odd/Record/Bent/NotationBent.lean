module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Bent`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Bent` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.NC

set_option hygiene false in
/-- `NC` abbreviates `openedNewCodes (cellCodes cell Lc) L`. -/
scoped notation "NC" => openedNewCodes (cellCodes cell Lc) L

end SymPlGH.Evaluation.Odd.Record.Notation.NC

namespace SymPlGH.Evaluation.Odd.Record.Notation.NpC

set_option hygiene false in
/-- `NpC` abbreviates `cellPlacement cell (cellCodes cell Lc) L`. -/
scoped notation "NpC" => cellPlacement cell (cellCodes cell Lc) L

end SymPlGH.Evaluation.Odd.Record.Notation.NpC

namespace SymPlGH.Evaluation.Odd.Record.Notation.EbC

set_option hygiene false in
/-- `EbC` abbreviates `H.refinedExtended HL LR`. -/
scoped notation "EbC" => H.refinedExtended HL LR

end SymPlGH.Evaluation.Odd.Record.Notation.EbC

namespace SymPlGH.Evaluation.Odd.Record.Notation.lawsC

set_option hygiene false in
open scoped «EbC» in
/-- `lawsC` abbreviates `X.bendWireDatum_laws (EbC) false`. -/
scoped notation "lawsC" => X.bendWireDatum_laws (EbC) false

end SymPlGH.Evaluation.Odd.Record.Notation.lawsC

namespace SymPlGH.Evaluation.Odd.Record.Notation.KWC

set_option hygiene false in
/-- `KWC` abbreviates `RNatCell.wholeHostCode cell`. -/
scoped notation "KWC" => RNatCell.wholeHostCode cell

end SymPlGH.Evaluation.Odd.Record.Notation.KWC

namespace SymPlGH.Evaluation.Odd.Record.Notation.hFC

set_option hygiene false in
open scoped «EbC» «NC» in
/-- `hFC` abbreviates a term built from `RNatCell.centreCopyField_zWord`. -/
scoped notation "hFC" => RNatCell.centreCopyField_zWord (NC) R' X (EbC) hK hE hR hO (zs := RNatSort.centre) (hZ := hZ)

end SymPlGH.Evaluation.Odd.Record.Notation.hFC

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFPC

set_option hygiene false in
open scoped «EbC» «NpC» in
/-- `WFPC` abbreviates a term built from `NpC`. -/
scoped notation "WFPC" => (NpC).bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EbC) false

end SymPlGH.Evaluation.Odd.Record.Notation.WFPC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremC

set_option hygiene false in
/-- `PremC` abbreviates a term built from `B.data.premises`. -/
scoped notation "PremC" => B.data.premises rd hδ hsupp
  (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
  hc

end SymPlGH.Evaluation.Odd.Record.Notation.PremC

namespace SymPlGH.Evaluation.Odd.Record.Notation.hPC_tyKJ

set_option hygiene false in
/-- `hPC` abbreviates a term built from `RNatCell.CellBentData.premises_pieceTypes`. -/
scoped notation "hPC" => RNatCell.CellBentData.premises_pieceTypes rd hδ B.data hsupp (B.data.readers rd hδ hsupp hw)
  (B.data.physVacua rd hδ hav hsupp hc₀) hc hpiece

end SymPlGH.Evaluation.Odd.Record.Notation.hPC_tyKJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.EJ

set_option hygiene false in
/-- `EJ` abbreviates `H.refinedExtended HL LR`. -/
scoped notation "EJ" => H.refinedExtended HL LR

end SymPlGH.Evaluation.Odd.Record.Notation.EJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc

set_option hygiene false in
open scoped «EJ» in
/-- `IbJ` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "IbJ" => X.fusedInputsSys (EJ).srt (EJ).rs (EJ).readerL (EJ).readerLaws

set_option hygiene false in
open scoped «EJ» in
/-- `WbJ` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "WbJ" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
  (X.fusedWireSys (EJ).srt (EJ).rs (EJ).readerL false)

set_option hygiene false in
/-- `rdWJ` abbreviates `RecordDatum.wireSmReader (WbJ) (IbJ).laws`. -/
scoped notation "rdWJ" => RecordDatum.wireSmReader (WbJ) (IbJ).laws

end SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.hPC_tyKJ

set_option hygiene false in
open scoped IbJ_WbJ_etc «PremC» in
/-- `tyKJ` abbreviates a term built from `PremC`. -/
scoped notation "tyKJ" => (PremC).Cw.vacua.cornerTy (rdWJ) c₀ ((PremC).pieceTy (hPC) hc0 hζ)
  ((PremC).cornerType hc0)
  a

end SymPlGH.Evaluation.Odd.Record.Notation.hPC_tyKJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc

set_option hygiene false in
/-- `RbJ` abbreviates `(IbJ).datum.adjoinWire (WbJ)`. -/
scoped notation "RbJ" => (IbJ).datum.adjoinWire (WbJ)

set_option hygiene false in
/-- `baseWJ` abbreviates a term built from `wemb`. -/
scoped notation "baseWJ" => (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)

set_option hygiene false in
open scoped «EJ» in
/-- `wWJ` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wWJ" => (RecordDatum.wire (R := X.fusedDatum (EJ)) : Fin (RbJ).letters)

set_option hygiene false in
/-- `dWJ` abbreviates `((RbJ).dual wWJ : Fin (RbJ).letters)`. -/
scoped notation "dWJ" => ((RbJ).dual wWJ : Fin (RbJ).letters)

set_option hygiene false in
open scoped «EJ» in
/-- `hWbJ` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWbJ" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EJ).srt (EJ).rs (EJ).readerL)
  (X.fusedWire_lawsSys (EJ).srt (EJ).rs (EJ).readerL false)

set_option hygiene false in
/-- `lawsbJ` abbreviates `adjoinWire_laws (IbJ).laws (hWbJ)`. -/
scoped notation "lawsbJ" => adjoinWire_laws (IbJ).laws (hWbJ)

end SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.vWJ

set_option hygiene false in
open scoped IbJ_WbJ_etc «PremC» in
/-- `vWJ a` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "vWJ" a:max => [RecordDatum.fusedX (RbJ) dWJ ((PremC).Fl.side dWJ (base := baseWJ) a),
  RecordDatum.fusedY (RbJ) dWJ ((PremC).Fl.side dWJ (base := baseWJ) a)]

end SymPlGH.Evaluation.Odd.Record.Notation.vWJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.wTJ_wFJ_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `HBJ` abbreviates `RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false`. -/
scoped notation "HBJ" => RNatCell.blockWord cell true ⊗ RNatCell.blockWord cell false

set_option hygiene false in
open scoped «EJ» «NC» in
/-- `hFJ` abbreviates a term built from `RNatCell.centreCopyField_zWord`. -/
scoped notation "hFJ" => RNatCell.centreCopyField_zWord (NC) R' X (EJ) hK hE hR hO (zs := RNatSort.centre) (hZ := hZ)

set_option hygiene false in
/-- `hperJ` abbreviates `lt_trans one_lt_two hper`. -/
scoped notation "hperJ" => lt_trans one_lt_two hper

set_option hygiene false in
/-- `wFJ` abbreviates `RNatCell.wireListWord cell [false]`. -/
scoped notation "wFJ" => RNatCell.wireListWord cell [false]

set_option hygiene false in
/-- `wTJ` abbreviates `RNatCell.wireListWord cell [true]`. -/
scoped notation "wTJ" => RNatCell.wireListWord cell [true]

end SymPlGH.Evaluation.Odd.Record.Notation.wTJ_wFJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDagY_YB_etc

set_option hygiene false in
/-- `EDagY` abbreviates a term built from `cellEDag`. -/
scoped notation "EDagY" => cellEDag cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  cell.lastSlotL cell.lastSlotR

set_option hygiene false in
/-- `LObjY` abbreviates a term built from `cellLObj`. -/
scoped notation "LObjY" => cellLObj cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res
  cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
  (cpass_whole cell.O.res
  cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR)
  cell.positive cell.conj
  cell.keep cell.roots cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

set_option hygiene false in
/-- `YB` abbreviates a term built from `baseY`. -/
scoped notation "YB" => baseY ShoreCharged (shoreFine cell.M cell.xfer (rightFine cell.M cell.xfer))

end SymPlGH.Evaluation.Odd.Record.Notation.EDagY_YB_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

set_option hygiene false in
/-- `AlphY` abbreviates a term built from `cellLastAlphabet`. -/
scoped notation "AlphY" => cellLastAlphabet cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
    cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

set_option hygiene false in
/-- `CTY` abbreviates a term built from `cellTransport`. -/
scoped notation "CTY" => cellTransport cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
    cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

set_option hygiene false in
/-- `EWY` abbreviates a term built from `ReadWords.Words`. -/
scoped notation "EWY" => ReadWords.Words (ReadWords.extRead (cellOpenedAct cell.M cell.xfer cell.O (corner_one
    cell.O.res)
  (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole
    cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
    C finite)
  (pairPreCell cell.M cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.DL)
    (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
    (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv)
    (cpass_whole cell.O.res cell.M.DR) cell.lastSlotL cell.lastSlotR).toShores.read)

set_option hygiene false in
/-- `LfB a b` abbreviates a term built from `Fine.liftLeft`. -/
scoped notation "LfB" a:max b:max => Fine.liftLeft (cellAppendEquiv cell (cellWv cell) (cellW cell))
    (passageBlock (cellPairPassMat cell (cellWv cell)) a b)

end SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CBaseY_EActY

set_option hygiene false in
/-- `CBaseY` abbreviates a term built from `cellLastBase`. -/
scoped notation "CBaseY" => cellLastBase cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole
  cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res
  cell.M.Lv) (cpass_whole
  cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res
  cell.M.DR) cell.positive
  cell.conj cell.keep cell.roots cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

end SymPlGH.Evaluation.Odd.Record.Notation.CBaseY_EActY

namespace SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory CBaseY_EActY EDagY_YB_etc in
/-- `MidS s h` abbreviates a term built from `Matrix.of`. -/
scoped notation "MidS" s:max h:max => (Matrix.of fun wₘ vₘ => pairReadAll cell (Chains.midTensor r l) (s, wₘ)
    (s, (cellAppendEquiv cell (cellWv cell ⊗ (X₁ ⊗ X₂)) (cellW cell)).symm ((cellAppendEquiv cell (cellWv cell) (X₁ ⊗
    X₂)).symm
      ((cellAppendEquiv cell (cellWv cell) (cellW cell) vₘ).1, h), (cellAppendEquiv cell (cellWv cell) (cellW cell)
      vₘ).2)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv cell ⊗ cellW cell))) (Fine.wordTy (YB) ((CBaseY) (cellWv cell ⊗ cellW
    cell))) ℂ)

set_option hygiene false in
open scoped «EJ» in
/-- `RnC` abbreviates `X.adjoinWireDatum (EJ) false`. -/
scoped notation "RnC" => X.adjoinWireDatum (EJ) false

set_option hygiene false in
/-- `RngY` abbreviates a term built from `cellRange`. -/
scoped notation "RngY" => cellRange cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
    cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

end SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.ExtCY

set_option hygiene false in
/-- `ExtCY` abbreviates a term built from `cellExt`. -/
scoped notation "ExtCY" => cellExt cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res
  cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
  (cpass_whole cell.O.res
  cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR)
  cell.positive cell.conj
  cell.keep cell.roots cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

end SymPlGH.Evaluation.Odd.Record.Notation.ExtCY

namespace SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

set_option hygiene false in
open scoped EDagY_YB_etc «ExtCY» in
/-- `WAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped notation "WAY" => wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.Notation.RngY_WAY_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CBaseY_EActY

set_option hygiene false in
/-- `EActY` abbreviates a term built from `cellEAct`. -/
scoped notation "EActY" => cellEAct cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res
  cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
  (cpass_whole cell.O.res
  cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR)
  cell.positive cell.conj
  cell.keep cell.roots cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

end SymPlGH.Evaluation.Odd.Record.Notation.CBaseY_EActY

namespace SymPlGH.Evaluation.Odd.Record.Notation.PckJ

set_option hygiene false in
open scoped CategoryTheory IbJ_WbJ_etc «PremC» in
/-- `PckJ a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckJ" a:max => (RecordDatum.wordRd (lawsbJ) (RecordDatum.oadj (lawsbJ)
    ((PremC).Fl.pieceφ dWJ (PremC).hfl a)) ≫
  RecordDatum.wordRd (lawsbJ) (RecordDatum.ocut (RbJ) c₀ (rdWJ a)) ≫
    RecordDatum.wordRd (lawsbJ) ((PremC).Fl.pieceφ dWJ (PremC).hfl a))

end SymPlGH.Evaluation.Odd.Record.Notation.PckJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.FsJ_mulRJ_etc

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» hPC_tyKJ in
/-- `FsJ s` abbreviates a term built from `Matrix`. -/
scoped notation "FsJ" s:max => (show Matrix (RbJ).Reg (RbJ).Reg ℂ from rightMulM (Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ()))

set_option hygiene false in
open scoped IbJ_WbJ_etc «PremC» hPC_tyKJ in
/-- `mulHJ x y` abbreviates a term built from `HMul.hMul`. -/
scoped notation "mulHJ" x:max y:max => HMul.hMul
  (α := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  (β := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) x y

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `mulRJ x y` abbreviates a term built from `HMul.hMul`. -/
scoped notation "mulRJ" x:max y:max =>
  HMul.hMul (α := Matrix (RbJ).Reg (RbJ).Reg ℂ) (β := Matrix (RbJ).Reg (RbJ).Reg ℂ) x y

end SymPlGH.Evaluation.Odd.Record.Notation.FsJ_mulRJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

set_option hygiene false in
open scoped IbJ_WbJ_etc «PremC» in
/-- `tyKJ` abbreviates a term built from `PremC`. -/
scoped notation "tyKJ" => (PremC).Cw.vacua.cornerTy (rdWJ) e ((PremC).pieceTyMem Mb vsel hpiece hc0 hζ he)
  ((PremC).cornerType hc0)
  a

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» in
/-- `FsJ s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJ" s:max => rightMulM (Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» in
/-- `FsJs s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJs" s:max => rightMulM (show Matrix (RbJ).Reg ((RbJ).Reg × (RbJ).Reg) ℂ from Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

end SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremCX_vWJX

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs in
/-- `PremCX` abbreviates a term built from `BIX`. -/
scoped notation "PremCX" => (BIX).data.premises rd hδ hsupp
  ((BIX).data.readers rd hδ hsupp hw) ((BIX).data.physVacua rd hδ hav hsupp hc₀)
  hc

end SymPlGH.Evaluation.Odd.Record.Notation.PremCX_vWJX

namespace SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

set_option hygiene false in
open scoped IbJ_WbJ_etc PremCX_vWJX in
/-- `tyKJX` abbreviates a term built from `PremCX`. -/
scoped notation "tyKJX" => (PremCX).Cw.vacua.cornerTy (rdWJ) e ((PremCX).pieceTyMem Mb vsel hpiece hc0 hζ he)
  ((PremCX).cornerType hc0)
  a

set_option hygiene false in
open scoped «EJ» «NC» PremCX_vWJX wTJ_wFJ_etc in
/-- `hhJX` abbreviates a term built from `PremCX`. -/
scoped notation "hhJX" => (show (PremCX).Cw.vacua.host (tyKJX).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ) from
  (PremCX).hH.trans ((RNatCell.fusedBend_hostWord (X := X) (E := EJ)).trans
    (RNatCell.cellWord_hostBlocks (Y := cell) (X := X) (E := EJ)).symm))

set_option hygiene false in
open scoped «EJ» «NC» RngY_WAY_etc wTJ_wFJ_etc in
/-- `ehCX` abbreviates a term built from `Equiv.cast`. -/
scoped notation "ehCX" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) (hhJX))).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ))

end SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremCX_vWJX

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `vWJX a` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "vWJX" a:max => [RecordDatum.fusedX (RbJ) dWJ ((PremCX).Fl.side dWJ (base := baseWJ) a),
  RecordDatum.fusedY (RbJ) dWJ ((PremCX).Fl.side dWJ (base := baseWJ) a)]

end SymPlGH.Evaluation.Odd.Record.Notation.PremCX_vWJX

namespace SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory SymPlGH.Evaluation.Odd.Record.BentInputs «EJ» IbJ_WbJ_etc «NC» PremCX_vWJX
  wTJ_wFJ_etc in
/-- `hvJX` abbreviates a term built from `vWJX`. -/
scoped notation "hvJX" => (show vWJX a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ) from
  (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
    (RNatCell.CellBentData.side_eq_true (BIX).data a)).trans
    ((RNatCell.fusedBend_pairWord (X := X) (E := EJ)).trans
      (RNatCell.cellWord_pairWires (Y := cell) (X := X) (E := EJ)).symm))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» «NC» RngY_WAY_etc wTJ_wFJ_etc in
/-- `evCX` abbreviates a term built from `Equiv.cast`. -/
scoped notation "evCX" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) (hvJX))).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))

set_option hygiene false in
open scoped «EJ» «NC» in
/-- `gJ` abbreviates `(RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1`. -/
scoped notation "gJ" => (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1

set_option hygiene false in
open scoped «EJ» «NC» in
/-- `gJX` abbreviates `(RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJX).1`. -/
scoped notation "gJX" => (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJX).1

set_option hygiene false in
open scoped «EJ» «NC» «PremC» wTJ_wFJ_etc in
/-- `hhJ` abbreviates a term built from `PremC`. -/
scoped notation "hhJ" => (show (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ) from
  (PremC).hH.trans ((RNatCell.fusedBend_hostWord (X := X) (E := EJ)).trans
    (RNatCell.cellWord_hostBlocks (Y := cell) (X := X) (E := EJ)).symm))

end SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.HW8J

set_option hygiene false in
open scoped «EJ» in
/-- `HW8J` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "HW8J" => ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
  ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])) :
    List (Fin (X.bendWireDatum (EJ) false).letters))

end SymPlGH.Evaluation.Odd.Record.Notation.HW8J

namespace SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

set_option hygiene false in
open scoped «EJ» «HW8J» «PremC» in
/-- `hhwJ` abbreviates a term built from `PremC`. -/
scoped notation "hhwJ" => (show (PremC).Cw.vacua.host (tyKJ).1 = HW8J from
  (PremC).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» IbJ_WbJ_etc «NC» «vWJ» wTJ_wFJ_etc in
/-- `hvJ` abbreviates a term built from `vWJ`. -/
scoped notation "hvJ" => (show vWJ a = RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ) from
  (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
    (RNatCell.CellBentData.side_eq_true B.data a)).trans
    ((RNatCell.fusedBend_pairWord (X := X) (E := EJ)).trans
      (RNatCell.cellWord_pairWires (Y := cell) (X := X) (E := EJ)).symm))

end SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» «NC» «PremC» hvJ_evC_etc «vWJ» wTJ_wFJ_etc in
/-- `huJ` abbreviates a term built from `PremC`. -/
scoped notation "huJ" => (show (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a =
    RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)) from
  (congrArg₂ (· ++ ·) (hhJ) (hvJ)).trans
    (RNatCell.cellWord_tensor (Y := cell) (N := NC) (R' := R') (X := X) (E := EJ) (HBJ) (wTJ ⊗ wFJ)))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» «NC» PremCX_vWJX wTJ_wFJ_etc in
/-- `huJX` abbreviates a term built from `PremCX`. -/
scoped notation "huJX" => (show (PremCX).Cw.vacua.host (tyKJX).1 ++ vWJX a =
    RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)) from
  (congrArg₂ (· ++ ·) (hhJX) (hvJX)).trans
    (RNatCell.cellWord_tensor (Y := cell) (N := NC) (R' := R') (X := X) (E := EJ) (HBJ) (wTJ ⊗ wFJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.tyKJ_hhJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» «NC» RngY_WAY_etc wTJ_wFJ_etc in
/-- `evC` abbreviates a term built from `Equiv.cast`. -/
scoped notation "evC" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) (hvJ))).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))

set_option hygiene false in
open scoped IbJ_WbJ_etc RngY_WAY_etc «vWJ» in
/-- `GcJ p y` abbreviates a term built from `k`. -/
scoped notation "GcJ" p:max y:max =>
  (∑ k, (show Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ from
    ∑ w, wt k w • (LfB (RNatCell.cellPairPt S) p * MidS p w).submatrix (evC) (evC)) * Rt k y)

end SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.hhJ_huJ

set_option hygiene false in
open scoped «EJ» «NC» «PremC» hPC_tyKJ wTJ_wFJ_etc in
/-- `hhJ` abbreviates a term built from `PremC`. -/
scoped notation "hhJ" => (show (PremC).Cw.vacua.host (tyKJ).1 = RNatCell.cellWord cell (NC) R' X (EJ) (HBJ) from
  (PremC).hH.trans ((RNatCell.fusedBend_hostWord (X := X) (E := EJ)).trans
    (RNatCell.cellWord_hostBlocks (Y := cell) (X := X) (E := EJ)).symm))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» «NC» «PremC» hPC_tyKJ hvJ_evC_etc «vWJ» wTJ_wFJ_etc in
/-- `huJ` abbreviates a term built from `PremC`. -/
scoped notation "huJ" => (show (PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a =
    RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)) from
  (congrArg₂ (· ++ ·) (hhJ) (hvJ)).trans
    (RNatCell.cellWord_tensor (Y := cell) (N := NC) (R' := R') (X := X) (E := EJ) (HBJ) (wTJ ⊗ wFJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.hhJ_huJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» IbJ_WbJ_etc «KWC» «NC» «PremC» hhJ_huJ tyKJ_hhJ_etc wTJ_wFJ_etc in
/-- `PsJ s` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "PsJ" s:max => (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
    RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC))) (s, z) (s, y)).submatrix
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hvJ)))
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (huJ))))

set_option hygiene false in
open scoped «EJ» «NC» RngY_WAY_etc hhJ_huJ tyKJ_hhJ_etc wTJ_wFJ_etc in
/-- `ehC` abbreviates a term built from `Equiv.cast`. -/
scoped notation "ehC" => (Equiv.cast (congrArg (WordIdx (RnC).letterDim) (hhJ))).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ))

end SymPlGH.Evaluation.Odd.Record.Notation.hvJ_evC_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.aYJ_bYJ_etc

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `ZJ z` abbreviates a term built from `RbJ`. -/
scoped notation "ZJ" z:max => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yZ z))).map X.L.complexEmbedding

set_option hygiene false in
open scoped «NC» in
/-- `ZPJ` abbreviates `((NC).family.code (Sum.inr RNatSort.centre)).H`. -/
scoped notation "ZPJ" => ((NC).family.code (Sum.inr RNatSort.centre)).H

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `aYJ x` abbreviates a term built from `RbJ`. -/
scoped notation "aYJ" x:max => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yL x))).map X.L.complexEmbedding

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `bYJ y` abbreviates a term built from `RbJ`. -/
scoped notation "bYJ" y:max => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yR y))).map X.L.complexEmbedding

end SymPlGH.Evaluation.Odd.Record.Notation.aYJ_bYJ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.PckJ_2

set_option hygiene false in
open scoped CategoryTheory IbJ_WbJ_etc «PremC» in
/-- `PckJ a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckJ" a:max => (RecordDatum.wordRd (lawsbJ) (RecordDatum.oadj (lawsbJ)
    ((PremC).Fl.pieceφ dWJ (PremC).hfl a)) ≫
  RecordDatum.wordRd (lawsbJ) (RecordDatum.ocut (RbJ) e (rdWJ a)) ≫
    RecordDatum.wordRd (lawsbJ) ((PremC).Fl.pieceφ dWJ (PremC).hfl a))

end SymPlGH.Evaluation.Odd.Record.Notation.PckJ_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.AFJ_AJo_etc

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `AFJ x` abbreviates a term built from `RbJ`. -/
scoped notation "AFJ" x:max => (((RbJ).rightMul ((RbJ).prod (RbJ).unit (yL x.1.1))).map X.L.complexEmbedding *
  ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yR x.1.2))).map X.L.complexEmbedding *
  ((RbJ).rightMul ((RbJ).prod e (yJ x.2))).map X.L.complexEmbedding)

end SymPlGH.Evaluation.Odd.Record.Notation.AFJ_AJo_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CP8J_PinJ

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `PinJ p` abbreviates a term built from `RbJ`. -/
scoped notation "PinJ" p:max => (((RbJ).rightMul ((RbJ).prod (RbJ).unit (yL p.1))).map X.L.complexEmbedding *
  ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yR p.2))).map X.L.complexEmbedding)

end SymPlGH.Evaluation.Odd.Record.Notation.CP8J_PinJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.AFJ_AJo_etc

set_option hygiene false in
open scoped CP8J_PinJ «NC» aYJ_bYJ_etc in
/-- `AJo x` abbreviates a term built from `AFJ`. -/
scoped notation "AJo" x:max => (AFJ ((x.1, x.2.1) : oneSlotPt S × ((NC).family.code sJ).H) * PinJ x.1 * ZJ x.2.2)

set_option hygiene false in
open scoped IbJ_WbJ_etc aYJ_bYJ_etc in
/-- `AJp x` abbreviates a term built from `RbJ`. -/
scoped notation "AJp" x:max => (((RbJ).rightMul ((RbJ).prod e (yJ x.1))).map X.L.complexEmbedding * ZJ x.2)

set_option hygiene false in
open scoped CategoryTheory IbJ_WbJ_etc PremCX_vWJX in
/-- `PckJX a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckJX" a:max => (RecordDatum.wordRd (lawsbJ) (RecordDatum.oadj (lawsbJ)
    ((PremCX).Fl.pieceφ dWJ (PremCX).hfl a)) ≫
  RecordDatum.wordRd (lawsbJ) (RecordDatum.ocut (RbJ) e (rdWJ a)) ≫
    RecordDatum.wordRd (lawsbJ) ((PremCX).Fl.pieceφ dWJ (PremCX).hfl a))

end SymPlGH.Evaluation.Odd.Record.Notation.AFJ_AJo_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.CP8J_PinJ

set_option hygiene false in
/-- `CP8J` abbreviates a term built from `chargedPair`. -/
scoped notation "CP8J" => (chargedPair (2 ^ s) 0 ++ (chargedPair (2 ^ s) 0 ++ (chargedPair (2 ^ s) 0 ++
  chargedPair (2 ^ s) 0)))

end SymPlGH.Evaluation.Odd.Record.Notation.CP8J_PinJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.hhwJ

set_option hygiene false in
open scoped «EJ» «HW8J» «PremC» hPC_tyKJ in
/-- `hhwJ` abbreviates a term built from `PremC`. -/
scoped notation "hhwJ" => (show (PremC).Cw.vacua.host (tyKJ).1 = HW8J from
  (PremC).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.hhwJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.BZJ

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc «hhwJ» tyKJ_hhJ_etc in
/-- `BZJ c' c` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BZJ" c':max c:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) (Sum.inr RNatSort.centre) c' c).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.BZJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.KJ_BJJ

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc «hhwJ» tyKJ_hhJ_etc in
/-- `BJJ k h` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BJJ" k:max h:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) sJ k h).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ)))

set_option hygiene false in
open scoped hvJ_evC_etc wTJ_wFJ_etc in
/-- `KJ t p` abbreviates a term built from `passageBlock`. -/
scoped notation "KJ" t:max p:max =>
  (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) t p).submatrix (ehC) (ehC)

end SymPlGH.Evaluation.Odd.Record.Notation.KJ_BJJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.SJc_HJc

set_option hygiene false in
open scoped «NC» in
/-- `HJc` abbreviates a term built from `NC`. -/
scoped notation "HJc" => ((NC).family.code (ResolvedChargedData.srtJ (L := L) sp.1)).H

set_option hygiene false in
/-- `SJc` abbreviates `ResolvedChargedData.srtJ (L := L) sp.1`. -/
scoped notation "SJc" => ResolvedChargedData.srtJ (L := L) sp.1

end SymPlGH.Evaluation.Odd.Record.Notation.SJc_HJc

namespace SymPlGH.Evaluation.Odd.Record.Notation.dCell

set_option hygiene false in
open scoped «NC» SJc_HJc aYJ_bYJ_etc in
/-- `dCell` abbreviates a term built from `s'`. -/
scoped notation "dCell" => (fun (s' : oneSlotPt S) (z x : HJc × ZPJ) (s'' : oneSlotPt S) => ∑ s₁ : oneSlotPt S,
  star (S.outer.framePassage ((NC).newCodeCarrier (RNatSort.comp sp.1)) (Fine.lastTwo cell.O.sort)
    (z.1, RNatCell.cellPairEquiv cell s') (RNatCell.cellPairEquiv cell s₁, x.1)) *
  star (S.outer.framePassage ((NC).newCodeCarrier RNatSort.centre) (Fine.lastTwo cell.O.sort)
    (z.2, RNatCell.cellPairEquiv cell s₁) (RNatCell.cellPairEquiv cell s'', x.2)))

end SymPlGH.Evaluation.Odd.Record.Notation.dCell

namespace SymPlGH.Evaluation.Odd.Record.Notation.SLc_eWc

set_option hygiene false in
open scoped Matrix in
/-- `SLc o u` abbreviates a term built from `placeSlice`. -/
scoped notation "SLc" o:max u:max => (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1))
  (ResolvedChargedData.headAction (Dt := cellCodes cell Lc) (L := L) (copiedPt S) o sp.1) u)ᴴ

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `eWc` abbreviates a term built from `RecordDatum.slotWordEquiv`. -/
scoped notation "eWc" => RecordDatum.slotWordEquiv (WbJ) hp (ResolvedChargedData.ExtendedReaders.cd (X := X) sp.1)

end SymPlGH.Evaluation.Odd.Record.Notation.SLc_eWc

namespace SymPlGH.Evaluation.Odd.Record.Notation.BJc

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc SJc_HJc «hhwJ» tyKJ_hhJ_etc in
/-- `BJc k h` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BJc" k:max h:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) (SJc) k h).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJ)))

end SymPlGH.Evaluation.Odd.Record.Notation.BJc

namespace SymPlGH.Evaluation.Odd.Record.Notation.XJ1_WsJ

set_option hygiene false in
/-- `WsJ` abbreviates `WordIdx X.base.letterDim (X.pairOf sp.1)`. -/
scoped notation "WsJ" => WordIdx X.base.letterDim (X.pairOf sp.1)

set_option hygiene false in
open scoped Kronecker IbJ_WbJ_etc SJc_HJc SLc_eWc aYJ_bYJ_etc in
/-- `XJ1` abbreviates a term built from `t`. -/
scoped notation "XJ1" => (∑ t : oneSlotPt S × HJc,
  ((aYJ t.1.1 * bYJ t.1.2) * ((RbJ).leftMulC e * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.2))).map
    X.L.complexEmbedding)) ⊗ₖ
  (SLc false t.1.1 * SLc true t.1.2 *
    (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.2).submatrix eWc eWc)

end SymPlGH.Evaluation.Odd.Record.Notation.XJ1_WsJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.ZcJ

set_option hygiene false in
open scoped Kronecker Matrix SLc_eWc aYJ_bYJ_etc tyKJ_hhJ_etc in
/-- `ZcJ` abbreviates a term built from `s'`. -/
scoped notation "ZcJ" => (∑ s' : oneSlotPt S, (FsJs s' * ∑ z, Uz z (wz s') • ZJ z) ⊗ₖ ((Qm s')ᴴ).submatrix eWc eWc)

end SymPlGH.Evaluation.Odd.Record.Notation.ZcJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.FsJX_PsJX_etc

set_option hygiene false in
open scoped «EJ» «HW8J» PremCX_vWJX tyKJ_hhJ_etc in
/-- `hhwJX` abbreviates a term built from `PremCX`. -/
scoped notation "hhwJX" => (show (PremCX).Cw.vacua.host (tyKJX).1 = HW8J from
  (PremCX).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ)))

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc in
/-- `BJJX k h` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BJJX" k:max h:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) sJ k h).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX)))

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc SJc_HJc in
/-- `BJcX k h` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BJcX" k:max h:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) (SJc) k h).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX)))

set_option hygiene false in
open scoped «EJ» IbJ_WbJ_etc in
/-- `BZJX c' c` abbreviates a term built from `ResolvedChargedData.hostPairMoves`. -/
scoped notation "BZJX" c':max c:max =>
  (ResolvedChargedData.hostPairMoves R' X (EJ) (Sum.inr RNatSort.centre) c' c).submatrix
  (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX))) (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hhwJX)))

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» tyKJ_hhJ_etc in
/-- `FsJX s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJX" s:max => rightMulM (Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJX).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» tyKJ_hhJ_etc in
/-- `FsJsX s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJsX" s:max => rightMulM (show Matrix (RbJ).Reg ((RbJ).Reg × (RbJ).Reg) ℂ from Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJX).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

set_option hygiene false in
open scoped IbJ_WbJ_etc PremCX_vWJX RngY_WAY_etc tyKJ_hhJ_etc in
/-- `GcJX p y` abbreviates a term built from `k`. -/
scoped notation "GcJX" p:max y:max =>
  (∑ k, (show Matrix (WordIdx (RbJ).letterDim (vWJX a)) (WordIdx (RbJ).letterDim (vWJX a)) ℂ from
    ∑ w, wt k w • (LfB (RNatCell.cellPairPt S) p * MidS p w).submatrix (evCX) (evCX)) * Rt k y)

set_option hygiene false in
open scoped tyKJ_hhJ_etc wTJ_wFJ_etc in
/-- `KJX t p` abbreviates a term built from `passageBlock`. -/
scoped notation "KJX" t:max p:max =>
  (passageBlock (RNatCell.cellPairPassMat cell (HBJ)) t p).submatrix (ehCX) (ehCX)

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «EJ» IbJ_WbJ_etc «KWC» «NC» PremCX_vWJX tyKJ_hhJ_etc wTJ_wFJ_etc in
/-- `PsJX s` abbreviates a term built from `X.L.complexEmbedding`. -/
scoped notation "PsJX" s:max => (X.L.complexEmbedding (PremCX).ξ • ((Matrix.of fun z y =>
    RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC))) (s, z) (s, y)).submatrix
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (hvJX)))
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) (huJX))))

end SymPlGH.Evaluation.Odd.Record.Notation.FsJX_PsJX_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.ZcJX

set_option hygiene false in
open scoped Kronecker Matrix FsJX_PsJX_etc SLc_eWc aYJ_bYJ_etc in
/-- `ZcJX` abbreviates a term built from `s'`. -/
scoped notation "ZcJX" => (∑ s' : oneSlotPt S, (FsJsX s' * ∑ z, Uz z (wz s') • ZJ z) ⊗ₖ ((Qm s')ᴴ).submatrix eWc eWc)

end SymPlGH.Evaluation.Odd.Record.Notation.ZcJX

namespace SymPlGH.Evaluation.Odd.Record.Notation.FIC

set_option hygiene false in
open scoped «EbC» in
/-- `FIC` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "FIC" => X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws

end SymPlGH.Evaluation.Odd.Record.Notation.FIC

namespace SymPlGH.Evaluation.Odd.Record.Notation.IbZ_WbZ

set_option hygiene false in
open scoped «EbC» in
/-- `IbZ` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "IbZ" => X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws

set_option hygiene false in
open scoped «EbC» in
/-- `WbZ` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "WbZ" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
  (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false)

end SymPlGH.Evaluation.Odd.Record.Notation.IbZ_WbZ

namespace SymPlGH.Evaluation.Odd.Record.Notation.RbZ_lawsbZ

set_option hygiene false in
open scoped «EbC» IbZ_WbZ in
/-- `RbZ` abbreviates a term built from `IbZ`. -/
scoped notation "RbZ" => (IbZ).datum.adjoinWire (RecordDatum.WireLetters.toBend
  (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL) (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false))

set_option hygiene false in
open scoped «EbC» IbZ_WbZ in
/-- `lawsbZ` abbreviates a term built from `adjoinWire_laws`. -/
scoped notation "lawsbZ" => adjoinWire_laws (IbZ).laws (RecordDatum.WireLetters.Laws.toBend
  (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL) (X.fusedWire_lawsSys (EbC).srt (EbC).rs (EbC).readerL false))

end SymPlGH.Evaluation.Odd.Record.Notation.RbZ_lawsbZ

namespace SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc_2

set_option hygiene false in
open scoped «EbC» in
/-- `IbJ` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "IbJ" => X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws

set_option hygiene false in
open scoped «EbC» in
/-- `WbJ` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "WbJ" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
  (X.fusedWireSys (EbC).srt (EbC).rs (EbC).readerL false)

set_option hygiene false in
/-- `RbJ` abbreviates `(IbJ).datum.adjoinWire (WbJ)`. -/
scoped notation "RbJ" => (IbJ).datum.adjoinWire (WbJ)

set_option hygiene false in
open scoped «EbC» in
/-- `hWbJ` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWbJ" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EbC).srt (EbC).rs (EbC).readerL)
  (X.fusedWire_lawsSys (EbC).srt (EbC).rs (EbC).readerL false)

set_option hygiene false in
/-- `lawsbJ` abbreviates `adjoinWire_laws (IbJ).laws (hWbJ)`. -/
scoped notation "lawsbJ" => adjoinWire_laws (IbJ).laws (hWbJ)

end SymPlGH.Evaluation.Odd.Record.Notation.IbJ_WbJ_etc_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.gJ

set_option hygiene false in
open scoped «EJ» «NC» hPC_tyKJ in
/-- `gJ` abbreviates `(RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1`. -/
scoped notation "gJ" => (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1

end SymPlGH.Evaluation.Odd.Record.Notation.gJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.FsJ_FsJs

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» hPC_tyKJ in
/-- `FsJ s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJ" s:max => rightMulM (Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

set_option hygiene false in
open scoped Matrix «EJ» IbJ_WbJ_etc «NC» hPC_tyKJ in
/-- `FsJs s` abbreviates a term built from `rightMulM`. -/
scoped notation "FsJs" s:max => rightMulM (show Matrix (RbJ).Reg ((RbJ).Reg × (RbJ).Reg) ℂ from Cd.compMul R'.ι)
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())

end SymPlGH.Evaluation.Odd.Record.Notation.FsJ_FsJs

namespace SymPlGH.Evaluation.Odd.Record.Notation.AFJ

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `AFJ x` abbreviates a term built from `RbJ`. -/
scoped notation "AFJ" x:max => (((RbJ).rightMul ((RbJ).prod (RbJ).unit (yL x.1.1))).map X.L.complexEmbedding *
  ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yR x.1.2))).map X.L.complexEmbedding *
  ((RbJ).rightMul ((RbJ).prod c₀ (yJ x.2))).map X.L.complexEmbedding)

end SymPlGH.Evaluation.Odd.Record.Notation.AFJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.AJo

set_option hygiene false in
open scoped «AFJ» CP8J_PinJ «NC» aYJ_bYJ_etc in
/-- `AJo x` abbreviates a term built from `AFJ`. -/
scoped notation "AJo" x:max => (AFJ ((x.1, x.2.1) : oneSlotPt S × ((NC).family.code sJ).H) * PinJ x.1 * ZJ x.2.2)

end SymPlGH.Evaluation.Odd.Record.Notation.AJo

namespace SymPlGH.Evaluation.Odd.Record.Notation.AJp

set_option hygiene false in
open scoped IbJ_WbJ_etc aYJ_bYJ_etc in
/-- `AJp x` abbreviates a term built from `RbJ`. -/
scoped notation "AJp" x:max => (((RbJ).rightMul ((RbJ).prod c₀ (yJ x.1))).map X.L.complexEmbedding * ZJ x.2)

end SymPlGH.Evaluation.Odd.Record.Notation.AJp

namespace SymPlGH.Evaluation.Odd.Record.Notation.eC

set_option hygiene false in
open scoped «EbC» in
/-- `eC` abbreviates a term built from `X.bendWireDatum`. -/
scoped notation "eC" => (X.bendWireDatum (EbC) false).prod (X.bendWireDatum (EbC) false).root c₀

end SymPlGH.Evaluation.Odd.Record.Notation.eC

namespace SymPlGH.Evaluation.Odd.Record.Notation.gJ_gJX

set_option hygiene false in
open scoped «EJ» «NC» in
/-- `gJ` abbreviates `(RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v`. -/
scoped notation "gJ" => (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v

set_option hygiene false in
open scoped «EJ» «NC» in
/-- `gJX` abbreviates `(RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v`. -/
scoped notation "gJX" => (RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v

end SymPlGH.Evaluation.Odd.Record.Notation.gJ_gJX

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rbc_dWc_etc

set_option hygiene false in
open scoped «EJ» in
/-- `Rbc` abbreviates `X.bendWireDatum (EJ) false`. -/
scoped notation "Rbc" => X.bendWireDatum (EJ) false

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `csdJ` abbreviates a term built from `Equiv.cast`. -/
scoped notation "csdJ" => Equiv.cast (congrArg (fun b => WordIdx (RbJ).letterDim
  [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b]) hsd)

set_option hygiene false in
open scoped «EJ» in
/-- `dWc` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "dWc" => (RecordDatum.wireDual (R := X.fusedDatum (EJ)) : Fin (Rbc).letters)

set_option hygiene false in
open scoped IbJ_WbJ_etc in
/-- `hpTJ` abbreviates a term built from `congrArg`. -/
scoped notation "hpTJ" => (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
  hsd).symm.trans hpw

end SymPlGH.Evaluation.Odd.Record.Notation.Rbc_dWc_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremB_PremC

set_option hygiene false in
/-- `PremB` abbreviates a term built from `B.data.premises`. -/
scoped notation "PremB" => B.data.premises rd hδ hsupp
  (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
  hc

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs in
/-- `PremC` abbreviates a term built from `BIX`. -/
scoped notation "PremC" => (BIX).data.premises rd hδ hsupp
  ((BIX).data.readers rd hδ hsupp hw) ((BIX).data.physVacua rd hδ hav hsupp hc₀)
  hc

end SymPlGH.Evaluation.Odd.Record.Notation.PremB_PremC

namespace SymPlGH.Evaluation.Odd.Record.Notation.CoY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «ExtCY» in
/-- `CoY` abbreviates `(ExtCY).Q.obj ⊗ (ExtCY).P.obj`. -/
scoped notation "CoY" => (ExtCY).Q.obj ⊗ (ExtCY).P.obj

end SymPlGH.Evaluation.Odd.Record.Notation.CoY

namespace SymPlGH.Evaluation.Odd.Record.Notation.hδC

set_option hygiene false in
open scoped «NpC» in
/-- `hδC` abbreviates a term built from `NpC`. -/
scoped notation "hδC" => (NpC).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
  (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) (RNatCell.cellPlacement_jActualAdj cell _ L _) hHA

end SymPlGH.Evaluation.Odd.Record.Notation.hδC

namespace SymPlGH.Evaluation.Odd.Record.Notation.hcC

set_option hygiene false in
/-- `hcC` abbreviates `H.refinedSlotCounts_of_pieces HL hcnt`. -/
scoped notation "hcC" => H.refinedSlotCounts_of_pieces HL hcnt

end SymPlGH.Evaluation.Odd.Record.Notation.hcC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremC_2

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs in
/-- `PremC` abbreviates a term built from `BIC`. -/
scoped notation "PremC" => (BIC).data.premises rd hδ hsupp
  ((BIC).data.readers rd hδ hsupp hw) ((BIC).data.physVacua rd hδ hav hsupp hc₀)
  hc

end SymPlGH.Evaluation.Odd.Record.Notation.PremC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.vSC

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs «FIC» in
/-- `vSC` abbreviates a term built from `RNatCell.HeadsAtOpened.vSel`. -/
scoped notation "vSC" => (RNatCell.HeadsAtOpened.vSel cell H HL LR e ((FIC).datum.smPieceAt b (some j)) :
  (BIC).data.cw.vacua.V)

end SymPlGH.Evaluation.Odd.Record.Notation.vSC

namespace SymPlGH.Evaluation.Odd.Record.Notation.σC

set_option hygiene false in
open scoped «NC» in
/-- `σC` abbreviates a term built from `h`. -/
scoped notation "σC" => (fun h => (X.L.complexEmbedding (RNatCell.cellBlockRoot cell X))⁻¹ •
  (openedVec (K := (NC).family.code (Sum.inr RNatSort.centre)) ((cellCodes cell Lc) RNatSort.centre).emb
    (RNatCell.centreHeadAct (Y := cell) (Dt := cellCodes cell Lc) hw
      ((RNatCell.zWordCode cell).a / (hadamardClassScale
        (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
          chartUnitScale (Fin q) pair.leftSupport))
      (RNatCell.zWordCode cell).eOf b)
    (cast (RNatCell.centreH_eq cell (NC) (RNatCell.zWordCode cell) RNatSort.centre hZ).symm h)).submatrix
    Prod.fst Prod.fst)

end SymPlGH.Evaluation.Odd.Record.Notation.σC

namespace SymPlGH.Evaluation.Odd.Record.Notation.vSC_2

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs «EbC» in
/-- `vSC` abbreviates a term built from `c`. -/
scoped notation "vSC" => (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K)
  (a : Fin (X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) =>
    (RNatCell.HeadsAtOpened.vSel cell H HL LR c a : (BIC).data.cw.vacua.V))

end SymPlGH.Evaluation.Odd.Record.Notation.vSC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.vSB

set_option hygiene false in
open scoped «EbC» in
/-- `vSB` abbreviates a term built from `c`. -/
scoped notation "vSB" => (fun (c : (X.bendWireDatum (EbC) false).Reg → X.L.K)
  (a : Fin (X.fusedInputsSys (EbC).srt (EbC).rs (EbC).readerL (EbC).readerLaws).datum.slotMatePieces) =>
    (RNatCell.HeadsAtOpened.vSel cell H HL LR c a : BI.data.cw.vacua.V))

end SymPlGH.Evaluation.Odd.Record.Notation.vSB

namespace SymPlGH.Evaluation.Odd.Record.Notation.hδC_2

set_option hygiene false in
open scoped «NpC» in
/-- `hδC` abbreviates a term built from `NpC`. -/
scoped notation "hδC" => (NpC).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
  (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) (RNatCell.cellPlacement_jActualAdj cell _ L _) hHA rfl

end SymPlGH.Evaluation.Odd.Record.Notation.hδC_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.RbZ

set_option hygiene false in
open scoped IbZ_WbZ in
/-- `RbZ` abbreviates `(IbZ).datum.adjoinWire (WbZ)`. -/
scoped notation "RbZ" => (IbZ).datum.adjoinWire (WbZ)

end SymPlGH.Evaluation.Odd.Record.Notation.RbZ

namespace SymPlGH.Evaluation.Odd.Record.Notation.PremC_3

set_option hygiene false in
open scoped SymPlGH.Evaluation.Odd.Record.BentInputs «hcC» «hδC» in
/-- `PremC` abbreviates a term built from `BIC`. -/
scoped notation "PremC" => (BIC).data.premises (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
  (hδC) hsupp
  ((BIC).data.readers (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) (hδC) hsupp hw)
    ((BIC).data.physVacua (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) (hδC) hav hsupp hc₀)
  ((BIC).data_dB ▸ hcC)

end SymPlGH.Evaluation.Odd.Record.Notation.PremC_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.baseWJ_rdWJ

set_option hygiene false in
open scoped IbJ_WbJ_etc_2 in
/-- `baseWJ` abbreviates a term built from `wemb`. -/
scoped notation "baseWJ" => (wemb ∘ (IbJ).datum.smBase : Fin (IbJ).datum.slotMatePieces → Fin (RbJ).letters)

set_option hygiene false in
open scoped IbJ_WbJ_etc_2 in
/-- `rdWJ` abbreviates `RecordDatum.wireSmReader (WbJ) (IbJ).laws`. -/
scoped notation "rdWJ" => RecordDatum.wireSmReader (WbJ) (IbJ).laws

end SymPlGH.Evaluation.Odd.Record.Notation.baseWJ_rdWJ
