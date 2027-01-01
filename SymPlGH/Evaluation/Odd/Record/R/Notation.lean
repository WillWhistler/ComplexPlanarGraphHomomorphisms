module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/R`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/R` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.Lpal

set_option hygiene false in
/-- `Lpal` abbreviates `FramedCyclicPresentation.localPalette D period`. -/
scoped notation "Lpal" => FramedCyclicPresentation.localPalette D period

end SymPlGH.Evaluation.Odd.Record.Notation.Lpal

namespace SymPlGH.Evaluation.Odd.Record.Notation.Cr

set_option hygiene false in
/-- `Cr` abbreviates `Np.familyRanges xfer roots C conj keep`. -/
scoped notation "Cr" => Np.familyRanges xfer roots C conj keep

end SymPlGH.Evaluation.Odd.Record.Notation.Cr

namespace SymPlGH.Evaluation.Odd.Record.Notation.fullC_ewC

set_option hygiene false in
/-- `ewC` abbreviates `local_emptyWire xfer S.charts roots C conj keep`. -/
scoped notation "ewC" => local_emptyWire xfer S.charts roots C conj keep

set_option hygiene false in
/-- `fullC` abbreviates `Np.familyRanges_full xfer roots C conj keep`. -/
scoped notation "fullC" => Np.familyRanges_full xfer roots C conj keep

end SymPlGH.Evaluation.Odd.Record.Notation.fullC_ewC

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFP_r

set_option hygiene false in
open scoped «Cr» fullC_ewC in
/-- `WFP` abbreviates a term built from `Cr`. -/
scoped notation "WFP" => (Cr).adjoinWireFramePlacement (fullC) (ewC) Cd R' X E false C positive

end SymPlGH.Evaluation.Odd.Record.Notation.WFP_r

namespace SymPlGH.Evaluation.Odd.Record.Notation.cl

set_option hygiene false in
/-- `cl` abbreviates `X.cellWireLetter R' E`. -/
scoped notation "cl" => X.cellWireLetter R' E

end SymPlGH.Evaluation.Odd.Record.Notation.cl

namespace SymPlGH.Evaluation.Odd.Record.Notation.BFD

set_option hygiene false in
/-- `BFD` abbreviates a term built from `baseFrameData`. -/
scoped notation "BFD" => baseFrameData (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
  (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots

end SymPlGH.Evaluation.Odd.Record.Notation.BFD

namespace SymPlGH.Evaluation.Odd.Record.Notation.E0C

set_option hygiene false in
/-- `E0C` abbreviates a term built from `X.extendedReadersOfOpened`. -/
scoped notation "E0C" => X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)

end SymPlGH.Evaluation.Odd.Record.Notation.E0C

namespace SymPlGH.Evaluation.Odd.Record.Notation.HostC

set_option hygiene false in
/-- `HostC` abbreviates a term built from `cellLastHostN`. -/
scoped notation "HostC" => cellLastHostN cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv) (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots
  cell.d cell.lastSlotL cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw cell.symm

end SymPlGH.Evaluation.Odd.Record.Notation.HostC

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFPc

set_option hygiene false in
/-- `WFPc` abbreviates a term built from `Cr.wireCouponsFramePlacement`. -/
scoped notation "WFPc" => Cr.wireCouponsFramePlacement full ew Cd R X E s Cp positive n cin cout cp

end SymPlGH.Evaluation.Odd.Record.Notation.WFPc

namespace SymPlGH.Evaluation.Odd.Record.Notation.slotC

set_option hygiene false in
/-- `slotC` abbreviates a term built from `mergedSlotPlace`. -/
scoped notation "slotC" => mergedSlotPlace (RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp)
  R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.slotC

namespace SymPlGH.Evaluation.Odd.Record.Notation.typedC

set_option hygiene false in
/-- `typedC` abbreviates a term built from `mergedSlotPlace_typed`. -/
scoped notation "typedC" => mergedSlotPlace_typed (RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp)
  R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.typedC

namespace SymPlGH.Evaluation.Odd.Record.Notation.injC

set_option hygiene false in
/-- `injC` abbreviates a term built from `mergedSlotPlace_injective`. -/
scoped notation "injC" => mergedSlotPlace_injective (RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp)
  R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.injC

namespace SymPlGH.Evaluation.Odd.Record.Notation.WMMc

set_option hygiene false in
open scoped «WFPc» «injC» «slotC» «typedC» in
/-- `WMMc` abbreviates a term built from `mergedMemberFrame`. -/
scoped notation "WMMc" => mergedMemberFrame (RecordDatum.withCoupons (X.adjoinWireDatum E s) n cin cout cp)
  R.toMergedFrameFull slotC typedC injC (WFPc).ZeroMem

end SymPlGH.Evaluation.Odd.Record.Notation.WMMc

namespace SymPlGH.Evaluation.Odd.Record.Notation.ActN

set_option hygiene false in
/-- `ActN` abbreviates a term built from `pairAct`. -/
scoped notation "ActN" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

end SymPlGH.Evaluation.Odd.Record.Notation.ActN

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFP_2

set_option hygiene false in
open scoped «Cr» fullC_ewC in
/-- `WFP` abbreviates a term built from `Cr`. -/
scoped notation "WFP" => (Cr).adjoinWireFramePlacement (fullC) (ewC) Cd R' X E false C positive

end SymPlGH.Evaluation.Odd.Record.Notation.WFP_2
