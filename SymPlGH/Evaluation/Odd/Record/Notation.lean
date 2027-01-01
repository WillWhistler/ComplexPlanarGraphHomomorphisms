module

public import Mathlib
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record`

Notations that several files of `SymPlGH/Evaluation/Odd/Record` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.Lp

set_option hygiene false in
/-- `Lp` abbreviates `FramedCyclicPresentation.localPalette D period`. -/
scoped notation "Lp" => FramedCyclicPresentation.localPalette D period

end SymPlGH.Evaluation.Odd.Record.Notation.Lp

namespace SymPlGH.Evaluation.Odd.Record.Notation.cw

set_option hygiene false in
open scoped «Lp» in
/-- `cw` abbreviates a term built from `chargeWord`. -/
scoped notation "cw" =>
  chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.cw

namespace SymPlGH.Evaluation.Odd.Record.Notation.pcc

set_option hygiene false in
/-- `pcc j` abbreviates a term built from `frobPairCarrier`. -/
scoped notation "pcc" j => (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass

end SymPlGH.Evaluation.Odd.Record.Notation.pcc

namespace SymPlGH.Evaluation.Odd.Record.Notation.JI

set_option hygiene false in
/-- `JI j` abbreviates a term built from `JointIdx₄`. -/
scoped notation "JI" j:max => JointIdx₄ (F := (openedNewCodes Dt L).family) (Sum.inl false) (Sum.inl true)
  (Sum.inr RNatSort.centre) (Sum.inr (RNatSort.comp j))

end SymPlGH.Evaluation.Odd.Record.Notation.JI

namespace SymPlGH.Evaluation.Odd.Record.Notation.PW

set_option hygiene false in
/-- `PW j` abbreviates a term built from `WordIdx`. -/
scoped notation "PW" j:max => WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)

end SymPlGH.Evaluation.Odd.Record.Notation.PW

namespace SymPlGH.Evaluation.Odd.Record.Notation.HJ

set_option hygiene false in
/-- `HJ j` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HJ" j:max => ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H

end SymPlGH.Evaluation.Odd.Record.Notation.HJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.HZ

set_option hygiene false in
/-- `HZ` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HZ" => ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H

end SymPlGH.Evaluation.Odd.Record.Notation.HZ

namespace SymPlGH.Evaluation.Odd.Record.Notation.A1

set_option hygiene false in
/-- `A1 j t` abbreviates a term built from `Charged.keptSel`. -/
scoped notation "A1" j:max t:max => Charged.keptSel period (Dt t).passV (Dt t).passW
  (Charged.chargeOf period (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))
  (Charged.isKeptD_pairDeg period _)

end SymPlGH.Evaluation.Odd.Record.Notation.A1

namespace SymPlGH.Evaluation.Odd.Record.Notation.PassJ_Fh

set_option hygiene false in
/-- `PassJ j t` abbreviates a term built from `frobPairCarrier`. -/
scoped notation "PassJ" j:max t:max =>
  (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t

set_option hygiene false in
open scoped Matrix in
/-- `Fh j pL pR` abbreviates a term built from `carriedFibre`. -/
scoped notation "Fh" j:max pL:max pR:max =>
  (carriedFibre (PassJ j (Sum.inl false)) (fun g => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) false j)
    g)ᴴ) pL * carriedFibre (PassJ j (Sum.inl true))
      (fun g => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) g)ᴴ) pR)

end SymPlGH.Evaluation.Odd.Record.Notation.PassJ_Fh

namespace SymPlGH.Evaluation.Odd.Record.Notation.PassF_Dh

set_option hygiene false in
/-- `PassF j t` abbreviates a term built from `pairFirstCarrier`. -/
scoped notation "PassF" j:max t:max =>
  (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t

set_option hygiene false in
/-- `Dh j hL hR` abbreviates a term built from `passageBlock`. -/
scoped notation "Dh" j:max hL:max hR:max =>
  (passageBlock (PassF j (Sum.inl false)) (copiedPt S false) hL *
    passageBlock (PassF j (Sum.inl true)) (copiedPt S true) hR)

end SymPlGH.Evaluation.Odd.Record.Notation.PassF_Dh

namespace SymPlGH.Evaluation.Odd.Record.Notation.HL_HR

set_option hygiene false in
/-- `HL` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl false)).H`. -/
scoped notation "HL" => ((openedNewCodes Dt L).family.code (Sum.inl false)).H

set_option hygiene false in
/-- `HR` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl true)).H`. -/
scoped notation "HR" => ((openedNewCodes Dt L).family.code (Sum.inl true)).H

end SymPlGH.Evaluation.Odd.Record.Notation.HL_HR

namespace SymPlGH.Evaluation.Odd.Record.Notation.GE

set_option hygiene false in
/-- `GE` abbreviates a term built from `ReadWords.functor`. -/
scoped notation "GE" => ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)

end SymPlGH.Evaluation.Odd.Record.Notation.GE

namespace SymPlGH.Evaluation.Odd.Record.Notation.mN

set_option hygiene false in
/-- `mN` abbreviates `rnatMatch L M xfer O positive conj keep roots`. -/
scoped notation "mN" => rnatMatch L M xfer O positive conj keep roots

end SymPlGH.Evaluation.Odd.Record.Notation.mN

namespace SymPlGH.Evaluation.Odd.Record.Notation.hN

set_option hygiene false in
/-- `hN` abbreviates a term built from `rnat_h_letter`. -/
scoped notation "hN" => rnat_h_letter L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.hN

namespace SymPlGH.Evaluation.Odd.Record.Notation.SN

set_option hygiene false in
/-- `SN` abbreviates `rnatPlacement L M xfer O positive conj keep roots`. -/
scoped notation "SN" => rnatPlacement L M xfer O positive conj keep roots

end SymPlGH.Evaluation.Odd.Record.Notation.SN

namespace SymPlGH.Evaluation.Odd.Record.Notation.GW

set_option hygiene false in
/-- `GW` abbreviates a term built from `ReadWords.functor`. -/
scoped notation "GW" => ReadWords.functor (ReadWords.extRead
  (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
  (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read)

end SymPlGH.Evaluation.Odd.Record.Notation.GW

namespace SymPlGH.Evaluation.Odd.Record.Notation.ExtN

set_option hygiene false in
/-- `ExtN` abbreviates a term built from `famExt`. -/
scoped notation "ExtN" => famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.ExtN

namespace SymPlGH.Evaluation.Odd.Record.Notation.EX_ZS_etc

set_option hygiene false in
/-- `EX` abbreviates `X.extendedReadersOfOpened J hmemJ hrightJ`. -/
scoped notation "EX" => X.extendedReadersOfOpened J hmemJ hrightJ

set_option hygiene false in
/-- `IK` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "IK" => (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).L

set_option hygiene false in
/-- `ZS j t` abbreviates a term built from `placeSlice`. -/
scoped notation "ZS" j:max t:max => (placeSlice (ρZ j) t : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
  (chargedPair period j)) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ)

end SymPlGH.Evaluation.Odd.Record.Notation.EX_ZS_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.FamN

set_option hygiene false in
/-- `FamN` abbreviates `(openedNewCodes Dt L).family`. -/
scoped notation "FamN" => (openedNewCodes Dt L).family

end SymPlGH.Evaluation.Odd.Record.Notation.FamN

namespace SymPlGH.Evaluation.Odd.Record.Notation.HAct

set_option hygiene false in
/-- `HAct o j` abbreviates `headAction (Dt := Dt) (L := L) (copiedPt S) o j`. -/
scoped notation "HAct" o:max j:max => headAction (Dt := Dt) (L := L) (copiedPt S) o j

end SymPlGH.Evaluation.Odd.Record.Notation.HAct

namespace SymPlGH.Evaluation.Odd.Record.Notation.PassN

set_option hygiene false in
/-- `PassN j` abbreviates a term built from `frobPairCarrier`. -/
scoped notation "PassN" j:max => (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass

end SymPlGH.Evaluation.Odd.Record.Notation.PassN

namespace SymPlGH.Evaluation.Odd.Record.Notation.JI_2

set_option hygiene false in
open scoped «FamN» in
/-- `JI j` abbreviates a term built from `JointIdx₄`. -/
scoped notation "JI" j:max => JointIdx₄ (F := FamN) (Sum.inl false) (Sum.inl true) (Sum.inr RNatSort.centre)
  (Sum.inr (RNatSort.comp j))

end SymPlGH.Evaluation.Odd.Record.Notation.JI_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.HLn_HRn

set_option hygiene false in
/-- `HLn` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl false)).H`. -/
scoped notation "HLn" => ((openedNewCodes Dt L).family.code (Sum.inl false)).H

set_option hygiene false in
/-- `HRn` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl true)).H`. -/
scoped notation "HRn" => ((openedNewCodes Dt L).family.code (Sum.inl true)).H

end SymPlGH.Evaluation.Odd.Record.Notation.HLn_HRn

namespace SymPlGH.Evaluation.Odd.Record.Notation.HJn_HZn_etc

set_option hygiene false in
/-- `PassFN j t` abbreviates a term built from `pairFirstCarrier`. -/
scoped notation "PassFN" j:max t:max =>
  (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t

set_option hygiene false in
/-- `DhN j hL hR` abbreviates a term built from `passageBlock`. -/
scoped notation "DhN" j:max hL:max hR:max =>
  (passageBlock (PassFN j (Sum.inl false)) (copiedPt S false) hL *
    passageBlock (PassFN j (Sum.inl true)) (copiedPt S true) hR)

set_option hygiene false in
/-- `HJn j` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HJn" j:max => ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).H

set_option hygiene false in
/-- `HZn` abbreviates a term built from `openedNewCodes`. -/
scoped notation "HZn" => ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H

end SymPlGH.Evaluation.Odd.Record.Notation.HJn_HZn_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.WY

set_option hygiene false in
/-- `WY a` abbreviates `WordIdx X.base.letterDim (X.pairOf a)`. -/
scoped notation "WY" a:max => WordIdx X.base.letterDim (X.pairOf a)

end SymPlGH.Evaluation.Odd.Record.Notation.WY

namespace SymPlGH.Evaluation.Odd.Record.Notation.Θ

set_option hygiene false in
/-- `Θ` abbreviates `X.legPairReader E.srt E.rs E.img E.act`. -/
scoped notation "Θ" => X.legPairReader E.srt E.rs E.img E.act

end SymPlGH.Evaluation.Odd.Record.Notation.Θ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Bridge

set_option hygiene false in
/-- `Bridge` abbreviates a term built from `famBridge`. -/
scoped notation "Bridge" => famBridge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Bridge

namespace SymPlGH.Evaluation.Odd.Record.Notation.Er

set_option hygiene false in
/-- `Er` abbreviates `H.refinedExtended HL LR`. -/
scoped notation "Er" => H.refinedExtended HL LR

end SymPlGH.Evaluation.Odd.Record.Notation.Er

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc

set_option hygiene false in
open scoped «Er» in
/-- `Ib` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "Ib" => X.fusedInputsSys (Er).srt (Er).rs (Er).readerL (Er).readerLaws

set_option hygiene false in
open scoped «Er» in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Er).srt (Er).rs (Er).readerL)
  (X.fusedWireSys (Er).srt (Er).rs (Er).readerL false)

set_option hygiene false in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped «Er» in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Er).srt (Er).rs (Er).readerL)
  (X.fusedWire_lawsSys (Er).srt (Er).rs (Er).readerL false)

set_option hygiene false in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.IX_PC_etc

set_option hygiene false in
open scoped Kronecker in
/-- `GLα` abbreviates a term built from `X.blockE`. -/
scoped notation "GLα" => X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
  (WordIdx X.base.letterDim (X.pairOf a)) ℂ)

set_option hygiene false in
open scoped Kronecker in
/-- `GRα` abbreviates a term built from `Matrix`. -/
scoped notation "GRα" => (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
  (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ X.blockE α

set_option hygiene false in
/-- `IX` abbreviates a term built from `Fin`. -/
scoped notation "IX" => Fin (E.rs a).n × (H₀.Cut a × Fin (X.base.slots (Sum.inr RNatSort.centre)))

set_option hygiene false in
/-- `PC` abbreviates a term built from `H₀.cut`. -/
scoped notation "PC" => H₀.cut a p.2.1 * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a))
  (Sum.inr RNatSort.centre) (ρZ a) p.2.2 * X.legPairReader E.srt E.rs E.img E.act a p.1

end SymPlGH.Evaluation.Odd.Record.Notation.IX_PC_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Fm

set_option hygiene false in
/-- `Fm` abbreviates `M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv`. -/
scoped notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

end SymPlGH.Evaluation.Odd.Record.Notation.Fm

namespace SymPlGH.Evaluation.Odd.Record.Notation.Act

set_option hygiene false in
/-- `Act` abbreviates a term built from `pairAct`. -/
scoped notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

end SymPlGH.Evaluation.Odd.Record.Notation.Act

namespace SymPlGH.Evaluation.Odd.Record.Notation.GW_2

set_option hygiene false in
open scoped «Act» «Fm» in
/-- `GW` abbreviates a term built from `ReadWords.functor`. -/
scoped notation "GW" => ReadWords.functor (ReadWords.extRead (Act) (Fm).toShores.read)

end SymPlGH.Evaluation.Odd.Record.Notation.GW_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Tlf

set_option hygiene false in
/-- `Tlf` abbreviates a term built from `famTwistLines`. -/
scoped notation "Tlf" =>
  famTwistLines M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Tlf

namespace SymPlGH.Evaluation.Odd.Record.Notation.Lifts

set_option hygiene false in
open scoped «Act» «Fm» in
/-- `Lifts` abbreviates a term built from `x`. -/
scoped notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
    (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
    (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
    (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
    (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) (ofLex x)

end SymPlGH.Evaluation.Odd.Record.Notation.Lifts

namespace SymPlGH.Evaluation.Odd.Record.Notation.Dw

set_option hygiene false in
open scoped «Lifts» in
/-- `Dw` abbreviates `wireWordsChainData (Lifts) kP kQ`. -/
scoped notation "Dw" => wireWordsChainData (Lifts) kP kQ

end SymPlGH.Evaluation.Odd.Record.Notation.Dw

namespace SymPlGH.Evaluation.Odd.Record.Notation.aY_bY_etc

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `ZY c` abbreviates a term built from `Rb`. -/
scoped notation "ZY" c:max => ((Rb).rightMul ((Rb).prod (Rb).unit (yZ c))).map X.L.complexEmbedding

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `aY h` abbreviates a term built from `Rb`. -/
scoped notation "aY" h:max => ((Rb).rightMul ((Rb).prod (Rb).unit (yL h))).map X.L.complexEmbedding

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `bY h` abbreviates a term built from `Rb`. -/
scoped notation "bY" h:max => ((Rb).rightMul ((Rb).prod (Rb).unit (yR h))).map X.L.complexEmbedding

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `baseW` abbreviates a term built from `RecordDatum.wemb`. -/
scoped notation "baseW" => (RecordDatum.wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `eW` abbreviates a term built from `RecordDatum.slotWordEquiv`. -/
scoped notation "eW" => RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1)

end SymPlGH.Evaluation.Odd.Record.Notation.aY_bY_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.PWn

set_option hygiene false in
/-- `PWn j` abbreviates a term built from `WordIdx`. -/
scoped notation "PWn" j:max => WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)

end SymPlGH.Evaluation.Odd.Record.Notation.PWn

namespace SymPlGH.Evaluation.Odd.Record.Notation.𝔻_𝔼

set_option hygiene false in
/-- `𝔻` abbreviates `(⟨[d]⟩ : WordCat laws)`. -/
scoped notation "𝔻" => (⟨[d]⟩ : WordCat laws)

set_option hygiene false in
/-- `𝔼` abbreviates `(⟨[R.dual d]⟩ : WordCat laws)`. -/
scoped notation "𝔼" => (⟨[R.dual d]⟩ : WordCat laws)

end SymPlGH.Evaluation.Odd.Record.Notation.𝔻_𝔼

namespace SymPlGH.Evaluation.Odd.Record.Notation.𝔹

set_option hygiene false in
/-- `𝔹` abbreviates `(⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)`. -/
scoped notation "𝔹" => (⟨[d, R.dual d, d, R.dual d]⟩ : WordCat laws)

end SymPlGH.Evaluation.Odd.Record.Notation.𝔹

namespace SymPlGH.Evaluation.Odd.Record.Notation.n

set_option hygiene false in
/-- `a ⊠ b` abbreviates `@ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ a b`. -/
scoped notation:70 a " ⊠ " b:71 => @ExactPairing.tensor (WordCat laws) _ _ _ _ _ _ a b

end SymPlGH.Evaluation.Odd.Record.Notation.n

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc_2

set_option hygiene false in
open scoped «Er» in
/-- `Ib` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "Ib" => X.fusedInputsSys (Er).srt (Er).rs (Er).readerL (Er).readerLaws

set_option hygiene false in
open scoped «Er» in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Er).srt (Er).rs (Er).readerL)
  (X.fusedWireSys (Er).srt (Er).rs (Er).readerL false)

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped «Er» in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Er).srt (Er).rs (Er).readerL)
  (X.fusedWire_lawsSys (Er).srt (Er).rs (Er).readerL false)

set_option hygiene false in
open scoped Ib_Wb_etc in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.Notation.Ib_Wb_etc_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.mZ

set_option hygiene false in
/-- `mZ` abbreviates a term built from `FrobCode.m`. -/
scoped notation "mZ" => FrobCode.m ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre))

end SymPlGH.Evaluation.Odd.Record.Notation.mZ

namespace SymPlGH.Evaluation.Odd.Record.Notation.Real

set_option hygiene false in
/-- `Real` abbreviates a term built from `famUnitReal`. -/
scoped notation "Real" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Real

namespace SymPlGH.Evaluation.Odd.Record.Notation.cwi

set_option hygiene false in
open scoped «Lp» in
/-- `cwi` abbreviates a term built from `chargeWordIndex`. -/
scoped notation "cwi" =>
  chargeWordIndex (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.cwi

namespace SymPlGH.Evaluation.Odd.Record.Notation.XN_RuN_etc

set_option hygiene false in
/-- `FixN` abbreviates `native_fix X fix`. -/
scoped notation "FixN" => native_fix X fix

set_option hygiene false in
/-- `GramN` abbreviates `native_gram X hn gram`. -/
scoped notation "GramN" => native_gram X hn gram

set_option hygiene false in
/-- `HruN` abbreviates `fun k => (ChainData.nativeUnits U hU k).unit_retract`. -/
scoped notation "HruN" => fun k => (ChainData.nativeUnits U hU k).unit_retract

set_option hygiene false in
/-- `HutN` abbreviates `native_hut B.real hut`. -/
scoped notation "HutN" => native_hut B.real hut

set_option hygiene false in
/-- `LawN` abbreviates `fun x => TotalZeroLift.native_anchorLaw _ _ _ (law x)`. -/
scoped notation "LawN" => fun x => TotalZeroLift.native_anchorLaw _ _ _ (law x)

set_option hygiene false in
/-- `RuN` abbreviates `fun k => (ChainData.nativeUnits U hU k).retract`. -/
scoped notation "RuN" => fun k => (ChainData.nativeUnits U hU k).retract

set_option hygiene false in
/-- `SymmN` abbreviates `native_liftSymm B.real X symm`. -/
scoped notation "SymmN" => native_liftSymm B.real X symm

set_option hygiene false in
/-- `XN` abbreviates `nativeLifts (S := S) (side := side) X`. -/
scoped notation "XN" => nativeLifts (S := S) (side := side) X

end SymPlGH.Evaluation.Odd.Record.Notation.XN_RuN_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.FmN

set_option hygiene false in
/-- `FmN` abbreviates `M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv`. -/
scoped notation "FmN" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

end SymPlGH.Evaluation.Odd.Record.Notation.FmN

namespace SymPlGH.Evaluation.Odd.Record.Notation.rlN

set_option hygiene false in
/-- `rlN` abbreviates a term built from `famRangeM`. -/
scoped notation "rlN" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

end SymPlGH.Evaluation.Odd.Record.Notation.rlN

namespace SymPlGH.Evaluation.Odd.Record.Notation.cw_2

set_option hygiene false in
open scoped «Lp» in
/-- `cw` abbreviates a term built from `chargeWord`. -/
scoped notation "cw" =>
  chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.cw_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.cwi_2

set_option hygiene false in
open scoped «Lp» in
/-- `cwi` abbreviates a term built from `chargeWordIndex`. -/
scoped notation "cwi" =>
  chargeWordIndex (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)

end SymPlGH.Evaluation.Odd.Record.Notation.cwi_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Dc

set_option hygiene false in
/-- `Dc` abbreviates `R.withCoupons n cin cout cp`. -/
scoped notation "Dc" => R.withCoupons n cin cout cp

end SymPlGH.Evaluation.Odd.Record.Notation.Dc

namespace SymPlGH.Evaluation.Odd.Record.Notation.lc

set_option hygiene false in
/-- `lc` abbreviates `withCoupons_laws R n cin cout cp laws`. -/
scoped notation "lc" => withCoupons_laws R n cin cout cp laws

end SymPlGH.Evaluation.Odd.Record.Notation.lc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rn_RLaws_etc

set_option hygiene false in
/-- `RLaws` abbreviates `X.adjoinWireDatum_laws E s`. -/
scoped notation "RLaws" => X.adjoinWireDatum_laws E s

set_option hygiene false in
/-- `Rb` abbreviates `X.bendWireDatum E s`. -/
scoped notation "Rb" => X.bendWireDatum E s

set_option hygiene false in
/-- `Rn` abbreviates `X.adjoinWireDatum E s`. -/
scoped notation "Rn" => X.adjoinWireDatum E s

end SymPlGH.Evaluation.Odd.Record.Notation.Rn_RLaws_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.lawsb

set_option hygiene false in
/-- `lawsb` abbreviates `X.bendWireDatum_laws E s`. -/
scoped notation "lawsb" => X.bendWireDatum_laws E s

end SymPlGH.Evaluation.Odd.Record.Notation.lawsb

namespace SymPlGH.Evaluation.Odd.Record.Notation.KJ

set_option hygiene false in
/-- `KJ j` abbreviates a term built from `openedNewCodes`. -/
scoped notation "KJ" j:max => (openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))

end SymPlGH.Evaluation.Odd.Record.Notation.KJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.FP

set_option hygiene false in
/-- `FP` abbreviates a term built from `Cr.framePlacement`. -/
scoped notation "FP" => Cr.framePlacement E full ew C letterWord letterChart letterIso letterTyped letterWire

end SymPlGH.Evaluation.Odd.Record.Notation.FP

namespace SymPlGH.Evaluation.Odd.Record.Notation.MMFz

set_option hygiene false in
open scoped «FP» in
/-- `MMFz` abbreviates a term built from `mergedMemberFrame`. -/
scoped notation "MMFz" => mergedMemberFrame E R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem

end SymPlGH.Evaluation.Odd.Record.Notation.MMFz

namespace SymPlGH.Evaluation.Odd.Record.Notation.ExtAct

set_option hygiene false in
open scoped «Fm» «rlN» in
/-- `ExtAct` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "ExtAct" => ReadWords.extAct (Fm).toShores.read (fun a => (rlN a).base) (fun a => (rlN a).j)
  (fun a => (rlN a).iso) (fun a => (rlN a).proj)

end SymPlGH.Evaluation.Odd.Record.Notation.ExtAct

namespace SymPlGH.Evaluation.Odd.Record.Notation.HA

set_option hygiene false in
/-- `HA o j` abbreviates a term built from `ResolvedChargedData.headAction`. -/
scoped notation "HA" o:max j:max => ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o j

end SymPlGH.Evaluation.Odd.Record.Notation.HA

namespace SymPlGH.Evaluation.Odd.Record.Notation.ActF_EActF_etc

set_option hygiene false in
/-- `ActF` abbreviates `Fine.pairOpenedAct R hV hp P pass B`. -/
scoped notation "ActF" => Fine.pairOpenedAct R hV hp P pass B

set_option hygiene false in
/-- `EActF` abbreviates a term built from `extAct`. -/
scoped notation "EActF" => extAct Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
  (fun a => (rl a).proj)

set_option hygiene false in
/-- `PrF` abbreviates a term built from `frobeniusInl`. -/
scoped notation "PrF" => frobeniusInl (B' := projRead (act₀ := ActF))
  ((Sh.liftProbe s).toFrobeniusP' (Sh.liftEA_evNorm s))

set_option hygiene false in
/-- `WR` abbreviates a term built from `Record.wordRange`. -/
scoped notation "WR" => Record.wordRange (extRead (ActF) Sh.read) (extRangeLetter rl) A

end SymPlGH.Evaluation.Odd.Record.Notation.ActF_EActF_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.GWX_ExtX

set_option hygiene false in
/-- `ExtX` abbreviates a term built from `famExt`. -/
scoped notation "ExtX" => famExt X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al
  X.pass_r1 X.pass_rv X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots X.hw X.lastCell

set_option hygiene false in
/-- `GWX` abbreviates a term built from `ReadWords.functor`. -/
scoped notation "GWX" => ReadWords.functor (ReadWords.extRead
  (pairAct X.M X.xfer X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_ar X.pass_l1 X.pass_lv X.pass_al X.pass_r1 X.pass_rv
    X.pass_dr OddRNatDatum.colours_pos X.conj X.keep X.roots (oddReplica P) X.finite)
  (X.M.pairFam X.O X.cornerV X.cornerV_mem X.pass_dl X.pass_dr X.pass_al X.pass_ar X.pass_l1 X.pass_lv X.pass_r1
    X.pass_rv).toShores.read)

end SymPlGH.Evaluation.Odd.Record.Notation.GWX_ExtX

namespace SymPlGH.Evaluation.Odd.Record.Notation.T₀

set_option hygiene false in
/-- `T₀` abbreviates `List.replicate (2 * 2 ^ (cc.1 + 1)) false`. -/
scoped notation "T₀" => List.replicate (2 * 2 ^ (cc.1 + 1)) false

end SymPlGH.Evaluation.Odd.Record.Notation.T₀

namespace SymPlGH.Evaluation.Odd.Record.Notation.Hb

set_option hygiene false in
/-- `Hb` abbreviates a term built from `hw`. -/
scoped notation "Hb" => (⟨hw⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))

end SymPlGH.Evaluation.Odd.Record.Notation.Hb

namespace SymPlGH.Evaluation.Odd.Record.Notation.HHb

set_option hygiene false in
/-- `HHb` abbreviates a term built from `tensor`. -/
scoped notation "HHb" => (⟨.tensor hw hw⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))

end SymPlGH.Evaluation.Odd.Record.Notation.HHb
