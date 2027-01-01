module

public import Mathlib
public import Mathlib.CategoryTheory.Category.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Shore`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Shore` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.rPL

set_option hygiene false in
/-- `rPL` abbreviates a term built from `famCellProbeRangeL`. -/
scoped notation "rPL" => famCellProbeRangeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.rPL

namespace SymPlGH.Evaluation.Odd.Record.Notation.rPR

set_option hygiene false in
/-- `rPR` abbreviates a term built from `famCellProbeRangeR`. -/
scoped notation "rPR" => famCellProbeRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.rPR

namespace SymPlGH.Evaluation.Odd.Record.Notation.Fix

set_option hygiene false in
/-- `Fix` abbreviates a term built from `famLifts_fix`. -/
scoped notation "Fix" => famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Fix

namespace SymPlGH.Evaluation.Odd.Record.Notation.Hut

set_option hygiene false in
/-- `Hut` abbreviates a term built from `famHut`. -/
scoped notation "Hut" => famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Hut

namespace SymPlGH.Evaluation.Odd.Record.Notation.hsdcR

set_option hygiene false in
/-- `hsdcR` abbreviates a term built from `M.rightSide.shoreEnd_snakeDual`. -/
scoped notation "hsdcR" => M.rightSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1

end SymPlGH.Evaluation.Odd.Record.Notation.hsdcR

namespace SymPlGH.Evaluation.Odd.Record.Notation.hsdR

set_option hygiene false in
/-- `hsdR` abbreviates a term built from `fam_snake_dual`. -/
scoped notation "hsdR" => fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)

end SymPlGH.Evaluation.Odd.Record.Notation.hsdR

namespace SymPlGH.Evaluation.Odd.Record.Notation.uL

set_option hygiene false in
/-- `uL` abbreviates a term built from `famLetterTwist`. -/
scoped notation "uL" => famLetterTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
  c₀ g

end SymPlGH.Evaluation.Odd.Record.Notation.uL

namespace SymPlGH.Evaluation.Odd.Record.Notation.sl

set_option hygiene false in
/-- `sl` abbreviates `M.outerFamily.slotAt O.sort false l`. -/
scoped notation "sl" => M.outerFamily.slotAt O.sort false l

end SymPlGH.Evaluation.Odd.Record.Notation.sl

namespace SymPlGH.Evaluation.Odd.Record.Notation.sl'

set_option hygiene false in
/-- `sl'` abbreviates `M.outerFamily.slotAt O.sort false l'`. -/
scoped notation "sl'" => M.outerFamily.slotAt O.sort false l'

end SymPlGH.Evaluation.Odd.Record.Notation.sl'

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwR

set_option hygiene false in
open scoped «sl» «sl'» in
/-- `TwR` abbreviates a term built from `M.rightSide.twistProbe`. -/
scoped notation "TwR" => M.rightSide.twistProbe O hV hp h_vv g (sl) (sl') hgl pDR pAL pR1 pRv
  (M.outerFamily.sort_slotAt false l)

end SymPlGH.Evaluation.Odd.Record.Notation.TwR

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwCutι

set_option hygiene false in
open scoped «sl» «sl'» in
/-- `TwCutι` abbreviates `M.rightSide.twistCutDι O hV hp h_vv g (sl) (sl') hgl pDR`. -/
scoped notation "TwCutι" => M.rightSide.twistCutDι O hV hp h_vv g (sl) (sl') hgl pDR

end SymPlGH.Evaluation.Odd.Record.Notation.TwCutι

namespace SymPlGH.Evaluation.Odd.Record.Notation.srcTw

set_option hygiene false in
/-- `srcTw` abbreviates a term built from `twistCarrierHom`. -/
scoped notation "srcTw" => twistCarrierHom O.res hV hp h_vv g (M.srcR1_hom.smul (hadamardClassScale (Fin q))) pR1 pL1

end SymPlGH.Evaluation.Odd.Record.Notation.srcTw

namespace SymPlGH.Evaluation.Odd.Record.Notation.PTR

set_option hygiene false in
/-- `PTR` abbreviates a term built from `famProbeTwistR`. -/
scoped notation "PTR" => famProbeTwistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
  c₀ g l l' hgl

end SymPlGH.Evaluation.Odd.Record.Notation.PTR

namespace SymPlGH.Evaluation.Odd.Record.Notation.hsdL

set_option hygiene false in
/-- `hsdL` abbreviates a term built from `fam_snake_dual`. -/
scoped notation "hsdL" => fam_snake_dual M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)

end SymPlGH.Evaluation.Odd.Record.Notation.hsdL

namespace SymPlGH.Evaluation.Odd.Record.Notation.TW

set_option hygiene false in
/-- `TW` abbreviates `Detectors.Alpha.pw [true, false, true, false] 2`. -/
scoped notation "TW" => Detectors.Alpha.pw [true, false, true, false] 2

end SymPlGH.Evaluation.Odd.Record.Notation.TW

namespace SymPlGH.Evaluation.Odd.Record.Notation.UW

set_option hygiene false in
/-- `UW` abbreviates `[true, false, true, false]`. -/
scoped notation "UW" => [true, false, true, false]

end SymPlGH.Evaluation.Odd.Record.Notation.UW

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwL

set_option hygiene false in
/-- `TwL` abbreviates a term built from `famLiftTwistL`. -/
scoped notation "TwL" => famLiftTwistL M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
  h_vv c₀

end SymPlGH.Evaluation.Odd.Record.Notation.TwL

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwR_2

set_option hygiene false in
/-- `TwR` abbreviates a term built from `famLiftTwistR`. -/
scoped notation "TwR" => famLiftTwistR M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
  h_vv c₀

end SymPlGH.Evaluation.Odd.Record.Notation.TwR_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.Sym

set_option hygiene false in
/-- `Sym` abbreviates a term built from `famLiftTwist_symm`. -/
scoped notation "Sym" => famLiftTwist_symm M @xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw
  h_vv c₀

end SymPlGH.Evaluation.Odd.Record.Notation.Sym

namespace SymPlGH.Evaluation.Odd.Record.Notation.pjL

set_option hygiene false in
/-- `pjL` abbreviates a term built from `famExchLift_projL`. -/
scoped notation "pjL" => famExchLift_projL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.pjL

namespace SymPlGH.Evaluation.Odd.Record.Notation.pjR

set_option hygiene false in
/-- `pjR` abbreviates a term built from `famExchLift_projR`. -/
scoped notation "pjR" => famExchLift_projR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.pjR

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwL_2

set_option hygiene false in
/-- `TwL` abbreviates a term built from `famLiftTwistL`. -/
scoped notation "TwL" => famLiftTwistL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
  c₀ g r₀ j' hgj

end SymPlGH.Evaluation.Odd.Record.Notation.TwL_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.VacE

set_option hygiene false in
/-- `VacE` abbreviates a term built from `famVacE`. -/
scoped notation "VacE" => famVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

end SymPlGH.Evaluation.Odd.Record.Notation.VacE

namespace SymPlGH.Evaluation.Odd.Record.Notation.VacLift

set_option hygiene false in
/-- `VacLift` abbreviates a term built from `famVacLift`. -/
scoped notation "VacLift" => famVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

end SymPlGH.Evaluation.Odd.Record.Notation.VacLift

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwVac

set_option hygiene false in
open scoped CategoryTheory «TwCutι» in
/-- `TwVac` abbreviates a term built from `TwCutι`. -/
scoped notation "TwVac" => (TwCutι) ≫ twistCarrierHom O.res hV hp h_vv g (M.rightVacuum d).hom pDR pDR ≫
  BimCat.Twisted.Hom.adj (TwCutι)

end SymPlGH.Evaluation.Odd.Record.Notation.TwVac

namespace SymPlGH.Evaluation.Odd.Record.Notation.LIn

set_option hygiene false in
/-- `LIn` abbreviates a term built from `cellLeftInputs`. -/
scoped notation "LIn" => cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
    hw

end SymPlGH.Evaluation.Odd.Record.Notation.LIn

namespace SymPlGH.Evaluation.Odd.Record.Notation.RIn

set_option hygiene false in
/-- `RIn` abbreviates a term built from `cellRightInputs`. -/
scoped notation "RIn" => cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  hw

end SymPlGH.Evaluation.Odd.Record.Notation.RIn

namespace SymPlGH.Evaluation.Odd.Record.Notation.Actc

set_option hygiene false in
/-- `Actc` abbreviates a term built from `cellChainAct`. -/
scoped notation "Actc" =>
  cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Actc

namespace SymPlGH.Evaluation.Odd.Record.Notation.rTL

set_option hygiene false in
/-- `rTL` abbreviates a term built from `famCellLiftDataL`. -/
scoped notation "rTL" => famCellLiftDataL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw c₀ d

end SymPlGH.Evaluation.Odd.Record.Notation.rTL

namespace SymPlGH.Evaluation.Odd.Record.Notation.rTR

set_option hygiene false in
/-- `rTR` abbreviates a term built from `famCellLiftDataR`. -/
scoped notation "rTR" => famCellLiftDataR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw c₀ d

end SymPlGH.Evaluation.Odd.Record.Notation.rTR

namespace SymPlGH.Evaluation.Odd.Record.Notation.hSc

set_option hygiene false in
/-- `hSc` abbreviates `famExch_slotExchange M xfer O positive conj keep roots g`. -/
scoped notation "hSc" => famExch_slotExchange M xfer O positive conj keep roots g

end SymPlGH.Evaluation.Odd.Record.Notation.hSc

namespace SymPlGH.Evaluation.Odd.Record.Notation.uP

set_option hygiene false in
/-- `uP` abbreviates a term built from `famPassage_hom_unitary`. -/
scoped notation "uP" => famPassage_hom_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

end SymPlGH.Evaluation.Odd.Record.Notation.uP

namespace SymPlGH.Evaluation.Odd.Record.Notation.sj

set_option hygiene false in
/-- `sj` abbreviates `M.outerFamily.slotAt O.sort true j`. -/
scoped notation "sj" => M.outerFamily.slotAt O.sort true j

end SymPlGH.Evaluation.Odd.Record.Notation.sj

namespace SymPlGH.Evaluation.Odd.Record.Notation.sj'

set_option hygiene false in
/-- `sj'` abbreviates `M.outerFamily.slotAt O.sort true j'`. -/
scoped notation "sj'" => M.outerFamily.slotAt O.sort true j'

end SymPlGH.Evaluation.Odd.Record.Notation.sj'

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwL_3

set_option hygiene false in
open scoped «sj» «sj'» in
/-- `TwL` abbreviates a term built from `M.leftSide.twistProbe`. -/
scoped notation "TwL" => M.leftSide.twistProbe O hV hp h_vv g (sj) (sj') hgj pDL pAR pL1 pLv
  (M.outerFamily.sort_slotAt true j)

end SymPlGH.Evaluation.Odd.Record.Notation.TwL_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwCutι_2

set_option hygiene false in
open scoped «sj» «sj'» in
/-- `TwCutι` abbreviates `M.leftSide.twistCutDι O hV hp h_vv g (sj) (sj') hgj pDL`. -/
scoped notation "TwCutι" => M.leftSide.twistCutDι O hV hp h_vv g (sj) (sj') hgj pDL

end SymPlGH.Evaluation.Odd.Record.Notation.TwCutι_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.PTL

set_option hygiene false in
/-- `PTL` abbreviates a term built from `famProbeTwistL`. -/
scoped notation "PTL" => famProbeTwistL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
  c₀ g j j' hgj

end SymPlGH.Evaluation.Odd.Record.Notation.PTL

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwVac_2

set_option hygiene false in
open scoped CategoryTheory TwCutι_2 in
/-- `TwVac` abbreviates a term built from `TwCutι`. -/
scoped notation "TwVac" => (TwCutι) ≫ twistCarrierHom O.res hV hp h_vv g (M.leftVacuum d).hom pDL pDL ≫
  BimCat.Twisted.Hom.adj (TwCutι)

end SymPlGH.Evaluation.Odd.Record.Notation.TwVac_2

namespace SymPlGH.Evaluation.Odd.Record.Notation.UReal

set_option hygiene false in
/-- `UReal` abbreviates a term built from `famUnitReal`. -/
scoped notation "UReal" => famUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

end SymPlGH.Evaluation.Odd.Record.Notation.UReal

namespace SymPlGH.Evaluation.Odd.Record.Notation.PrR

set_option hygiene false in
/-- `PrR` abbreviates a term built from `famCellProj_trR`. -/
scoped notation "PrR" => famCellProj_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀ d

end SymPlGH.Evaluation.Odd.Record.Notation.PrR

namespace SymPlGH.Evaluation.Odd.Record.Notation.PrL

set_option hygiene false in
/-- `PrL` abbreviates a term built from `famCellProj_trL`. -/
scoped notation "PrL" => famCellProj_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw c₀ d

end SymPlGH.Evaluation.Odd.Record.Notation.PrL

namespace SymPlGH.Evaluation.Odd.Record.Notation.FAct

set_option hygiene false in
/-- `FAct` abbreviates a term built from `famAct`. -/
scoped notation "FAct" => famAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

end SymPlGH.Evaluation.Odd.Record.Notation.FAct

namespace SymPlGH.Evaluation.Odd.Record.Notation.FHa

set_option hygiene false in
/-- `FHa` abbreviates a term built from `fam_shore_actual`. -/
scoped notation "FHa" => fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

end SymPlGH.Evaluation.Odd.Record.Notation.FHa

namespace SymPlGH.Evaluation.Odd.Record.Notation.TwR_3

set_option hygiene false in
/-- `TwR` abbreviates a term built from `famLiftTwistR`. -/
scoped notation "TwR" => famLiftTwistR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv
  c₀ g l₀ l' hgl

end SymPlGH.Evaluation.Odd.Record.Notation.TwR_3

namespace SymPlGH.Evaluation.Odd.Record.Notation.VacPow

set_option hygiene false in
/-- `VacPow` abbreviates a term built from `famVacPow`. -/
scoped notation "VacPow" => famVacPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

end SymPlGH.Evaluation.Odd.Record.Notation.VacPow

namespace SymPlGH.Evaluation.Odd.Record.Notation.EDag

set_option hygiene false in
/-- `EDag` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDag" => ReadWords.dagger (ReadWords.extRead (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
  positive conj keep roots C finite) (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

end SymPlGH.Evaluation.Odd.Record.Notation.EDag

namespace SymPlGH.Evaluation.Odd.Record.Notation.EAct

set_option hygiene false in
/-- `EAct` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "EAct" => ReadWords.extAct (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores.read
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).base)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).j)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).iso)
  (fun a => (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw a).proj)

end SymPlGH.Evaluation.Odd.Record.Notation.EAct
