module

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.NotationBase

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Cell`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Cell` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.RNatCell.Notation`; a file opens with `open scoped` exactly the ones it uses, at the
place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hkR

set_option hygiene false in
/-- `hkR` abbreviates a term built from `cell_D_rangeR`. -/
scoped notation "hkR" => cell_D_rangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hkR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pc

set_option hygiene false in
/-- `Pc` abbreviates a term built from `baseCar`. -/
scoped notation "Pc" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passc

set_option hygiene false in
/-- `passc` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped notation "passc" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UD_WD_etc

set_option hygiene false in
/-- `RHOD` abbreviates a term built from `Equiv.refl`. -/
scoped notation "RHOD" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr
  (liftBaseEquiv Y x).symm)

set_option hygiene false in
/-- `UD` abbreviates `copyWordAt Y d w`. -/
scoped notation "UD" => copyWordAt Y d w

set_option hygiene false in
/-- `COLSD` abbreviates a term built from `RHOD`. -/
scoped notation "COLSD" => (RHOD).trans ((Equiv.refl (Fin Y.O.k)).prodCongr
  (copyAppendEquiv Y UD (copyLiftLetter Y x)).symm)

set_option hygiene false in
/-- `ROWSD` abbreviates a term built from `copyRowsAt`. -/
scoped notation "ROWSD" => copyRowsAt Y (copyLiftLetter Y x) UD (liftBaseEquiv Y x) (copyBaseEquiv Y d w)

set_option hygiene false in
open scoped CategoryTheory in
/-- `RTD` abbreviates a term built from `Fine.rtensor`. -/
scoped notation "RTD" => (Fine.rtensor (copyBase Y (copyLiftLetter Y x)) (copyTransport Y (𝟙 UD))).submatrix
  (RHOD) (RHOD)

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WD` abbreviates `Fine.wordTy (YB) ((CBaseY) w)`. -/
scoped notation "WD" => Fine.wordTy (YB) ((CBaseY) w)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UD_WD_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJX_TDW

set_option hygiene false in
open scoped CategoryTheory «FAlphY» LFX in
/-- `PJX` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "PJX" => (ReadWords.dagger _ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one
  Y.O.res)))).adjoint ((FAlphY).ι (LFX[x])) ≫ (FAlphY).ι (LFX[x])

set_option hygiene false in
open scoped CategoryTheory «PcY» UD_WD_etc in
/-- `TDW` abbreviates a term built from `ltensorMat`. -/
scoped notation "TDW" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y UD)) Y.O.sort Y.O.res.ι)
  (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix (RHOD) (RHOD)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJX_TDW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RZg_RPg_etc

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FEDagY» «TC» «TLX» «ZC» «uX» in
/-- `REg x` abbreviates a term built from `copyTransportE`. -/
scoped notation "REg" x:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLX x)).hom ≫
  (𝟙 ((ExtF).wordObj (TC (ZC))) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫
  ((ExtF).appendIso (TC (ZC)) (TLX x)).inv)).submatrix (CWE (TC (ZC) ++ TLX x)) (CWE (TC (ZC) ++ TLX x))

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FB» «TC» «TLX» «ZC» in
/-- `RPg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "RPg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLX x)).hom ≫
  ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ 𝟙 ((ExtF).wordObj (TLX x))) ≫
  ((ExtF).appendIso (TC (ZC)) (TLX x)).inv)).submatrix (CWE (TC (ZC) ++ TLX x)) (CWE (TC (ZC) ++ TLX x))

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CWE» «ExtF» «FB» «FEDagY» «TC» «TLX» «ZC» «uX» in
/-- `RZg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "RZg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLX x)).hom ≫
  ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫
  ((ExtF).appendIso (TC (ZC)) (TLX x)).inv)).submatrix (CWE (TC (ZC) ++ TLX x)) (CWE (TC (ZC) ++ TLX x))

set_option hygiene false in
open scoped CategoryTheory «CWE» «ExtF» «FB» «TC» «TLX» «ZC» in
/-- `XPg x d` abbreviates a term built from `copyTransportE`. -/
scoped notation "XPg" x:max d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLX x)).hom ≫
  (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TLX x) ≫ ((ExtF).appendIso (TLX x) (TC (ZC))).inv)).submatrix
  (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RZg_RPg_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTg_2

set_option hygiene false in
open scoped «CWE» «TC» «TLX» «ZC» in
/-- `KTg x d` abbreviates a term built from `copyTransport`. -/
scoped notation "KTg" x:max d:max => (copyTransport Y (copyStrandPassFAdj Y x (copyWordAt Y d
  (ZC).U))).submatrix (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTg_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GP_2

set_option hygiene false in
/-- `GP` abbreviates a term built from `cellGradePass`. -/
scoped notation "GP" => cellGradePass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GP_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GEY_2

set_option hygiene false in
/-- `GEY` abbreviates a term built from `cellGradeE`. -/
scoped notation "GEY" => cellGradeE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GEY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CEY_2

set_option hygiene false in
/-- `CEY` abbreviates a term built from `cellCodeProj`. -/
scoped notation "CEY" => cellCodeProj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CEY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LP

set_option hygiene false in
open scoped ExtCY_2 in
/-- `LP k b` abbreviates `(((ExtCY).side k).letterPassage b)`. -/
scoped notation "LP " k:max b:max => (((ExtCY).side k).letterPassage b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FExtY_2

set_option hygiene false in
/-- `FExtY` abbreviates a term built from `famExt`. -/
scoped macro "FExtY" : term => `(famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FExtY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FSidesY_2

set_option hygiene false in
/-- `FSidesY` abbreviates a term built from `famSides`. -/
scoped macro "FSidesY" : term => `(famSides Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FSidesY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacY_2

set_option hygiene false in
/-- `FVacY` abbreviates a term built from `famVacLift`. -/
scoped macro "FVacY" : term => `(famVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY_2

set_option hygiene false in
open scoped FExtY_2 FSidesY_2 FVacY_2 in
/-- `FObjY` abbreviates a term built from `Detectors.Alpha.lobj`. -/
scoped macro "FObjY" : term => `(Detectors.Alpha.lobj (D := FExtY) (S := FSidesY) (side := id) (FVacY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FObjY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X2

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» «XW» in
/-- `X2` abbreviates `((XW) ⊗ (XW) : Detectors.Alpha.AWords (LObjY))`. -/
scoped notation "X2" => ((XW) ⊗ (XW) : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WlY

set_option hygiene false in
open scoped «AlphY» «probeLetters» in
/-- `WlY` abbreviates `wireListWord Y ((AlphY).rword probeLetters)`. -/
scoped notation "WlY" => wireListWord Y ((AlphY).rword probeLetters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WlY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw_2

set_option hygiene false in
open scoped «Eb» in
/-- `cw` abbreviates `X.cellWireLetter R' (Eb)`. -/
scoped notation "cw" => X.cellWireLetter R' (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd

set_option hygiene false in
open scoped «Eb» in
/-- `cwd` abbreviates `cellWord Y N R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y N R' X (Eb)

set_option hygiene false in
open scoped «Eb» in
/-- `cwe` abbreviates `cellWordEquiv Y N R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y N R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB_2

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendWireFramePlacement`. -/
scoped notation "WFPB" => Np.bendWireFramePlacement R' xfer roots C conj keep X E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_3

set_option hygiene false in
open scoped «BraidedY» «Eb» in
/-- `hWY` abbreviates `cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj`. -/
scoped notation "hWY" => cellHostWord Y N R' X (Eb) (BraidedY).hostDetector.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY

set_option hygiene false in
/-- `NY` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L`. -/
scoped notation "NY" => openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn_RLaws

set_option hygiene false in
open scoped «Eb» in
/-- `RLaws` abbreviates `X.adjoinWireDatum_laws (Eb) false`. -/
scoped notation "RLaws" => X.adjoinWireDatum_laws (Eb) false

set_option hygiene false in
open scoped «Eb» in
/-- `Rn` abbreviates `X.adjoinWireDatum (Eb) false`. -/
scoped notation "Rn" => X.adjoinWireDatum (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn_RLaws

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_cw_etc

set_option hygiene false in
open scoped «NY» in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer (NY).G (NY).mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (NY).G (NY).mixed Cd Y.O R'

set_option hygiene false in
open scoped «Eb» in
/-- `cw` abbreviates `X.cellWireLetter R' (Eb)`. -/
scoped notation "cw" => X.cellWireLetter R' (Eb)

set_option hygiene false in
open scoped «Eb» «NY» in
/-- `cwd` abbreviates `cellWord Y (NY) R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y (NY) R' X (Eb)

set_option hygiene false in
open scoped «Eb» «NY» in
/-- `cwe` abbreviates `cellWordEquiv Y (NY) R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y (NY) R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_cw_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY_2

set_option hygiene false in
open scoped ExtCY_2 «RngY» «YB» in
/-- `WAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped notation "WAY" => wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_3

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_4

set_option hygiene false in
open scoped «Eb» in
/-- `Rb` abbreviates `X.bendWireDatum (Eb) false`. -/
scoped notation "Rb" => X.bendWireDatum (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_5

set_option hygiene false in
open scoped «Eb» in
/-- `lawsb` abbreviates `X.bendWireDatum_laws (Eb) false`. -/
scoped notation "lawsb" => X.bendWireDatum_laws (Eb) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_5

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_4

set_option hygiene false in
open scoped «BraidedY» «Eb» «NY» in
/-- `hWY` abbreviates `cellHostWord Y (NY) R' X (Eb) (BraidedY).hostDetector.obj`. -/
scoped notation "hWY" => cellHostWord Y (NY) R' X (Eb) (BraidedY).hostDetector.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_3

set_option hygiene false in
open scoped «ActF» «FmY» «c0Y» in
/-- `LiftF` abbreviates a term built from `k`. -/
scoped notation "LiftF" => fun (k : Fin (FmY).hR ⊕ Fin (FmY).hL) => Y.M.famLift Y.d Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (ActF) (famRangeM Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw) (famCup_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famCap_actual Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famSeed_actual Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole
    Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole
    Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famZL_actual
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res
    Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res
    Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
    (famZR_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
    Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole
    Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
    (fam_shore_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.hw) (pairAct_finite Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots) (c0Y) (famHb Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)) k

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_3

set_option hygiene false in
open scoped «FmY» LiftF_3 «SidesF» «VacF» in
/-- `BothF` abbreviates a term built from `x`. -/
scoped notation "BothF" => fun (x : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)) => Sum.rec (motive :=
    fun x => Detectors.TotalZeroLift ((SidesF) (Sum.elim id id x))) (fun k => (LiftF) k) (fun k => (VacF) k) x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixB

set_option hygiene false in
open scoped «c0Y» in
/-- `FixB` abbreviates a term built from `famBoth_fix`. -/
scoped notation "FixB" => famBoth_fix Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.hw (c0Y) (famVacLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutB

set_option hygiene false in
open scoped «c0Y» in
/-- `HutB` abbreviates a term built from `famHut`. -/
scoped notation "HutB" => famHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawB

set_option hygiene false in
open scoped «c0Y» in
/-- `LawB` abbreviates a term built from `famBoth_law`. -/
scoped notation "LawB" => famBoth_law Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_3

set_option hygiene false in
open scoped BothF_3 «ExtF» «FRealF» «FixB» «HutB» «LawB» «SidesF» in
/-- `FB` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FB" => Detectors.Alpha.liftFamily (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k =>
    ((FRealF)
    k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ReC

set_option hygiene false in
/-- `ReC` abbreviates a term built from `SymPlGH.Decision.Spaces.Words.real`. -/
scoped notation "ReC" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O
    (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ReC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UC_2

set_option hygiene false in
open scoped «LObjY» «WC» in
/-- `UC c` abbreviates `Detectors.Alpha.aread (LObjY) (WC c).obj`. -/
scoped notation "UC" c:max => Detectors.Alpha.aread (LObjY) (WC c).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UC_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamC

set_option hygiene false in
/-- `FamC` abbreviates `Y.cellCodeFamily`. -/
scoped notation "FamC" => Y.cellCodeFamily

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KcP

set_option hygiene false in
open scoped «FamC» in
/-- `KcP a b` abbreviates `(Y.cellCodeAlphabet).rincl ((FamC).pairW a b)`. -/
scoped notation "KcP" a:max b:max => (Y.cellCodeAlphabet).rincl ((FamC).pairW a b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KcP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ga

set_option hygiene false in
open scoped «FmY» in
/-- `ga` abbreviates a term built from `Sum.inl`. -/
scoped notation "ga" => (Sum.inl (Sum.inr Y.lastSlotL) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ga

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gb

set_option hygiene false in
open scoped «FmY» in
/-- `gb` abbreviates a term built from `Sum.inl`. -/
scoped notation "gb" => (Sum.inl (Sum.inl Y.lastSlotR) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.za

set_option hygiene false in
open scoped «FmY» in
/-- `za` abbreviates a term built from `Sum.inr`. -/
scoped notation "za" => (Sum.inr (Sum.inr Y.lastSlotL) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.za

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.zb

set_option hygiene false in
open scoped «FmY» in
/-- `zb` abbreviates a term built from `Sum.inr`. -/
scoped notation "zb" => (Sum.inr (Sum.inl Y.lastSlotR) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.zb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutC

set_option hygiene false in
/-- `HutC` abbreviates a term built from `cellHut`. -/
scoped notation "HutC" => cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gE₁

set_option hygiene false in
open scoped ExtCY_2 «UReal» in
/-- `gE₁` abbreviates a term built from `congrArg₂`. -/
scoped notation "gE₁" => congrArg₂ (fun t t' => (ExtCY).wordObj (t ++ t')) (pw_two ((UReal) true).toReal.word)
  (pw_two ((UReal) false).toReal.word)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.gE₁

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LZ

set_option hygiene false in
open scoped CategoryTheory «EActY» «EDagY» in
/-- `LZ` abbreviates a term built from `CellLiftData.ofIncl`. -/
scoped notation "LZ" => CellLiftData.ofIncl Y (Y.centreSortCode Hz) (.inl true) (.inl false)
    (𝟙 (Y.liftPairWord (.inl true) (.inl false))) ((Category.id_comp _).trans ((EDagY).adjoint_id _))
    ((EActY).id_mem _) ((congrArg (fun f => (Y.centreSortCode Hz).e.hom ≫ f)
      ((Category.comp_id _).trans ((EDagY).adjoint_id _))).trans (Category.comp_id _))
    ((congrArg (fun f => f ≫ 𝟙 _ ≫ (Y.centreSortCode Hz).e.hom) ((EDagY).adjoint_id _)).trans
      ((Category.id_comp _).trans (Category.id_comp _))) hn

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTp_KTc

set_option hygiene false in
open scoped «CWE» «TC» «TLX» «ZC» in
/-- `KTc x d` abbreviates a term built from `copyTransport`. -/
scoped notation "KTc" x:max d:max => (copyTransport Y (copyPairCross Y d x)).submatrix
  (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x))

set_option hygiene false in
open scoped «CWE» «TC» «TLX» «ZC» in
/-- `KTp x d` abbreviates a term built from `copyTransport`. -/
scoped notation "KTp" x:max d:max => (copyTransport Y (copyStrandPassFAdj Y x (copyPairWord Y d))).submatrix
  (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KTp_KTc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagRY

set_option hygiene false in
open scoped ShcY_ActcY «dBY» in
/-- `EDagRY` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagRY" => ReadWords.dagger (ReadWords.extRead (ActcY) (ShcY).read) (dBY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagRY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncLY

set_option hygiene false in
/-- `IncLY` abbreviates a term built from `cellLastιC`. -/
scoped notation "IncLY" => cellLastιC Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CabY

set_option hygiene false in
open scoped FamY_2 in
/-- `CabY b` abbreviates a term built from `Structure.Passage.cable`. -/
scoped notation "CabY" b:max => Structure.Passage.cable ((FamY).letters b (.inr (.inl true)))
  ((FamY).letters b (.inr (.inl false)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CabY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoW

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 in
/-- `CoW` abbreviates `(ExtCY).Q.obj ⊗ (ExtCY).P.obj`. -/
scoped notation "CoW" => (ExtCY).Q.obj ⊗ (ExtCY).P.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacLY

set_option hygiene false in
/-- `VacLY b` abbreviates a term built from `cellLastVacuum`. -/
scoped notation "VacLY" b:max => cellLastVacuum Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamPY

set_option hygiene false in
/-- `LamPY` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "LamPY" => (InducedCategory.homMk (cellLambda Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) :
    Y.probeWord ⟶ Y.probeWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IY

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «inclTF» in
/-- `IY` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "IY" => (InducedCategory.homMk (inclTF) : Y.probeWord ⟶ Y.jRealWord ⊗ Y.jRealWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosLY

set_option hygiene false in
/-- `PosLY` abbreviates a term built from `cellPosE_lift_unitCommutes`. -/
scoped notation "PosLY" => cellPosE_lift_unitCommutes Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossY

set_option hygiene false in
/-- `CrossY` abbreviates a term built from `cellLastCross`. -/
scoped notation "CrossY" => cellLastCross Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossUnitY

set_option hygiene false in
/-- `CrossUnitY` abbreviates a term built from `cellLastCross_unit`. -/
scoped notation "CrossUnitY" => cellLastCross_unit Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossUnitY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IS

set_option hygiene false in
/-- `IS[ t ]` abbreviates `openedIdx S (cellCodes Y (Y.sortsLeft hper sc) t).word`. -/
scoped notation "IS[" t "]" => openedIdx S (cellCodes Y (Y.sortsLeft hper sc) t).word

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QS_EmS_etc

set_option hygiene false in
/-- `EmS[ t ]` abbreviates `(cellCodes Y (Y.sortsLeft hper sc) t).emb`. -/
scoped notation "EmS[" t "]" => (cellCodes Y (Y.sortsLeft hper sc) t).emb

set_option hygiene false in
/-- `QS` abbreviates a term built from `t`. -/
scoped notation "QS" => fun t => cellOwnPass Y (fun t => (sc t).K) (fun t => (sc t).Pw) hper (fun t => (sc t).Hd) L
  (cellLiftLetter Y x) t

set_option hygiene false in
/-- `eS[ t ]` abbreviates `Y.sortsCoords hper sc t`. -/
scoped notation "eS[" t "]" => Y.sortsCoords hper sc t

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QS_EmS_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WuS

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WuS[ t ]` abbreviates `Fine.wordTy (YB) ((CBaseY) (sc t).U)`. -/
scoped notation "WuS[" t "]" => Fine.wordTy (YB) ((CBaseY) (sc t).U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WuS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΨS

set_option hygiene false in
/-- `ΨS[ t ]` abbreviates a term built from `Y.sortsCoords`. -/
scoped notation "ΨS[" t "]" => ((((Y.sortsCoords hper sc t).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl
    _))).prodCongr
  (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
    (cellAppendEquiv Y (sc t).U (cellLiftLetter Y x)).symm)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΨS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LtS

set_option hygiene false in
open scoped Matrix «CTY» «EWY» ExtCY_2 «WTY» in
/-- `LtS[ t ]` abbreviates a term built from `CTY`. -/
scoped notation "LtS[" t "]" => (((CTY) (Y.sortG1 (sc t) x))ᴴ.submatrix
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.rword_sortL (sc t) x)))).symm.trans
      (cellAppendEquiv Y (sc t).U (cellLiftLetter Y x))).symm))
  ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.rword_sortR (sc t) x)))).symm.trans
      (cellAppendEquiv Y (cellLiftLetter Y x) (sc t).U)).symm))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LtS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RR

set_option hygiene false in
open scoped «EWY» ExtCY_2 «WTY» in
/-- `RR x` abbreviates a term built from `Equiv.prodAssoc`. -/
scoped notation "RR" x:max => (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast
  (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))).symm.trans
    (cellAppendEquiv Y c.U (cellLiftLetter Y x))).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ChAct

set_option hygiene false in
/-- `ChAct` abbreviates a term built from `cellChainAct`. -/
scoped notation "ChAct" => cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ChAct

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActC

set_option hygiene false in
/-- `EActC` abbreviates a term built from `ReadWords.extAct`. -/
scoped notation "EActC" => ReadWords.extAct (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
  (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).base)
  (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).j)
  (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).iso)
  (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    a).proj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NtP_Kw_etc

set_option hygiene false in
/-- `Kw` abbreviates a term built from `cellWordPairCode`. -/
scoped notation "Kw" => cellWordPairCode M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `NtP` abbreviates a term built from `cellPDDMat_natural`. -/
scoped notation "NtP" => cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

set_option hygiene false in
/-- `PW` abbreviates a term built from `cellPDDW`. -/
scoped notation "PW" => cellPDDW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NtP_Kw_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Sw

set_option hygiene false in
/-- `Sw` abbreviates a term built from `cellShoreW`. -/
scoped notation "Sw" => cellShoreW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Sw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PE

set_option hygiene false in
/-- `PE` abbreviates a term built from `cellPDDE`. -/
scoped notation "PE" => cellPDDE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HRY

set_option hygiene false in
/-- `HRY` abbreviates a term built from `cellHostRange`. -/
scoped notation "HRY" => cellHostRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HRY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWdY

set_option hygiene false in
/-- `AWdY` abbreviates a term built from `Detectors.Alpha.AWords.dagger`. -/
scoped notation "AWdY" => Detectors.Alpha.AWords.dagger (cellEDag Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotR)
  (cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWdY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Aq

set_option hygiene false in
/-- `Aq` abbreviates `cellWordEquiv Y N R' X E U`. -/
scoped notation "Aq" => cellWordEquiv Y N R' X E U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Aq

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AA

set_option hygiene false in
open scoped «AlphY» «WAY» in
/-- `AA` abbreviates a term built from `RecordDatum.appendIdx`. -/
scoped notation "AA" => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
  ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWd

set_option hygiene false in
open scoped «EDagY» «LObjY» in
/-- `AWd` abbreviates `Detectors.Alpha.AWords.dagger (EDagY) (LObjY)`. -/
scoped notation "AWd" => Detectors.Alpha.AWords.dagger (EDagY) (LObjY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WH_UH_etc

set_option hygiene false in
open scoped «HostY» in
/-- `UH` abbreviates `(HostY).obj`. -/
scoped notation "UH" => (HostY).obj

set_option hygiene false in
open scoped «AlphY» «WAY» in
/-- `AH` abbreviates a term built from `RecordDatum.appendIdx`. -/
scoped notation "AH" => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E (UH)) (cellWordEquiv Y N R' X E (UH))).trans
  ((WAY) ((AlphY).rword (UH)) ((AlphY).rword (UH))).symm

set_option hygiene false in
/-- `WH` abbreviates `wholeHostCode Y`. -/
scoped notation "WH" => wholeHostCode Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WH_UH_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.saH

set_option hygiene false in
open scoped WH_UH_etc in
/-- `saH` abbreviates `X.ι (WH).a_field.choose`. -/
scoped notation "saH" => X.ι (WH).a_field.choose

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.saH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sbH

set_option hygiene false in
open scoped WH_UH_etc in
/-- `sbH` abbreviates `X.ι (WH).b_field.choose`. -/
scoped notation "sbH" => X.ι (WH).b_field.choose

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sbH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZW_cZ

set_option hygiene false in
/-- `ZW` abbreviates `zWordCode Y`. -/
scoped notation "ZW" => zWordCode Y

set_option hygiene false in
/-- `cZ` abbreviates `centreCopy E hK hO hF (cellBlockRoot Y X)`. -/
scoped notation "cZ" => centreCopy E hK hO hF (cellBlockRoot Y X)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZW_cZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QC

set_option hygiene false in
/-- `QC` abbreviates a term built from `cellCodeCut`. -/
scoped notation "QC" => cellCodeCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QH

set_option hygiene false in
/-- `QH` abbreviates `cellCodeHm M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀`. -/
scoped notation "QH" => cellCodeHm M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CW

set_option hygiene false in
/-- `CW` abbreviates a term built from `cellCodeW`. -/
scoped notation "CW" => cellCodeW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CE

set_option hygiene false in
/-- `CE` abbreviates a term built from `cellCodeProj`. -/
scoped notation "CE" => cellCodeProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsdc

set_option hygiene false in
/-- `hsdc` abbreviates a term built from `M.leftSide.shoreEnd_snakeDual`. -/
scoped notation "hsdc" => M.leftSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort true r₀) pL1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsdc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsdR

set_option hygiene false in
/-- `hsdR` abbreviates a term built from `M.rightSide.shoreEnd_snakeDual`. -/
scoped notation "hsdR" => M.rightSide.shoreEnd_snakeDual O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsdR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PadL

set_option hygiene false in
/-- `PadL` abbreviates a term built from `cellExtPadL`. -/
scoped notation "PadL" =>
  cellExtPadL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PadL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PadR

set_option hygiene false in
/-- `PadR` abbreviates a term built from `cellExtPadR`. -/
scoped notation "PadR" =>
  cellExtPadR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PadR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IM

set_option hygiene false in
/-- `IM` abbreviates a term built from `cellPadIM`. -/
scoped notation "IM" => cellPadIM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IM

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IH

set_option hygiene false in
/-- `IH` abbreviates a term built from `cellPadIH`. -/
scoped notation "IH" => cellPadIH M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPad

set_option hygiene false in
/-- `SPad` abbreviates a term built from `cellShorePad`. -/
scoped notation "SPad" => cellShorePad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPad

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IMw

set_option hygiene false in
/-- `IMw` abbreviates a term built from `cellPadIMw`. -/
scoped notation "IMw" => cellPadIMw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IMw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IHw

set_option hygiene false in
/-- `IHw` abbreviates a term built from `cellPadIHw`. -/
scoped notation "IHw" => cellPadIHw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IHw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVF

set_option hygiene false in
open scoped «FExtY» «FFixY» «FHutY» «FLawY» «FSidesY» «FUnitY» «FVacY» in
/-- `FVF` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FVF" => Detectors.Alpha.liftFamily (D := FExtY) (S := FSidesY) (side := id)
  (fun k => ((FUnitY) k).toReal) (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract)
  (FFixY) (FHutY) (FLawY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TX

set_option hygiene false in
open scoped «FAlphY» in
/-- `TX x` abbreviates `(FAlphY).rword (copyLiftLetter Y x)`. -/
scoped notation "TX" x:max => (FAlphY).rword (copyLiftLetter Y x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.symmB_2

set_option hygiene false in
open scoped «c0Y» in
/-- `symmB` abbreviates a term built from `famBothLifts_symm`. -/
scoped notation "symmB" => famBothLifts_symm Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.symmB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WSX

set_option hygiene false in
open scoped «AlphY» in
/-- `WSX` abbreviates `(AlphY).rword (cellLiftLetter Y x)`. -/
scoped notation "WSX" => (AlphY).rword (cellLiftLetter Y x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WSX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AB

set_option hygiene false in
open scoped «BothF» «ExtF» «FRealF» «FixB» «SidesF» in
/-- `AB` abbreviates a term built from `Detectors.Alpha.liftAlphabet`. -/
scoped notation "AB" => Detectors.Alpha.liftAlphabet (D := ExtF) (S := SidesF) (side := Sum.elim id id)
  (fun k => ((FRealF) k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SqRd

set_option hygiene false in
open scoped «FExtY» «FUnitY» in
/-- `SqRd` abbreviates a term built from `sqRincl`. -/
scoped notation "SqRd" => sqRincl (FExtY) ((FUnitY) (.inr d.1)).toReal.incl ((FUnitY) (.inl d.2)).toReal.incl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SqRd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PiZ

set_option hygiene false in
open scoped «FB» in
/-- `PiZ` abbreviates `(FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2))`. -/
scoped notation "PiZ" => (FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PiZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XK

set_option hygiene false in
open scoped «FmY» in
/-- `XK` abbreviates a term built from `Sum.inr`. -/
scoped notation "XK" => (Sum.inr (cellLiftSide Y.M Y.O (cellPair₀ Y) x) :
  (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XK

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IX

set_option hygiene false in
open scoped «AB» «XK» in
/-- `IX` abbreviates `(AB).ι (.inr (.inr (XK)))`. -/
scoped notation "IX" => (AB).ι (.inr (.inr (XK)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KZ_2

set_option hygiene false in
open scoped «AB» «FB» in
/-- `KZ` abbreviates `(AB).rincl ((FB).pairW (.inl (.inr d.1)) (.inl (.inl d.2)))`. -/
scoped notation "KZ" => (AB).rincl ((FB).pairW (.inl (.inr d.1)) (.inl (.inl d.2)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KZ_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JZ

set_option hygiene false in
open scoped «LiftF» in
/-- `JZ` abbreviates a term built from `sqLiftIncl`. -/
scoped notation "JZ" => sqLiftIncl ((LiftF) (.inr d.1)).incl ((LiftF) (.inl d.2)).incl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RsZ

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «BothF» «ExtF» «FEDagY» «IX» «SqRd» «XK» in
/-- `RsZ` abbreviates a term built from `FEDagY`. -/
scoped notation "RsZ" => (FEDagY).adjoint (((IX) ⊗ₘ (SqRd)) ≫ ((ExtF).appendIso _ _).inv) ≫
  wordCross (ExtF) ((BothF) (XK)).letterPassage (SqRd) ≫ (((SqRd) ⊗ₘ (IX)) ≫ ((ExtF).appendIso _ _).inv)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RsZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacE

set_option hygiene false in
/-- `VacE` abbreviates a term built from `cellVacE`. -/
scoped notation "VacE" => cellVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XC_2

set_option hygiene false in
/-- `XC` abbreviates a term built from `cellExtCornerE`. -/
scoped notation "XC" => cellExtCornerE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XC_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NN_2

set_option hygiene false in
/-- `NN` abbreviates `openedNewCodes Dt L`. -/
scoped notation "NN" => openedNewCodes Dt L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NN_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_3

set_option hygiene false in
/-- `Cfc` abbreviates a term built from `FrameChain.frameChainOf`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RN_2

set_option hygiene false in
/-- `RN` abbreviates `realNat Y (openedNewCodes Dt L) R' X E hK hO`. -/
scoped notation "RN" => realNat Y (openedNewCodes Dt L) R' X E hK hO

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RN_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SDc

set_option hygiene false in
/-- `SDc` abbreviates a term built from `b`. -/
scoped notation "SDc" => fun b : Bool => ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.sh b).S

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SDc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DW

set_option hygiene false in
/-- `DW` abbreviates a term built from `cellCutLetW`. -/
scoped notation "DW" => cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.χW

set_option hygiene false in
/-- `χW` abbreviates a term built from `cellChiW`. -/
scoped notation "χW" => cellChiW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.χW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiB_2

set_option hygiene false in
open scoped BB_2 «Eb» dW_3 lawsb_2 in
/-- `PhiB` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "PhiB" => RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
  (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false)
    (cellChartRec Y N R' X (Eb) hK hO true)) (cellCross Y N R' X (Eb) hK hO true false))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PhiB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦQb_ιPb_etc

set_option hygiene false in
open scoped «Eb» in
/-- `RLn` abbreviates `X.adjoinWireDatum_laws (Eb) false`. -/
scoped notation "RLn" => X.adjoinWireDatum_laws (Eb) false

set_option hygiene false in
/-- `ιPb` abbreviates a term built from `cellHostIncl`. -/
scoped notation "ιPb" => cellHostIncl Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option hygiene false in
open scoped «Eb» in
/-- `RNιb` abbreviates `realNat Y N R' X (Eb) hK hO (ιPb) (cellHostIncl_actual_Y Y)`. -/
scoped notation "RNιb" => realNat Y N R' X (Eb) hK hO (ιPb) (cellHostIncl_actual_Y Y)

set_option hygiene false in
/-- `cSb` abbreviates a term built from `hadamardClassScale`. -/
scoped notation "cSb" => hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
  chartUnitScale (Fin q) pair.leftSupport

set_option hygiene false in
open scoped «Eb» in
/-- `ΦQb` abbreviates a term built from `realNat`. -/
scoped notation "ΦQb" => realNat Y N R' X (Eb) hK hO (hostChartPad Y) (hostChartPad_actual Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦQb_ιPb_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVY_UY

set_option hygiene false in
/-- `FVY` abbreviates a term built from `carrierData`. -/
scoped notation "FVY" => (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.L1)).letter

set_option hygiene false in
/-- `UY` abbreviates a term built from `sideDualW`. -/
scoped notation "UY" => sideDualW Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVY_UY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVdY_EvY

set_option hygiene false in
/-- `EvY` abbreviates a term built from `carrierEv`. -/
scoped notation "EvY" => carrierEv Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.L1 Y.M.Lv Y.M.cap_hom
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (passesCarrier_unitC Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res))
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.L1))

set_option hygiene false in
/-- `FVdY` abbreviates a term built from `carrierData`. -/
scoped notation "FVdY" => (carrierData Y.O.res Y.M.Lv (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.Lv)).letter

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVdY_EvY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JRY

set_option hygiene false in
/-- `JRY` abbreviates a term built from `jointRead`. -/
scoped notation "JRY" => jointRead Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O
  (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JRY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UT_VR

set_option hygiene false in
/-- `UT` abbreviates `cellWordAtPair Y.M Y.O (cs 0) (Sw t)`. -/
scoped notation "UT" => cellWordAtPair Y.M Y.O (cs 0) (Sw t)

set_option hygiene false in
/-- `VR` abbreviates `copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ))`. -/
scoped notation "VR" => copyCellWord Y Sw (codesAtPairs Y N ts (fun i => cs i.succ))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UT_VR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX_2

set_option hygiene false in
open scoped «XC» in
/-- `ONEX` abbreviates `(1 : Matrix XC XC ℂ)`. -/
scoped notation "ONEX" => (1 : Matrix XC XC ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VTT_VRR_etc_2

set_option hygiene false in
open scoped «CBaseY» «PcY» in
/-- `AT` abbreviates a term built from `adjoinedPass`. -/
scoped notation "AT" => adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length

set_option hygiene false in
/-- `MR` abbreviates `mergeCoordOn S.outer Y.O ts.length (fun i => cs i.succ)`. -/
scoped notation "MR" => mergeCoordOn S.outer Y.O ts.length (fun i => cs i.succ)

set_option hygiene false in
open scoped WT_WR_etc «XC» ZR_ZT in
/-- `RHOY` abbreviates a term built from `Equiv.refl`. -/
scoped notation "RHOY" => ((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XC).symm.trans
  ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XC)))).trans (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XC).symm

set_option hygiene false in
/-- `ST` abbreviates `stepCoord S.outer Y.O ts.length (cs 0)`. -/
scoped notation "ST" => stepCoord S.outer Y.O ts.length (cs 0)

set_option hygiene false in
open scoped Kronecker ONEX_2 in
/-- `VRR` abbreviates a term built from `listPresentProj`. -/
scoped notation "VRR" => listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)

set_option hygiene false in
open scoped Kronecker ONEX_2 in
/-- `VTT` abbreviates a term built from `listPresentProj`. -/
scoped notation "VTT" => listPresentProj Y N Sw x (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEX)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VTT_VRR_etc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WOf_VOf_etc

set_option hygiene false in
/-- `KOf[ us , ds ]` abbreviates a term built from `copyTransport`. -/
scoped notation "KOf[" us ", " ds "]" => (copyTransport Y (copyStrandPassFAdj Y x
    (copyCellWord Y Sw (codesAtPairs Y N us ds)))).submatrix
  (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N us ds)) (liftBaseEquiv Y x)
    (pairsEquiv Y N Sw us ds))
  (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N us ds)) (liftBaseEquiv Y x)
    (pairsEquiv Y N Sw us ds))

set_option hygiene false in
open scoped Kronecker ONEX_2 in
/-- `VOf[ us ]` abbreviates a term built from `listPresentProj`. -/
scoped notation "VOf[" us "]" => listPresentProj Y N Sw x us * (listCodesIncl Y N Sw eI emb us ⊗ₖ ONEX)

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `WOf[ us ]` abbreviates `Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) us)`. -/
scoped notation "WOf[" us "]" => Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) us)

set_option hygiene false in
open scoped Kronecker Matrix ONEX_2 in
/-- `STAR[ us , ds ]` abbreviates a term built from `mergeCoordOn`. -/
scoped notation "STAR[" us ", " ds "]" =>
  (((mergeCoordOn S.outer Y.O (List.length us) ds)ᴴ ⊗ₖ ONEX) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q us).submatrix relRows relCols *
      (VOf[us]) =
    KOf[us, ds] * ((((mergeCoordOn S.outer Y.O (List.length us) ds) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ))ᴴ ⊗ₖ ONEX) *
      (VOf[us]))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WOf_VOf_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAILY

set_option hygiene false in
open scoped Kronecker Matrix ONEX_2 VTT_VRR_etc_2 WT_WR_etc «XC» ZR_ZT in
/-- `TAILY` abbreviates a term built from `MR`. -/
scoped notation "TAILY" => ((MR)ᴴ ⊗ₖ (1 : Matrix (WT × (XC × WR)) (WT × (XC × WR)) ℂ)) *
  (ltensorMat (AT) ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix
      relRows relCols).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) XC WR).symm
      (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XC).symm) *
    (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)).submatrix (RHOY) id))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAILY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPW_LRP

set_option hygiene false in
open scoped WT_WR_etc «XC» ZR_ZT in
/-- `LRP` abbreviates a term built from `listRelPass`. -/
scoped notation "LRP" => (listRelPass Y N Sw eI x Q ts).submatrix (Equiv.prodAssoc ZR XC WR).symm
  (Equiv.prodAssoc ZR WR XC).symm

set_option hygiene false in
open scoped «CBaseY» «PcY» in
/-- `SPW` abbreviates a term built from `slotPairsPass`. -/
scoped notation "SPW" => slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPW_LRP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PIW

set_option hygiene false in
open scoped Kronecker «PP» SPW_LRP WT_WR_etc «XC» ZR_ZT in
/-- `PIW` abbreviates a term built from `Matrix`. -/
scoped notation "PIW" => ((1 : Matrix PP PP ℂ) ⊗ₖ passInMat (SPW) (XC × WR)).submatrix
  (fun r : (PP × WT) × ((ZR × XC) × WR) => (r.1.1, (r.1.2, (r.2.1.1, (r.2.1.2, r.2.2))))) id

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PIW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EF_2

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory Matrix «FBaseY» «FCTY» «FObjY» FXl FYw «PcY» UT_VR in
/-- `EF` abbreviates a term built from `ltensorMat`. -/
scoped notation "EF" => ((((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (FXl[x] ⊗ UT))) Y.O.sort
    Y.O.res.ι) ((FCTY) (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ (VR)))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((copyAppendEquiv Y FXl[x] UT).symm.prodCongr (Equiv.refl FYw[VR]))))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((copyAppendEquiv Y FXl[x] UT).symm.prodCongr (Equiv.refl FYw[VR]))))).submatrix
    (consSplitL Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
      (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (consSplitL Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
      (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EF_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GK

set_option hygiene false in
open scoped Matrix FYw UT_VR «YB» in
/-- `GK` abbreviates a term built from `rtensorMat`. -/
scoped notation "GK" => ((((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (copyStrandPassF Y x UT)) FYw[VR]).submatrix
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
    (consSplitM Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
      (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (consSplitL Y x UT VR (liftBaseEquiv Y x) (copyBaseEquiv Y (cs 0) (Sw t))
      (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GK

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CNS_AMRG_etc

set_option hygiene false in
open scoped Kronecker Matrix WT_WR_etc «XC» in
/-- `AMRG` abbreviates a term built from `mergeCoordOn`. -/
scoped notation "AMRG" => ((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ
  (1 : Matrix (WT × (XC × WR)) (WT × (XC × WR)) ℂ))

set_option hygiene false in
/-- `CNS` abbreviates `(Fin.consEquiv fun _ => S.outer.X false × S.outer.X true)`. -/
scoped notation "CNS" => (Fin.consEquiv fun _ => S.outer.X false × S.outer.X true)

set_option hygiene false in
open scoped Kronecker SPW_LRP WT_WR_etc «XC» ZR_ZT in
/-- `LATER` abbreviates a term built from `Matrix`. -/
scoped notation "LATER" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((1 : Matrix (S.outer.X false × S.outer.X true)
    (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ ltensorMat (SPW) (LRP))).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XC × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XC)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
open scoped Kronecker WT_WR_etc «XC» ZR_ZT in
/-- `OGN` abbreviates a term built from `Matrix`. -/
scoped notation "OGN" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ codePartPass Y N Sw eI x Q t ts).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XC × WR)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (XC × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
open scoped VTT_VRR_etc_2 WT_WR_etc «XC» ZR_ZT in
/-- `VSH` abbreviates a term built from `VTT`. -/
scoped notation "VSH" => (VTT).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XC)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CNS_AMRG_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SIG

set_option hygiene false in
open scoped WT_WR_etc «XC» in
/-- `SIG` abbreviates a term built from `r`. -/
scoped notation "SIG" => (fun r : Fin Y.O.k × (WT × (XC × WR)) => ((r.1, (r.2.2.1, (r.2.1, r.2.2.2))) :
  Fin Y.O.k × (XC × WTT)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SIG

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCS

set_option hygiene false in
open scoped Kronecker ONEX_2 WT_WR_etc «XC» ZR_ZT in
/-- `VCS` abbreviates a term built from `listCodesIncl`. -/
scoped notation "VCS" => ((listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEX)).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XC)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VCS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW

set_option hygiene false in
open scoped «HostY» in
/-- `hW` abbreviates `cellHostWord Y N R' X E (HostY).obj`. -/
scoped notation "hW" => cellHostWord Y N R' X E (HostY).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc_CV

set_option hygiene false in
open scoped «KW» «PW» in
/-- `Cc` abbreviates a term built from `cellWireCell`. -/
scoped notation "Cc" => cellWireCell Y N R' X E hK hO (KW) hNe hNm hNu O A (cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL)
  (cellWireCross₀ Y N R' X E hK hO (KW) (PW) UL) c₀ s₀ Inc z dB root slotInc slotGroup
  (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
  root_spec hstabm hstabc hstabs slot_z inc_surj

set_option hygiene false in
/-- `CV` abbreviates `(Cc).vacua`. -/
scoped notation "CV" => (Cc).vacua

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc_CV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BLA

set_option hygiene false in
/-- `BLA` abbreviates a term built from `cellBentLetterActs`. -/
scoped notation "BLA" => cellBentLetterActs Y N R' X E hK hO UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root
  slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BLA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tauY_cpLY_etc

set_option hygiene false in
open scoped Matrix in
/-- `cpLY` abbreviates `(coordinateCopy (C := pair.leftSupport))ᴴ`. -/
scoped notation "cpLY" => (coordinateCopy (C := pair.leftSupport))ᴴ

set_option hygiene false in
open scoped Matrix in
/-- `cpRY` abbreviates `(coordinateCopy (C := pair.rightSupport))ᴴ`. -/
scoped notation "cpRY" => (coordinateCopy (C := pair.rightSupport))ᴴ

set_option hygiene false in
/-- `tauY` abbreviates `(Y.M.family.exchange false true).exchange`. -/
scoped notation "tauY" => (Y.M.family.exchange false true).exchange

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tauY_cpLY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κf

set_option hygiene false in
open scoped «lawsb» in
/-- `κf c` abbreviates a term built from `Y`. -/
scoped notation "κf" c:max => fun Y : RecordDatum.WordCat (lawsb) =>
  Chains.unitLeft (RecordDatum.wordCentral (lawsb) (hzl c).1) Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κf

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CR_2

set_option hygiene false in
/-- `CR` abbreviates a term built from `cellRead`. -/
scoped notation "CR" => cellRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CR_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CL_2

set_option hygiene false in
/-- `CL` abbreviates a term built from `cellLastRead`. -/
scoped notation "CL" => cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CL_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BW

set_option hygiene false in
open scoped «Rng» in
/-- `BW` abbreviates a term built from `ReadWords.baseWord`. -/
scoped notation "BW" => ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TUP

set_option hygiene false in
/-- `TUP` abbreviates `S.outer.Tup (Fine.lastTwo O.sort)`. -/
scoped notation "TUP" => S.outer.Tup (Fine.lastTwo O.sort)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TUP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JC

set_option hygiene false in
open scoped «Rng» in
/-- `JC` abbreviates `ExtCoiso (fun a => ((Rng) a).j)`. -/
scoped notation "JC" => ExtCoiso (fun a => ((Rng) a).j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK_2

set_option hygiene false in
open scoped «rdW» in
/-- `tyK` abbreviates `B.Cw.vacua.cornerTy (rdW) c₀ tyN (B.cornerType hc)`. -/
scoped notation "tyK" => B.Cw.vacua.cornerTy (rdW) c₀ tyN (B.cornerType hc)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EXK_SCh_etc

set_option hygiene false in
open scoped «rdW» in
/-- `EXK` abbreviates a term built from `FrobNewCodes.Placement.bentExterior`. -/
scoped notation "EXK" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl c₀ tyN
  (B.cornerType hc)

set_option hygiene false in
open scoped «Ib» hbW_hιW in
/-- `ChU` abbreviates a term built from `EXK`. -/
scoped notation "ChU" => (((EXK).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option hygiene false in
open scoped «Ib» hbW_hιW in
/-- `SCh` abbreviates a term built from `slotCharts`. -/
scoped notation "SCh" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) c₀ ((EXK).cut c₀).charts

set_option hygiene false in
open scoped PFB_qB_etc in
/-- `XGK` abbreviates a term built from `LegGens.sup`. -/
scoped notation "XGK" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXK).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EXK_SCh_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EXT

set_option hygiene false in
open scoped «rdW» in
/-- `EXT` abbreviates a term built from `FrobNewCodes.Placement.bentExterior`. -/
scoped notation "EXT" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl e
  (tyM e he) (B.cornerType hc)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EXT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XGT

set_option hygiene false in
open scoped «EXT» PFB_qB_etc in
/-- `XGT` abbreviates a term built from `LegGens.sup`. -/
scoped notation "XGT" => LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXT).toLocalActions.charts (qB))
  (B.Cw.vacua.VacGen (qB))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XGT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncCY

set_option hygiene false in
/-- `IncCY` abbreviates a term built from `cellLastιC`. -/
scoped notation "IncCY" => cellLastιC Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacEY_FHY_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `FHY` abbreviates a term built from `FO`. -/
scoped notation "FHY" => FO Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DR (cpass_whole Y.O.res Y.M.DR) ⊗
  FO Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL (cpass_whole Y.O.res Y.M.DL)

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «JCY» SplRY_SplLY «dB» in
/-- `KY` abbreviates a term built from `dB`. -/
scoped notation "KY" => (dB).adjoint ((JCY).iB ⊗ₘ (JCY).iA) ≫ ((SplRY).j ⊗ₘ (SplLY).j)

set_option hygiene false in
/-- `VacEY` abbreviates a term built from `cellVacE`. -/
scoped notation "VacEY" => cellVacE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
open scoped CategoryTheory «dB» in
/-- `cupFY` abbreviates a term built from `Y.M.cellFineUnit`. -/
scoped notation "cupFY" => Y.M.cellFineUnit Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) ≫
  (dB).adjoint (Y.M.cellFineMul Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR))

set_option hygiene false in
open scoped CategoryTheory in
/-- `e₀Y` abbreviates a term built from `Y.M.leftPosS`. -/
scoped notation "e₀Y" => Y.M.leftPosS Y.O (corner_one Y.O.res) Y.lastSlotL ≫ Y.M.rightPosS Y.O (corner_one Y.O.res)
  Y.lastSlotR

set_option hygiene false in
/-- `vLY` abbreviates a term built from `Y.M.leftSide.vacOpen`. -/
scoped notation "vLY" => Y.M.leftSide.vacOpen (Y.M.leftVacuum Y.d) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL)

set_option hygiene false in
/-- `vRY` abbreviates a term built from `Y.M.rightSide.vacOpen`. -/
scoped notation "vRY" => Y.M.rightSide.vacOpen (Y.M.rightVacuum Y.d) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacEY_FHY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cupWY_padEY_etc

set_option hygiene false in
open scoped CategoryTheory «VIY» VacEY_FHY_etc «dB» in
/-- `PFY` abbreviates a term built from `dB`. -/
scoped notation "PFY" => (dB).adjoint (KY) ≫ ((dB).adjoint (VIY).hom ≫ (VIY).hom) ≫ (KY)

set_option hygiene false in
open scoped CategoryTheory «WY» «dB» «sY» in
/-- `cupWY` abbreviates a term built from `BimCat.dualEnd`. -/
scoped notation "cupWY" => (BimCat.dualEnd (WY) (sY)).unit ≫ (dB).adjoint (BimCat.dualEnd (WY) (sY)).mul

set_option hygiene false in
open scoped «WY» «sY» in
/-- `padEY` abbreviates a term built from `BimCat.cutEnd`. -/
scoped notation "padEY" => BimCat.cutEnd (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (sY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cupWY_padEY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRtens_CRid_etc

set_option hygiene false in
/-- `CPcable` abbreviates a term built from `cellPointPass_cable`. -/
scoped notation "CPcable" => cellPointPass_cable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
/-- `CRah` abbreviates a term built from `cellRead_associator_hom_comp'`. -/
scoped notation "CRah" => cellRead_associator_hom_comp' Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRai` abbreviates a term built from `cellRead_associator_inv_comp'`. -/
scoped notation "CRai" => cellRead_associator_inv_comp' Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRaiw` abbreviates a term built from `cellRead_associator_inv_wire`. -/
scoped notation "CRaiw" => cellRead_associator_inv_wire Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRfl` abbreviates a term built from `cellRead_frameLeft`. -/
scoped notation "CRfl" => cellRead_frameLeft Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
/-- `CRfr` abbreviates a term built from `cellRead_frameRight`. -/
scoped notation "CRfr" => cellRead_frameRight Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
/-- `CRid` abbreviates a term built from `cellRead_id_of_coiso`. -/
scoped notation "CRid" => cellRead_id_of_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRlu` abbreviates a term built from `cellRead_leftUnitor_inv_comp'`. -/
scoped notation "CRlu" => cellRead_leftUnitor_inv_comp' Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRru` abbreviates a term built from `cellRead_rightUnitor_inv_comp'`. -/
scoped notation "CRru" => cellRead_rightUnitor_inv_comp' Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `CRtens` abbreviates a term built from `cellRead_tensorHom`. -/
scoped notation "CRtens" => cellRead_tensorHom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

set_option hygiene false in
/-- `PPY` abbreviates a term built from `cellPointPass`. -/
scoped notation "PPY" => cellPointPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRtens_CRid_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPmagic

set_option hygiene false in
/-- `CPmagic` abbreviates a term built from `cellPointT_magic`. -/
scoped notation "CPmagic" => cellPointT_magic Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPmagic

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRluw

set_option hygiene false in
/-- `CRluw` abbreviates a term built from `cellRead_leftUnitor_inv_wire`. -/
scoped notation "CRluw" => cellRead_leftUnitor_inv_wire Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRluw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PtY

set_option hygiene false in
/-- `PtY` abbreviates a term built from `cellPt`. -/
scoped notation "PtY" => cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtLetters

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 in
/-- `ExtLetters` abbreviates `(ExtCY).letter false ⊗ (ExtCY).letter true`. -/
scoped notation "ExtLetters" => (ExtCY).letter false ⊗ (ExtCY).letter true

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtLetters

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S0L

set_option hygiene false in
open scoped CuI_dW «Eb» Rb_2 lawsb_2 in
/-- `S0L` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "S0L" => (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
        (RecordDatum.leftActDv (lawsb) dW rfl)
        (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false) (RecordDatum.oid (lawsb) [(Rb).dual dW])))
          (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO false false)))
        (RecordDatum.otensor (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
            (RecordDatum.leftActDv (lawsb) dW rfl)
            (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO true)
              (RecordDatum.oid (lawsb) [(Rb).dual dW])))
            (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO true false)))
          (RecordDatum.oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S0L

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PPY

set_option hygiene false in
open scoped «FExtY» in
/-- `PPY` abbreviates `Fin (FExtY).hL × Fin (FExtY).hR`. -/
scoped notation "PPY" => Fin (FExtY).hL × Fin (FExtY).hR

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PPY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wl

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `Wl` abbreviates a term built from `wireListWord`. -/
scoped notation "Wl" => (wireListWord Y [false] ⊗ wireListWord Y [true] : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wl

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PYn

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `PYn` abbreviates a term built from `RecordDatum.OPairing.midPair`. -/
scoped notation "PYn" => RecordDatum.OPairing.midPair (RecordDatum.OPairing.ofLetter (RLaws) snake (cw true))
  (RecordDatum.OPairing.dualLetter (RLaws) snake (cw true) rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PYn

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob_2

set_option hygiene false in
/-- `Ob` abbreviates `bentCellOrbit Y N R' X E`. -/
scoped notation "Ob" => bentCellOrbit Y N R' X E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncY

set_option hygiene false in
/-- `IncY` abbreviates a term built from `cellLastιC`. -/
scoped notation "IncY" => cellLastιC Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IncY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY_3

set_option hygiene false in
/-- `HostY` abbreviates a term built from `cellLastHostN`. -/
scoped macro "HostY" : term => `(cellLastHostN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_4

set_option hygiene false in
open scoped ActF_2 FmY_2 c0Y_2 in
/-- `LiftF` abbreviates a term built from `k`. -/
scoped macro "LiftF" : term =>
  `(fun (k : Fin (FmY).hR ⊕ Fin (FmY).hL) => Y.M.famLift Y.d Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (ActF) (famRangeM Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw) (famCup_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famCap_actual Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famSeed_actual Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole
    Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole
    Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y))) (famZL_actual
    Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res
    Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res
    Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
    (famZR_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
    Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole
    Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
    (fam_shore_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
    Y.roots Y.hw) (pairAct_finite Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots) (c0Y) (famHb Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y)) k)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftF_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_4

set_option hygiene false in
open scoped FmY_2 LiftF_4 SidesF_2 VacF_2 in
/-- `BothF` abbreviates a term built from `x`. -/
scoped macro "BothF" : term =>
  `(fun (x : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)) => Sum.rec (motive :=
    fun x => Detectors.TotalZeroLift ((SidesF) (Sum.elim id id x))) (fun k => (LiftF) k) (fun k => (VacF) k) x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BothF_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixB_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `FixB` abbreviates a term built from `famBoth_fix`. -/
scoped macro "FixB" : term => `(famBoth_fix Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.hw (c0Y) (famVacLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
    Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutB_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `HutB` abbreviates a term built from `famHut`. -/
scoped macro "HutB" : term => `(famHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res
    Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res
    Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
    Y.keep Y.roots Y.hw (c0Y))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawB_2

set_option hygiene false in
open scoped c0Y_2 in
/-- `LawB` abbreviates a term built from `famBoth_law`. -/
scoped macro "LawB" : term => `(famBoth_law Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole
    Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole
    Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive
    Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LawB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_4

set_option hygiene false in
open scoped BothF_4 ExtF_2 FRealF_2 FixB_2 HutB_2 LawB_2 SidesF_2 in
/-- `FB` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped macro "FB" : term =>
  `(Detectors.Alpha.liftFamily (D := ExtF) (S := SidesF) (side := Sum.elim id id) (fun k => ((FRealF)
    k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract) (FixB) (HutB) (LawB))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FB_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagF

set_option hygiene false in
open scoped ActF_2 FmY_2 in
/-- `EDagF` abbreviates a term built from `ReadWords.dagger`. -/
scoped macro "EDagF" : term =>
  `(ReadWords.dagger (ReadWords.extRead (ActF) (FmY).toShores.read) (BimCat.bimMonoidalDagger (F
    := cornerRefFrobenius (corner_one Y.O.res))))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WR

set_option hygiene false in
open scoped AlphY_2 HostY_3 RY_2 in
/-- `WR` abbreviates `(RY).wire ((AlphY).rword (HostY).obj)`. -/
scoped macro "WR" : term => `((RY).wire ((AlphY).rword (HostY).obj))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rH_2

set_option hygiene false in
open scoped AlphY_2 «WR» in
/-- `rH` abbreviates `(AlphY).rword (WR).obj`. -/
scoped macro "rH" : term => `((AlphY).rword (WR).obj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rH_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PH

set_option hygiene false in
open scoped CategoryTheory HostY_3 in
/-- `PH` abbreviates `hostWireProj Y (U := (HostY).obj) (e := 𝟙 (HostY).obj)`. -/
scoped macro "PH" : term => `(hostWireProj Y (U := (HostY).obj) (e := 𝟙 (HostY).obj))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.xa

set_option hygiene false in
open scoped FmY_2 in
/-- `xa` abbreviates a term built from `Sum.inr`. -/
scoped macro "xa" : term =>
  `((Sum.inr (Sum.inr Y.lastSlotL) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.xa

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.xb

set_option hygiene false in
open scoped FmY_2 in
/-- `xb` abbreviates a term built from `Sum.inr`. -/
scoped macro "xb" : term =>
  `((Sum.inr (Sum.inl Y.lastSlotR) : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.xb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TPk_2

set_option hygiene false in
/-- `TPk` abbreviates `typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s))`. -/
scoped macro "TPk" : term => `(typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TPk_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GR

set_option hygiene false in
open scoped UT_VR «YB» in
/-- `GR` abbreviates a term built from `pairsRead`. -/
scoped notation "GR" => (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
  (copyStrandPassF Y x VR)).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm.prodCongr
    (liftBaseEquiv Y x).symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr
    (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eHb_mHb_etc

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `eHb` abbreviates `cellHostE Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "eHb" => cellHostE Y N R' X (Eb) hK hO (KW)

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `mHb` abbreviates `cellHostMul Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "mHb" => cellHostMul Y N R' X (Eb) hK hO (KW)

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `uHb` abbreviates `cellHostUnit Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "uHb" => cellHostUnit Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eHb_mHb_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WQ

set_option hygiene false in
open scoped lawsb_2 in
/-- `WQ` abbreviates `RecordDatum.WordCat (lawsb)`. -/
scoped notation "WQ" => RecordDatum.WordCat (lawsb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WQ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLiftY

set_option hygiene false in
/-- `PLiftY` abbreviates a term built from `cellPDDLift`. -/
scoped notation "PLiftY" => cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLiftY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFixY

set_option hygiene false in
/-- `PFixY` abbreviates a term built from `cellPDDLift_fix`. -/
scoped notation "PFixY" => cellPDDLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PFixY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLawY

set_option hygiene false in
/-- `PLawY` abbreviates a term built from `cellPDDLift_anchorLaw`. -/
scoped notation "PLawY" => cellPDDLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLawY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PairW

set_option hygiene false in
open scoped «PLiftY» in
/-- `PairW` abbreviates a term built from `Detectors.Alpha.aread`. -/
scoped notation "PairW" => Detectors.Alpha.aread (Detectors.Alpha.lobj (PLiftY))
  (Detectors.Alpha.liftPairWord (PLiftY) true false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PairW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLL

set_option hygiene false in
open scoped «PLiftY» in
/-- `PLL c` abbreviates a term built from `PLiftY`. -/
scoped notation "PLL" c:max => (((PLiftY) true).letterPassage c).tensorLeft (((PLiftY) false).letterPassage c)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HY

set_option hygiene false in
open scoped «LObjY» in
/-- `HY` abbreviates `Detectors.Alpha.aread (LObjY) Y.jWord`. -/
scoped notation "HY" => Detectors.Alpha.aread (LObjY) Y.jWord

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hac

set_option hygiene false in
/-- `hac` abbreviates a term built from `cellLeftActual`. -/
scoped notation "hac" => cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hac

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hunitc

set_option hygiene false in
/-- `hunitc` abbreviates a term built from `cellLeftInputs`. -/
scoped notation "hunitc" =>
  (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).endUnit

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hunitc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hkc

set_option hygiene false in
/-- `hkc` abbreviates a term built from `cell_D_range`. -/
scoped notation "hkc" => cell_D_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hkc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TWc

set_option hygiene false in
/-- `TWc` abbreviates a term built from `cellLastCross_twist`. -/
scoped notation "TWc" => cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw hVe
  hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TWc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PMul_PUnit₀

set_option hygiene false in
/-- `PMul` abbreviates a term built from `cellProbeMul`. -/
scoped notation "PMul" => cellProbeMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

set_option hygiene false in
/-- `PUnit₀` abbreviates a term built from `cellProbeUnit`. -/
scoped notation "PUnit₀" => cellProbeUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PMul_PUnit₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GCap

set_option hygiene false in
/-- `GCap` abbreviates a term built from `cellGradeCap`. -/
scoped notation "GCap" => cellGradeCap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GCap

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GComp

set_option hygiene false in
/-- `GComp` abbreviates a term built from `cellGradeComp`. -/
scoped notation "GComp" => cellGradeComp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GComp

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SunitR

set_option hygiene false in
/-- `SunitR` abbreviates a term built from `cellPadS_unit_reads_true`. -/
scoped notation "SunitR" => cellPadS_unit_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SunitR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GE

set_option hygiene false in
/-- `GE` abbreviates a term built from `cellGradeE`. -/
scoped notation "GE" => cellGradeE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.At

set_option hygiene false in
/-- `At` abbreviates a term built from `cellGradeAtoms`. -/
scoped notation "At" => cellGradeAtoms M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.At

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GMul

set_option hygiene false in
/-- `GMul` abbreviates a term built from `cellGradeMul`. -/
scoped notation "GMul" => cellGradeMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GMul

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IF_IT_etc

set_option hygiene false in
/-- `CF` abbreviates a term built from `cellGradeComp_reads_false`. -/
scoped notation "CF" => cellGradeComp_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `CT` abbreviates a term built from `cellGradeComp_reads_true`. -/
scoped notation "CT" => cellGradeComp_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `IF` abbreviates a term built from `cellGradeE_iso_reads_false`. -/
scoped notation "IF" => cellGradeE_iso_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw d

set_option hygiene false in
/-- `IT` abbreviates a term built from `cellGradeE_iso_reads_true`. -/
scoped notation "IT" => cellGradeE_iso_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IF_IT_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UF_UT

set_option hygiene false in
/-- `UF` abbreviates a term built from `cellGradeCup_reads_false`. -/
scoped notation "UF" => cellGradeCup_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

set_option hygiene false in
/-- `UT` abbreviates a term built from `cellGradeCup_reads_true`. -/
scoped notation "UT" => cellGradeCup_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UF_UT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacEY

set_option hygiene false in
/-- `FVacEY` abbreviates a term built from `famVacE`. -/
scoped notation "FVacEY" => famVacE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (cellPair₀ Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FVacEY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PSA

set_option hygiene false in
/-- `PSA` abbreviates a term built from `pairSlotAct`. -/
scoped notation "PSA" => pairSlotAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots (cellSlots Y) C finite

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PSA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL_2

set_option hygiene false in
open scoped «FUnitY» in
/-- `WL[ x ]` abbreviates `((FUnitY) (liftSide Y x)).toReal.word`. -/
scoped notation "WL[" x "]" => ((FUnitY) (liftSide Y x)).toReal.word

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH_2

set_option hygiene false in
open scoped WH_UH_etc in
/-- `mH` abbreviates `cellHostMul Y N R' X E hK hO (WH)`. -/
scoped notation "mH" => cellHostMul Y N R' X E hK hO (WH)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.R₀H

set_option hygiene false in
open scoped Mul₀Y_3 WH_UH_etc in
/-- `R₀H` abbreviates a term built from `realNatAt`. -/
scoped notation "R₀H" => realNatAt Y N R' X E hK hO (Mul₀Y) (CellWordCode.hmu (WH)) (AH) (cellWordEquiv Y N R' X E (UH))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.R₀H

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossY_2

set_option hygiene false in
open scoped ExtCY_2 «UReal» in
/-- `CrossY` abbreviates a term built from `Detectors.Alpha.liftCross`. -/
scoped notation "CrossY" => Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) Y.codeLifts

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CrossY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_4

set_option hygiene false in
open scoped «AlphY» CuI_dW «Eb» «HostY» «PbS» Rb_2 «cw» in
/-- `Qv` abbreviates a term built from `h'`. -/
scoped notation "Qv" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  PbS s * RecordDatum.colExt [dW] (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Qv_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.imLk_imRk

set_option hygiene false in
/-- `imLk x` abbreviates a term built from `rightMulM`. -/
scoped notation "imLk" x:max => (rightMulM X.mB (R'.copyImage (Sum.inl false) c.1 x) :
  Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)

set_option hygiene false in
/-- `imRk y` abbreviates a term built from `rightMulM`. -/
scoped notation "imRk" y:max => (rightMulM X.mB (R'.copyImage (Sum.inl true) c.2 y) :
  Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.imLk_imRk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ut_Uf

set_option hygiene false in
open scoped «VacY» in
/-- `Uf` abbreviates `((VacY) false).alg.obj`. -/
scoped notation "Uf" => ((VacY) false).alg.obj

set_option hygiene false in
open scoped «VacY» in
/-- `Ut` abbreviates `((VacY) true).alg.obj`. -/
scoped notation "Ut" => ((VacY) true).alg.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ut_Uf

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBn

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `PBn` abbreviates a term built from `RecordDatum.OPairing.block`. -/
scoped notation "PBn" => RecordDatum.OPairing.block (RecordDatum.OPairing.ofLetter (RLaws) snake (cw true))
  (RecordDatum.OPairing.dualLetter (RLaws) snake (cw true) rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBn

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eWv

set_option hygiene false in
open scoped «Eb» Rb_2 «wT» in
/-- `eWv` abbreviates a term built from `Equiv.cast`. -/
scoped notation "eWv" => (Equiv.cast (congrArg (WordIdx (Rb).letterDim) hv)).trans
  ((cellWordEquiv Y N R' X (Eb) (wT)).trans (cellWireLetterEquiv Y true))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eWv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QvZ

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» «PbS» Rb_2 «cw» dW_3 in
/-- `QvZ` abbreviates a term built from `h'`. -/
scoped notation "QvZ" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  PbS s * RecordDatum.colExt [dW] (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QvZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLY_PWY_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `PWY` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "PWY" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : FreeMonoidalCategory (Bool ⊕ Bool ⊕ Bool))

set_option hygiene false in
open scoped «AlphY» ExtCY_2 QPY_2 in
/-- `CabQY` abbreviates `(ExtCY).cablePassage (fun b => QPY b) ((AlphY).rword (PWY))`. -/
scoped notation "CabQY" => (ExtCY).cablePassage (fun b => QPY b) ((AlphY).rword (PWY))

set_option hygiene false in
open scoped «LObjY» «probeLetters» in
/-- `PLY` abbreviates `Detectors.Alpha.aread (LObjY) probeLetters`. -/
scoped notation "PLY" => Detectors.Alpha.aread (LObjY) probeLetters

set_option hygiene false in
open scoped «AlphY» in
/-- `rWY` abbreviates `(AlphY).rincl (PWY)`. -/
scoped notation "rWY" => (AlphY).rincl (PWY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PLY_PWY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHOD_TDW

set_option hygiene false in
/-- `RHOD` abbreviates a term built from `Equiv.refl`. -/
scoped notation "RHOD" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cs 0) (Sw t)).symm.prodCongr
  (liftBaseEquiv Y x).symm)

set_option hygiene false in
open scoped CategoryTheory «FBaseY» «FCTY» FXl «PcY» UT_VR in
/-- `TDW` abbreviates a term built from `ltensorMat`. -/
scoped notation "TDW" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
  ((FCTY) (𝟙 (FXl[x])))).submatrix (RHOD) (RHOD)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RHOD_TDW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ULawA

set_option hygiene false in
/-- `ULawA` abbreviates a term built from `cellPDDLift_anchorLaw`. -/
scoped notation "ULawA" => cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ULawA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΛP_EP_etc

set_option hygiene false in
/-- `CN` abbreviates a term built from `cellLastCentreN`. -/
scoped notation "CN" => cellLastCentreN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option hygiene false in
/-- `EP` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "EP" => (InducedCategory.homMk (cellJVacE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) : Y.probeWord ⟶ Y.probeWord)

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `TP` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "TP" => (InducedCategory.homMk (cellT0 Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) : Y.probeWord ⊗
          Y.probeWord ⟶ Y.probeWord ⊗ Y.probeWord)

set_option hygiene false in
/-- `ΛP` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "ΛP" => (InducedCategory.homMk (cellLambda Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) :
          Y.probeWord ⟶ Y.probeWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΛP_EP_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZH_Z0

set_option hygiene false in
open scoped «YB» in
/-- `Z0` abbreviates `Fine.wordTy (YB) (wireBase Y [])`. -/
scoped notation "Z0" => Fine.wordTy (YB) (wireBase Y [])

set_option hygiene false in
open scoped «AlphY» «YB» in
/-- `ZH` abbreviates `Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))`. -/
scoped notation "ZH" => Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ZH_Z0

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dA

set_option hygiene false in
open scoped «EDagY» «LObjY» in
/-- `dA` abbreviates `Detectors.Alpha.AWords.dagger (EDagY) (LObjY)`. -/
scoped notation "dA" => Detectors.Alpha.AWords.dagger (EDagY) (LObjY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWa

set_option hygiene false in
open scoped «Rb» «baseW» «dW» «lawsb» in
/-- `PWa a` abbreviates a term built from `fusedX`. -/
scoped notation "PWa" a:max => (⟨[fusedX (Rb) dW (Fl.side dW (base := baseW) a),
  fusedY (Rb) dW (Fl.side dW (base := baseW) a)]⟩ : WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWa

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWb

set_option hygiene false in
open scoped «Rb» «dW» «lawsb» in
/-- `PWb b` abbreviates `(⟨[fusedX (Rb) dW b, fusedY (Rb) dW b]⟩ : WordCat (lawsb))`. -/
scoped notation "PWb" b:max => (⟨[fusedX (Rb) dW b, fusedY (Rb) dW b]⟩ : WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWb_2

set_option hygiene false in
open scoped «Eb» in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL false)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWb_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_wW_etc

set_option hygiene false in
open scoped «Ib» Ib_2 «Wb» Wb_2 in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped «Eb» «Rb» in
/-- `wW` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wW" => (RecordDatum.wire (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

set_option hygiene false in
open scoped «Rb» «wW» in
/-- `dW` abbreviates `((Rb).dual wW : Fin (Rb).letters)`. -/
scoped notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_wW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_6

set_option hygiene false in
open scoped «Ib» Ib_2 «hWb» hWb_2 in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsb_6

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdW_2

set_option hygiene false in
open scoped «Ib» Ib_2 «Wb» Wb_2 in
/-- `rdW` abbreviates `RecordDatum.wireSmReader (Wb) (Ib).laws`. -/
scoped notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflW_2

set_option hygiene false in
open scoped «Eb» in
/-- `hflW` abbreviates a term built from `_`. -/
scoped notation "hflW" => (fun _ => X.wireFl_of_not_wire R' (Eb) _ (RecordDatum.not_wire_wemb _))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hflW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW_PckU

set_option hygiene false in
open scoped CategoryTheory «Rb» Rb_wW_etc «dW» hflW_2 «lawsb» lawsb_6 «rdW» rdW_2 in
/-- `PckU` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "PckU" => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (I.fl.pieceφ dW hflW a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫ RecordDatum.wordRd (lawsb) (I.fl.pieceφ dW hflW a))

set_option hygiene false in
open scoped «Ib» Ib_2 «Rb» Rb_wW_etc in
/-- `baseW` abbreviates a term built from `RecordDatum.wemb`. -/
scoped notation "baseW" => (RecordDatum.wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.baseW_PckU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPa

set_option hygiene false in
open scoped «Rb» Rb_wW_etc «baseW» baseW_PckU «dW» in
/-- `YPa a` abbreviates a term built from `WordIdx`. -/
scoped notation "YPa" a:max => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW (I.fl.side dW (base := baseW) a),
    RecordDatum.fusedY (Rb) dW (I.fl.side dW (base := baseW) a)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YPa

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc_2

set_option hygiene false in
open scoped «Rb» Rb_wW_etc «dW» «lawsb» lawsb_6 in
/-- `PWc b` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "PWc" b:max => (⟨[RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]⟩ :
  RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PWc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_4

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.chainc

set_option hygiene false in
/-- `chainc` abbreviates a term built from `cellChainAct`. -/
scoped notation "chainc" =>
  cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.chainc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Lc

set_option hygiene false in
/-- `Lc` abbreviates `FramedCyclicPresentation.localPalette D period`. -/
scoped notation "Lc" => FramedCyclicPresentation.localPalette D period

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Lc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fdc

set_option hygiene false in
/-- `Fdc` abbreviates a term built from `baseFrameData`. -/
scoped notation "Fdc" => baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fdc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hmemc

set_option hygiene false in
open scoped Bc_2 «Fdc» «Yc» in
/-- `hmemc` abbreviates a term built from `u`. -/
scoped notation "hmemc" => fun {u v : Word (ShoreCharged ⊕ Bool)}
  {N : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc v) (S.outer.Tup O.sort × Fine.wordTy Yc u) ℂ}
  (h : N ∈ (Bc).mem u v) => (Fdc).bank_subset_mem O.sort h

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hmemc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EndCY

set_option hygiene false in
/-- `EndCY` abbreviates a term built from `cellEndCutPass`. -/
scoped notation "EndCY" => cellEndCutPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EndCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.probeInclY_probeRangeY

set_option hygiene false in
open scoped «XW» «inclTF» «probeLetters» in
/-- `probeInclY` abbreviates `(InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))`. -/
scoped notation "probeInclY" => (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))

set_option hygiene false in
open scoped CategoryTheory «AWY» in
/-- `probeRangeY` abbreviates `(AWY).adjoint (probeInclY) ≫ (probeInclY)`. -/
scoped notation "probeRangeY" => (AWY).adjoint (probeInclY) ≫ (probeInclY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.probeInclY_probeRangeY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RF

set_option hygiene false in
/-- `RF` abbreviates a term built from `cellGradeRF`. -/
scoped notation "RF" => cellGradeRF M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RF

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TW_2

set_option hygiene false in
/-- `TW` abbreviates a term built from `cellLastCross_twist`. -/
scoped notation "TW" => cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XG

set_option hygiene false in
open scoped TW_2 in
/-- `XG` abbreviates `(TW).passage₂.tensorLeft (TW).passage₂`. -/
scoped notation "XG" => (TW).passage₂.tensorLeft (TW).passage₂

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XG

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CC

set_option hygiene false in
/-- `CC` abbreviates a term built from `cellGradeCable_comm`. -/
scoped notation "CC" => cellGradeCable_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PrJY_PadJY_etc

set_option hygiene false in
open scoped «FPY» in
/-- `FLY` abbreviates `(Word.letter (Sum.inr (FPY)))`. -/
scoped notation "FLY" => (Word.letter (Sum.inr (FPY)))

set_option hygiene false in
/-- `PadJY` abbreviates a term built from `cellPadJ`. -/
scoped notation "PadJY" => cellPadJ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
open scoped «FPY» in
/-- `PrJY` abbreviates `ReadWords.projJ (FPY)`. -/
scoped notation "PrJY" => ReadWords.projJ (FPY)

set_option hygiene false in
/-- `QCnY` abbreviates a term built from `Detectors.PaddingPresentations.tensor`. -/
scoped notation "QCnY" => Detectors.PaddingPresentations.tensor ((PadJY) true) ((PadJY) false)

set_option hygiene false in
open scoped CategoryTheory «CoY» «EndCY» «PosEY» in
/-- `chiY` abbreviates `lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY)`. -/
scoped notation "chiY" => lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PrJY_PadJY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GdY

set_option hygiene false in
open scoped «EDagY» in
/-- `GdY` abbreviates `(EDagY).adjoint (fineCornerY Y)`. -/
scoped notation "GdY" => (EDagY).adjoint (fineCornerY Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GdY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GMulY

set_option hygiene false in
/-- `GMulY` abbreviates a term built from `cellGradeMul`. -/
scoped notation "GMulY" => cellGradeMul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GMulY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RFY

set_option hygiene false in
/-- `RFY` abbreviates a term built from `cellGradeRF`. -/
scoped notation "RFY" => cellGradeRF Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RFY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WT_WF_etc

set_option hygiene false in
open scoped CategoryTheory «AWY» «VacY» in
/-- `FB b` abbreviates `(((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit)`. -/
scoped notation "FB" b:max => (((VacY) b).alg.mul ≫ (AWY).adjoint ((VacY) b).alg.unit)

set_option hygiene false in
/-- `WF` abbreviates `wireListWord Y [false]`. -/
scoped notation "WF" => wireListWord Y [false]

set_option hygiene false in
/-- `WT` abbreviates `wireListWord Y [true]`. -/
scoped notation "WT" => wireListWord Y [true]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WT_WF_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_jCY_etc

set_option hygiene false in
open scoped «PcY» in
/-- `passcY` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped notation "passcY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY)
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR))

set_option hygiene false in
open scoped «BBY» «PcY» «passcY» in
/-- `CompY` abbreviates a term built from `FrameBank.compress`. -/
scoped notation "CompY" => FrameBank.compress Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
  (BBY)

set_option hygiene false in
open scoped «PcY» «passcY» in
/-- `DWY` abbreviates a term built from `Fine.wordData`. -/
scoped notation "DWY" => Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

set_option hygiene false in
open scoped «RngY» in
/-- `JCY` abbreviates `ExtCoiso (fun a => ((RngY) a).j)`. -/
scoped notation "JCY" => ExtCoiso (fun a => ((RngY) a).j)

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» «VacY» in
/-- `Mul₀Y` abbreviates a term built from `Detectors.Alpha.liftHostMul₀`. -/
scoped notation "Mul₀Y" => Detectors.Alpha.liftHostMul₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

set_option hygiene false in
open scoped «PcY» «passcY» in
/-- `TrWY` abbreviates a term built from `Fine.wordTransport`. -/
scoped notation "TrWY" => Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 «UReal» «VacY» in
/-- `Unit₀Y` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "Unit₀Y" => Detectors.Alpha.liftHostUnit₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract) (FixY)
  (HutY) Y.vacLaw (VacY) Y.symm

set_option hygiene false in
open scoped «RngY» in
/-- `jCY` abbreviates `fun a => ((RngY) a).j`. -/
scoped notation "jCY" => fun a => ((RngY) a).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.passcY_jCY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWY_2

set_option hygiene false in
open scoped «EDagY» «LObjY» in
/-- `AWY` abbreviates `Detectors.Alpha.AWords.dagger (EDagY) (LObjY)`. -/
scoped notation "AWY" => Detectors.Alpha.AWords.dagger (EDagY) (LObjY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AWY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_XsY

set_option hygiene false in
/-- `NY` abbreviates `openedNewCodes (fun t => Y.sortOpened (codes t) hper) L`. -/
scoped notation "NY" => openedNewCodes (fun t => Y.sortOpened (codes t) hper) L

set_option hygiene false in
/-- `XsY t` abbreviates `Y.sortRealized (codes t) hper`. -/
scoped notation "XsY" t => Y.sortRealized (codes t) hper

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_XsY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW_2

set_option hygiene false in
open scoped «LObjY» in
/-- `AW` abbreviates `Detectors.Alpha.AWords (LObjY)`. -/
scoped notation "AW" => Detectors.Alpha.AWords (LObjY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cab1

set_option hygiene false in
open scoped «PW» in
/-- `cab1` abbreviates `treeHostCab Y (PW) (WireTree.ofList [false])`. -/
scoped notation "cab1" => treeHostCab Y (PW) (WireTree.ofList [false])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cab1

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S1L_G1

set_option hygiene false in
open scoped «Eb» Rb_2 dW_3 lawsb_2 in
/-- `S1L` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "S1L" => (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
        (RecordDatum.leftActDv (lawsb) dW rfl)
        (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false) (RecordDatum.oid (lawsb) [(Rb).dual dW])))
          (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO false false)))
        (RecordDatum.otensor (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
            (RecordDatum.leftActDv (lawsb) dW rfl)
            (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO true)
              (RecordDatum.oid (lawsb) [(Rb).dual dW])))
            (RecordDatum.oadj (lawsb) (cellBlockPass Y N R' X (Eb) hK hO true false)))
          (RecordDatum.oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])))

set_option hygiene false in
open scoped «cw» «eH» lawsb_2 «p₀» in
/-- `G1` abbreviates a term built from `RecordDatum.ocomp`. -/
scoped notation "G1" => RecordDatum.ocomp (lawsb) (S1L) (RecordDatum.letterCable (lawsb) (eH) (p₀) [cw false])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.S1L_G1

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bwt

set_option hygiene false in
open scoped «Pc» «passc» in
/-- `bwt` abbreviates `Fine.baseWordTwist O.res hV hp h_vv g (Pc) (passc)`. -/
scoped notation "bwt" => Fine.baseWordTwist O.res hV hp h_vv g (Pc) (passc)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.bwt

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XY

set_option hygiene false in
/-- `XY` abbreviates a term built from `Y.sortsRealized`. -/
scoped notation "XY" => Y.sortsRealized hper (Y.cellSorts Y.gradeLetterDataOld Y.centreLetterDataOld comp)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.E0T

set_option hygiene false in
open scoped Kronecker ONEX_2 in
/-- `E0T` abbreviates `((ofEquiv (eI t) * emb t) ⊗ₖ ONEX)`. -/
scoped notation "E0T" => ((ofEquiv (eI t) * emb t) ⊗ₖ ONEX)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.E0T

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T₁Y_T₂Y_etc

set_option hygiene false in
open scoped «AlphY» in
/-- `T₁Y` abbreviates a term built from `AlphY`. -/
scoped notation "T₁Y" => (AlphY).rword (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)))

set_option hygiene false in
open scoped «AlphY» in
/-- `T₂Y` abbreviates a term built from `AlphY`. -/
scoped notation "T₂Y" => (AlphY).rword (FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

set_option hygiene false in
open scoped «AlphY» «LObjY» in
/-- `ιY b` abbreviates a term built from `AlphY`. -/
scoped notation "ιY" b => (AlphY).rincl (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.T₁Y_T₂Y_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XL

set_option hygiene false in
open scoped «CBaseY» «PcY» in
/-- `XL` abbreviates a term built from `FrameChain.adjoinedLift`. -/
scoped notation "XL" => FrameChain.adjoinedLift S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI Gm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD_XS

set_option hygiene false in
open scoped TAY_2 in
/-- `AD` abbreviates a term built from `a`. -/
scoped notation "AD" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) × (TAY)

set_option hygiene false in
open scoped TAY_2 «Wv» «XL» in
/-- `XS` abbreviates a term built from `XL`. -/
scoped notation "XS" => (XL).submatrix (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))
  (sortedWordEquiv S.outer Y.O Cd.RankZero (TAY) (Wv V))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD_XS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY

set_option hygiene false in
/-- `CCY` abbreviates `Y.centreSortCode Hz`. -/
scoped notation "CCY" => Y.centreSortCode Hz

set_option hygiene false in
open scoped «RY» in
/-- `WdY` abbreviates `((RY).wire (Y.sortList (Y.centreSortCode Hz))).obj`. -/
scoped notation "WdY" => ((RY).wire (Y.sortList (Y.centreSortCode Hz))).obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CCY_WdY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HtY_HfY_etc

set_option hygiene false in
open scoped «AlphY» «VacY» in
/-- `HfY` abbreviates `Detectors.Alpha.aread (AlphY).obj ((VacY) false).alg.obj`. -/
scoped notation "HfY" => Detectors.Alpha.aread (AlphY).obj ((VacY) false).alg.obj

set_option hygiene false in
open scoped «AlphY» «VacY» in
/-- `HtY` abbreviates `Detectors.Alpha.aread (AlphY).obj ((VacY) true).alg.obj`. -/
scoped notation "HtY" => Detectors.Alpha.aread (AlphY).obj ((VacY) true).alg.obj

set_option hygiene false in
open scoped CategoryTheory «BraidedY» «VacY» «mulY» in
/-- `MbY b` abbreviates `((BraidedY).pass b ((VacY) b).alg.obj) ≫ mulY b`. -/
scoped notation "MbY" b:max => ((BraidedY).pass b ((VacY) b).alg.obj) ≫ mulY b

set_option hygiene false in
/-- `eHRY` abbreviates a term built from `cellHostRange_e`. -/
scoped notation "eHRY" => cellHostRange_e Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option hygiene false in
/-- `selfHRY` abbreviates a term built from `cellHostRange_self`. -/
scoped notation "selfHRY" => cellHostRange_self Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HtY_HfY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtY

set_option hygiene false in
/-- `AtY` abbreviates a term built from `cellGradeAtoms`. -/
scoped notation "AtY" => cellGradeAtoms Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI_2

set_option hygiene false in
/-- `BI` abbreviates a term built from `CellBentInputs.ofRest`. -/
scoped notation "BI" => (CellBentInputs.ofRest Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hsym hcpass hbp hbpw
    hbp_p vsel).data

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BI_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MLk_MRk

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» «tyK» in
/-- `MLk a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MLk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyK a).1 (tyK a).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» «tyK» in
/-- `MRk a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MRk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyK a).1 (tyK a).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MLk_MRk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsg

set_option hygiene false in
open scoped «Ib» «hWb» in
/-- `lawsg` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsg" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsg

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRLY

set_option hygiene false in
/-- `CRLY` abbreviates a term built from `cellLastRead`. -/
scoped notation "CRLY" => cellLastRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NG

set_option hygiene false in
/-- `NG` abbreviates `(openedNewCodes Dt L).G`. -/
scoped notation "NG" => (openedNewCodes Dt L).G

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NG

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NM

set_option hygiene false in
/-- `NM` abbreviates `(openedNewCodes Dt L).mixed`. -/
scoped notation "NM" => (openedNewCodes Dt L).mixed

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NM

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BD

set_option hygiene false in
/-- `BD` abbreviates a term built from `baseFrameData`. -/
scoped notation "BD" => baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SWB_2

set_option hygiene false in
open scoped «Eb» in
/-- `SWB` abbreviates a term built from `RecordDatum.fusedSelfPairing`. -/
scoped notation "SWB" => RecordDatum.fusedSelfPairing (laws := X.bendWireDatum_laws (Eb) false)
  RecordDatum.wireDual (X.bendWirePairD R' (Eb) sb) (X.bendWirePairW R' (Eb) sb) true

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SWB_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTl

set_option hygiene false in
open scoped «BWY» ExtCY_2 «YB» in
/-- `WTl l` abbreviates `Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))`. -/
scoped notation "WTl" l:max => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WTl

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CSc_CLx

set_option hygiene false in
open scoped «WTl» in
/-- `CLx x` abbreviates a term built from `Equiv.cast`. -/
scoped notation "CLx" x:max => Equiv.cast (congrArg (fun l => WTl l) (Y.liftWire_rword x).symm)

set_option hygiene false in
open scoped «WTl» in
/-- `CSc c` abbreviates a term built from `Equiv.cast`. -/
scoped notation "CSc" c:max => Equiv.cast (congrArg (fun l => WTl l) (Y.sortList_rword c).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CSc_CLx

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWd_eQ_etc

set_option hygiene false in
/-- `BWd` abbreviates a term built from `Chains.ReadWords.Words`. -/
scoped notation "BWd" => Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
  pDL pAR pL1 pLv pAL pR1 pRv pDR)

set_option hygiene false in
open scoped «BW» in
/-- `ZW w` abbreviates a term built from `Word.tensor`. -/
scoped notation "ZW" w => (Word.tensor (Word.tensor (.letter (Sum.inl ShoreCharged.V)) ((BW) w))
  (.letter (Sum.inl ShoreCharged.Vd)) : BWd)

set_option hygiene false in
/-- `eQ` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "eQ" => (InducedCategory.homMk (cellCutE M O hV l₀ r₀) : @Quiver.Hom (BWd) _ .empty .empty)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BWd_eQ_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB_3

set_option hygiene false in
/-- `BB` abbreviates a term built from `baseFrameBank`. -/
scoped notation "BB" => baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots finite O.sort

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BB_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBk

set_option hygiene false in
/-- `PBk φ` abbreviates a term built from `padBlock`. -/
scoped notation "PBk" φ => padBlock M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw φ

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PT

set_option hygiene false in
/-- `PT` abbreviates a term built from `cellPointT`. -/
scoped notation "PT" => cellPointT M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WCb_FPb_etc

set_option hygiene false in
open scoped «PB» in
/-- `FPb w` abbreviates `S.outer.framePassage (wordCar (PB) w) (Fine.lastTwo O.sort)`. -/
scoped notation "FPb" w => S.outer.framePassage (wordCar (PB) w) (Fine.lastTwo O.sort)

set_option hygiene false in
open scoped BWd_eQ_etc in
/-- `LV` abbreviates `(.letter (Sum.inl ShoreCharged.V) : BWd)`. -/
scoped notation "LV" => (.letter (Sum.inl ShoreCharged.V) : BWd)

set_option hygiene false in
open scoped BWd_eQ_etc in
/-- `LVd` abbreviates `(.letter (Sum.inl ShoreCharged.Vd) : BWd)`. -/
scoped notation "LVd" => (.letter (Sum.inl ShoreCharged.Vd) : BWd)

set_option hygiene false in
/-- `WCb` abbreviates a term built from `wordCar`. -/
scoped notation "WCb" => wordCar (baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M))
  (shoreFine M xfer (rightFine M xfer)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WCb_FPb_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padInclY_ExtLetters_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory ExtCY_2 in
/-- `ExtLetters` abbreviates `(ExtCY).letter false ⊗ (ExtCY).letter true`. -/
scoped notation "ExtLetters" => (ExtCY).letter false ⊗ (ExtCY).letter true

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `XW` abbreviates `(Y.jRealWord ⊗ Y.jRealWord : Detectors.Alpha.AWords (LObjY))`. -/
scoped notation "XW" => (Y.jRealWord ⊗ Y.jRealWord : Detectors.Alpha.AWords (LObjY))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «UReal» in
/-- `inclTF` abbreviates `((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl`. -/
scoped notation "inclTF" => ((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl

set_option hygiene false in
open scoped «WLY» in
/-- `padInclY` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "padInclY" => BimCat.cutPairIncl (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WLY)
  (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «LObjY» in
/-- `probeLetters` abbreviates a term built from `FreeMonoidalCategory.of`. -/
scoped notation "probeLetters" => (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗
  FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) : Detectors.Alpha.AWords (LObjY))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.padInclY_ExtLetters_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_4

set_option hygiene false in
open scoped NN_2 in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WHH_Hc0_2

set_option hygiene false in
/-- `Hc0` abbreviates `(Dt (RNatSort.comp 0)).code.H`. -/
scoped notation "Hc0" => (Dt (RNatSort.comp 0)).code.H

set_option hygiene false in
open scoped NN_2 in
/-- `WHH` abbreviates `cellWord Y (NN) R' X E H ++ cellWord Y (NN) R' X E H`. -/
scoped notation "WHH" => cellWord Y (NN) R' X E H ++ cellWord Y (NN) R' X E H

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WHH_Hc0_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJY_2

set_option hygiene false in
/-- `PJY` abbreviates a term built from `cellPadJ`. -/
scoped notation "PJY" => cellPadJ Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PJY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.K_Pab

set_option hygiene false in
/-- `K′` abbreviates `adjoinedSort S.outer Y.O (Fintype.card J)`. -/
scoped notation "K′" => adjoinedSort S.outer Y.O (Fintype.card J)

set_option hygiene false in
open scoped «PcY» in
/-- `Pab` abbreviates `(Fine.wordCar (PcY) a).tensor (Fine.wordCar (PcY) b)`. -/
scoped notation "Pab" => (Fine.wordCar (PcY) a).tensor (Fine.wordCar (PcY) b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.K_Pab

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wab

set_option hygiene false in
open scoped «YB» in
/-- `Wab` abbreviates `Fine.wordTy (YB) a × Fine.wordTy (YB) b`. -/
scoped notation "Wab" => Fine.wordTy (YB) a × Fine.wordTy (YB) b

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wab

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cExtY_cLiftY_etc

set_option hygiene false in
/-- `cExtY` abbreviates a term built from `cellExtOfCompress`. -/
scoped notation "cExtY" => cellExtOfCompress Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
/-- `cLiftY` abbreviates a term built from `cellLiftOfExt`. -/
scoped notation "cLiftY" => cellLiftOfExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
open scoped «PcY» passcY_2 in
/-- `wIsoY` abbreviates a term built from `Fine.wordIso`. -/
scoped notation "wIsoY" => Fine.wordIso Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cExtY_cLiftY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_2

set_option hygiene false in
/-- `NY` abbreviates `openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L`. -/
scoped notation "NY" => openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_3

set_option hygiene false in
open scoped «CBaseY» NY_2 «YB» in
/-- `TAY` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd
  (fun t => (CBaseY) (sc t).U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftY

set_option hygiene false in
open scoped «CBaseY» NY_2 «PcY» in
/-- `LiftY` abbreviates a term built from `FrameChain.adjoinedLift`. -/
scoped notation "LiftY" => FrameChain.adjoinedLift S.outer (NY).G (NY).mixed Cd Y.O (PcY)
  (fun t => (cellCodes Y (fun t => (sc t).leftCode hper) t).emb) (fun t => (CBaseY) (sc t).U)
  (fun t => CellWordCode.keptPairCoords (Y := Y) (U := (sc t).U)) Gm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullC

set_option hygiene false in
/-- `FullC` abbreviates a term built from `cellExtFullAct`. -/
scoped notation "FullC" => cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FullC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.P₁W_P₂W

set_option hygiene false in
open scoped «dW» «lawsb» in
/-- `P₁W` abbreviates `RecordDatum.letterSnakePairing (lawsb) snakeW dW`. -/
scoped notation "P₁W" => RecordDatum.letterSnakePairing (lawsb) snakeW dW

set_option hygiene false in
open scoped «dW» «lawsb» in
/-- `P₂W` abbreviates `(RecordDatum.OPairing.dualLetter (lawsb) snakeW dW rfl).P`. -/
scoped notation "P₂W" => (RecordDatum.OPairing.dualLetter (lawsb) snakeW dW rfl).P

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.P₁W_P₂W

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD

set_option hygiene false in
/-- `AD[ d ]` abbreviates `Y.O.res.α (pairSwap Y (cellPair₀ Y) d)`. -/
scoped notation "AD[" d "]" => Y.O.res.α (pairSwap Y (cellPair₀ Y) d)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX_3

set_option hygiene false in
open scoped «BXY» in
/-- `ONEX` abbreviates `(1 : Matrix (BXY) (BXY) ℂ)`. -/
scoped notation "ONEX" => (1 : Matrix (BXY) (BXY) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ONEX_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MatY

set_option hygiene false in
open scoped «CBaseY» «YB» in
/-- `MatY A B` abbreviates a term built from `Matrix`. -/
scoped notation "MatY" A:max B:max => Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) B))
  (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) A)) ℂ

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MatY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamW

set_option hygiene false in
/-- `LamW` abbreviates a term built from `cellLambdaW`. -/
scoped notation "LamW" => cellLambdaW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw h_vv lxfer hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LamW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MbT_VsT

set_option hygiene false in
open scoped «Ib» «Rb» in
/-- `MbT` abbreviates `((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop`. -/
scoped notation "MbT" => ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop

set_option hygiene false in
open scoped «Ib» «Rb» in
/-- `VsT` abbreviates a term built from `Rb`. -/
scoped notation "VsT" => ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MbT_VsT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_2

set_option hygiene false in
/-- `hW` abbreviates `cellHostWord Y N R' X E U`. -/
scoped notation "hW" => cellHostWord Y N R' X E U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc_2

set_option hygiene false in
/-- `Cc` abbreviates a term built from `cellWireCell`. -/
scoped notation "Cc" => cellWireCell Y N R' X E hK hO K hNe hNm hNu O A (cellWirePass₀ Y N R' X E hK hO K Pp UL)
  (cellWireCross₀ Y N R' X E hK hO K Pp UL) c₀ s₀ Inc z dB root slotInc slotGroup
  (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
  root_spec hstabm hstabc hstabs slot_z inc_surj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CV

set_option hygiene false in
open scoped Cc_2 in
/-- `CV` abbreviates `(Cc).vacua`. -/
scoped notation "CV" => (Cc).vacua

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wL

set_option hygiene false in
open scoped lawsb_3 in
/-- `wL` abbreviates `(⟨[c]⟩ : RecordDatum.WordCat (lawsb))`. -/
scoped notation "wL" => (⟨[c]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NatW

set_option hygiene false in
open scoped «RLaws» hW_2 in
/-- `NatW f` abbreviates a term built from `RecordDatum.CabNat`. -/
scoped notation "NatW " f:max => RecordDatum.CabNat (laws := RLaws) (h := (⟨hW⟩ : RecordDatum.WordCat (RLaws)))
    (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K))
    (fun c => RecordDatum.wordRd (RLaws) (cellWirePass₀ Y N R' X E hK hO K Pp UL c)) (RecordDatum.wordRd (RLaws) f)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NatW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_eH_etc

set_option hygiene false in
open scoped «Eb» in
/-- `X₀` abbreviates `cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL`. -/
scoped notation "X₀" => cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL

set_option hygiene false in
open scoped «Eb» in
/-- `p₀` abbreviates `cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL`. -/
scoped notation "p₀" => cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL

set_option hygiene false in
open scoped «Eb» Rb_2 lawsb_2 in
/-- `Cu` abbreviates a term built from `cellWireCell`. -/
scoped notation "Cu" => cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A (p₀) (X₀) c₀ s₀ Unit (Rb).unitIncZ dB root
  (Rb).unitSlotInc ⊤ (obimod_cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) root_spec hstabm hstabc hstabs (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
  (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

set_option hygiene false in
/-- `CUV` abbreviates `(Cu).vacua`. -/
scoped notation "CUV" => (Cu).vacua

set_option hygiene false in
open scoped «Eb» in
/-- `eH` abbreviates `cellHostE Y N R' X (Eb) hK hO K`. -/
scoped notation "eH" => cellHostE Y N R' X (Eb) hK hO K

set_option hygiene false in
open scoped «Eb» in
/-- `hW` abbreviates `cellHostWord Y N R' X (Eb) U`. -/
scoped notation "hW" => cellHostWord Y N R' X (Eb) U

set_option hygiene false in
open scoped «Eb» in
/-- `mH` abbreviates `cellHostMul Y N R' X (Eb) hK hO K`. -/
scoped notation "mH" => cellHostMul Y N R' X (Eb) hK hO K

set_option hygiene false in
open scoped «Eb» in
/-- `uH` abbreviates `cellHostUnit Y N R' X (Eb) hK hO K`. -/
scoped notation "uH" => cellHostUnit Y N R' X (Eb) hK hO K

set_option hygiene false in
open scoped lawsb_2 in
/-- `wL` abbreviates `(⟨[c]⟩ : RecordDatum.WordCat (lawsb))`. -/
scoped notation "wL" => (⟨[c]⟩ : RecordDatum.WordCat (lawsb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_eH_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI

set_option hygiene false in
open scoped «Eb» Rb_2 lawsb_2 in
/-- `CuI` abbreviates a term built from `cellWireCell`. -/
scoped notation "CuI" => cellWireCell Y N R' X (Eb) I.hK I.hO I.K I.hNe I.hNm I.hNu I.O I.A
  (cellWirePass₀ Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL) (cellWireCross₀ Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL) I.c₀
  I.s₀ Unit (Rb).unitIncZ I.dB I.root (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hUL)
  (obimod_cellWireCross₀ Y N R' X (Eb) I.hK I.hO I.K I.Pp I.UL I.hN I.hper I.h₁ I.h₂ I.hUL I.hNe) I.hcd I.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) I.root_spec I.hstabm I.hstabc I.hstabs
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SR_QR_etc

set_option hygiene false in
/-- `QR` abbreviates `cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀`. -/
scoped notation "QR" => cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀

set_option hygiene false in
/-- `SR` abbreviates `cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀`. -/
scoped notation "SR" => cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀

set_option hygiene false in
/-- `SDT` abbreviates a term built from `BimCat.shoreDataT`. -/
scoped notation "SDT" => BimCat.shoreDataT (SR) (QR) (M.toPair.srcWire O hV hp pR1 pL1)
  (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
  (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SR_QR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY_3

set_option hygiene false in
open scoped ExtCY_2 HutY_2 «PFixY» «PLawY» «PLiftY» «UReal» in
/-- `FamY` abbreviates a term built from `Detectors.Alpha.liftFamily`. -/
scoped notation "FamY" => Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY)
  (HutY) (PLawY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FamY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostCY

set_option hygiene false in
/-- `HostCY` abbreviates a term built from `cellJHost`. -/
scoped notation "HostCY" => cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostCY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wR

set_option hygiene false in
open scoped «RLaws» in
/-- `wR f` abbreviates `RecordDatum.wordRd (RLaws) f`. -/
scoped notation "wR" f:max => RecordDatum.wordRd (RLaws) f

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MidS

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «CBaseY» «YB» in
/-- `MidS s h` abbreviates a term built from `Matrix.of`. -/
scoped notation "MidS" s:max h:max => (Matrix.of fun w v => pairReadAll Y (Chains.midTensor r l) (s, w)
    (s, (cellAppendEquiv Y (cellWv Y ⊗ (X₁ ⊗ X₂)) (cellW Y)).symm ((cellAppendEquiv Y (cellWv Y) (X₁ ⊗ X₂)).symm
      ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1, h), (cellAppendEquiv Y (cellWv Y) (cellW Y) v).2)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))) (Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MidS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd_2

set_option hygiene false in
open scoped «Eb» NY_2 in
/-- `cwd` abbreviates `cellWord Y (NY) R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y (NY) R' X (Eb)

set_option hygiene false in
open scoped «Eb» NY_2 in
/-- `cwe` abbreviates `cellWordEquiv Y (NY) R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y (NY) R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.scR

set_option hygiene false in
/-- `scR` abbreviates `kapp% (RNatCell.cellSorts Y Hg) Hz comp`. -/
scoped notation "scR" => kapp% (RNatCell.cellSorts Y Hg) Hz comp

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.scR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR

set_option hygiene false in
/-- `LcR` abbreviates `kapp% (RNatCell.ownLeftD Y hper Hg) Hz comp kc Dd`. -/
scoped notation "LcR" => kapp% (RNatCell.ownLeftD Y hper Hg) Hz comp kc Dd

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NR

set_option hygiene false in
open scoped «LcR» in
/-- `NR` abbreviates `openedNewCodes (cellCodes Y (LcR)) L`. -/
scoped notation "NR" => openedNewCodes (cellCodes Y (LcR)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EbR

set_option hygiene false in
/-- `EbR` abbreviates `H.refinedExtended HL LR`. -/
scoped notation "EbR" => H.refinedExtended HL LR

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EbR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SwR_IR_etc

set_option hygiene false in
open scoped «LcR» «NR» in
/-- `IR` abbreviates `fun t : (NR).τ => openedIdx S (cellCodes Y (LcR) t).word`. -/
scoped notation "IR" => fun t : (NR).τ => openedIdx S (cellCodes Y (LcR) t).word

set_option hygiene false in
open scoped «NR» «scR» in
/-- `QR` abbreviates a term built from `t`. -/
scoped notation "QR" => fun t : (NR).τ => Y.sortsOwnPassD hper (scR) kc Dd L (cellLiftLetter Y x) t

set_option hygiene false in
open scoped «NR» in
/-- `SwR` abbreviates `fun t : (NR).τ => sortWords Y Hg Hz comp t`. -/
scoped notation "SwR" => fun t : (NR).τ => sortWords Y Hg Hz comp t

set_option hygiene false in
open scoped «NR» in
/-- `eIR` abbreviates `fun t : (NR).τ => Y.ownCoordsD hper Hg Hz comp kc Dd t`. -/
scoped notation "eIR" => fun t : (NR).τ => Y.ownCoordsD hper Hg Hz comp kc Dd t

set_option hygiene false in
open scoped «LcR» «NR» in
/-- `embR` abbreviates `fun t : (NR).τ => (cellCodes Y (LcR) t).emb`. -/
scoped notation "embR" => fun t : (NR).τ => (cellCodes Y (LcR) t).emb

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SwR_IR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HLx

set_option hygiene false in
/-- `HLx x` abbreviates `hostIncl Y (cellLiftLetter Y x)`. -/
scoped notation "HLx" x:max => hostIncl Y (cellLiftLetter Y x)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HLx

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.i₀

set_option hygiene false in
/-- `i₀` abbreviates `(H.pieceEquiv s.1 ⟨s.2.val, hs⟩).1`. -/
scoped notation "i₀" => (H.pieceEquiv s.1 ⟨s.2.val, hs⟩).1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.i₀

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HA_SL_etc

set_option hygiene false in
/-- `HA o` abbreviates `headAction (Dt := Dt) (L := L) (copiedPt S) o s.1`. -/
scoped notation "HA" o:max => headAction (Dt := Dt) (L := L) (copiedPt S) o s.1

set_option hygiene false in
/-- `HF` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl false)).H`. -/
scoped notation "HF" => ((openedNewCodes Dt L).family.code (Sum.inl false)).H

set_option hygiene false in
/-- `HT` abbreviates `((openedNewCodes Dt L).family.code (Sum.inl true)).H`. -/
scoped notation "HT" => ((openedNewCodes Dt L).family.code (Sum.inl true)).H

set_option hygiene false in
/-- `PL` abbreviates a term built from `X.placeCut`. -/
scoped notation "PL" => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl false) (HA false) iL

set_option hygiene false in
/-- `PR` abbreviates a term built from `X.placeCut`. -/
scoped notation "PR" => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inl true) (HA true) iR

set_option hygiene false in
/-- `PZ` abbreviates a term built from `X.placeCut`. -/
scoped notation "PZ" => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf s.1)) (Sum.inr RNatSort.centre) (ρZ s.1) x

set_option hygiene false in
open scoped Matrix in
/-- `SL o u` abbreviates a term built from `placeSlice`. -/
scoped notation "SL" o:max u:max => (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf s.1)) (HA o) u)ᴴ

set_option hygiene false in
open scoped Matrix in
/-- `SZ c` abbreviates a term built from `placeSlice`. -/
scoped notation "SZ" c:max => (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf s.1)) (ρZ s.1) c)ᴴ

set_option hygiene false in
open scoped «i₀» in
/-- `Θ` abbreviates `X.legPairReader E.srt E.rs E.img E.act s.1 (i₀)`. -/
scoped notation "Θ" => X.legPairReader E.srt E.rs E.img E.act s.1 (i₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HA_SL_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KJ

set_option hygiene false in
/-- `KJ` abbreviates a term built from `cellKJ`. -/
scoped notation "KJ" => cellKJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QmS

set_option hygiene false in
/-- `QmS` abbreviates a term built from `j`. -/
scoped notation "QmS" => (fun j => middleAction (openedCodeOpening Dt L (RNatSort.comp j)).emb
  (fun x => c • Y.cellLegsAct Dt χ hw j x))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QmS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PZ

set_option hygiene false in
/-- `PZ` abbreviates a term built from `X.placeCut`. -/
scoped notation "PZ" => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ρZ j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WireNil

set_option hygiene false in
open scoped «YB» in
/-- `WireNil` abbreviates `Fine.wordTy (YB) (wireBase Y [])`. -/
scoped notation "WireNil" => Fine.wordTy (YB) (wireBase Y [])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WireNil

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostW_2

set_option hygiene false in
open scoped «AlphY» «YB» in
/-- `HostW` abbreviates `Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))`. -/
scoped notation "HostW" => Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostW_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacU

set_option hygiene false in
/-- `VacU` abbreviates a term built from `cellVacObjU`. -/
scoped notation "VacU" => cellVacObjU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IotaU

set_option hygiene false in
/-- `IotaU` abbreviates `cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀`. -/
scoped notation "IotaU" => cellVacιU M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IotaU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassW

set_option hygiene false in
/-- `PassW` abbreviates a term built from `cellVacPassW`. -/
scoped notation "PassW" => cellVacPassW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassWd

set_option hygiene false in
/-- `PassWd` abbreviates a term built from `cellVacPassWd`. -/
scoped notation "PassWd" => cellVacPassWd M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PassWd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostR_HostL_etc

set_option hygiene false in
/-- `HostL` abbreviates a term built from `M.leftSide.shoreHost`. -/
scoped notation "HostL" => M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
  (M.outerFamily.sort_slotAt true r₀)

set_option hygiene false in
/-- `HostR` abbreviates a term built from `M.rightSide.shoreHost`. -/
scoped notation "HostR" => M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
  (M.outerFamily.sort_slotAt false l₀)

set_option hygiene false in
/-- `WL` abbreviates `(carrierData O.res M.L1 hV hp pL1).letter`. -/
scoped notation "WL" => (carrierData O.res M.L1 hV hp pL1).letter

set_option hygiene false in
/-- `cPI` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "cPI" => BimCat.cutPairIncl (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) (WL)
  (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))

set_option hygiene false in
/-- `eC` abbreviates a term built from `BimCat.centralUnit`. -/
scoped notation "eC" => BimCat.centralUnit (F := cornerRefFrobenius hV) (M.cellPos O hV (l₀, r₀))
  (M.cellPos_central O hV (l₀, r₀))

set_option hygiene false in
open scoped CategoryTheory in
/-- `uC` abbreviates `M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀`. -/
scoped notation "uC" => M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostR_HostL_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PSA_2

set_option hygiene false in
/-- `PSA` abbreviates a term built from `pairSlotAct`. -/
scoped notation "PSA" => pairSlotAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots I C finite

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PSA_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.U₀Y

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory ExtCY_2 in
/-- `U₀Y` abbreviates a term built from `λ_`. -/
scoped notation "U₀Y" => (λ_ (𝟙_ (BimCat (cornerRefFrobenius (corner_one Y.O.res))))).inv ≫
  ((ExtCY).Q.unit.hom ⊗ₘ (ExtCY).P.unit.hom)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.U₀Y

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rj

set_option hygiene false in
/-- `Rj` abbreviates a term built from `X.fusedInputsSys`. -/
scoped notation "Rj" => (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.adjoinWire
  (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
    (X.fusedWireSys E.srt E.rs E.readerL false))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rj

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PUY

set_option hygiene false in
/-- `PUY` abbreviates a term built from `passesCarrier_unitC`. -/
scoped notation "PUY" => passesCarrier_unitC Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PUY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoevY

set_option hygiene false in
/-- `CoevY` abbreviates a term built from `carrierCoev`. -/
scoped notation "CoevY" => carrierCoev Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.L1 Y.M.Lv
  Y.M.cup_hom (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (passesCarrier_unitC Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res))
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CoevY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL_3

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «CBaseY» «YB» in
/-- `WL s` abbreviates a term built from `Matrix.of`. -/
scoped notation "WL" s:max => (Matrix.of fun w kv => pairReadAll Y ((α_ B (cellWv Y) (cellW Y)).inv ≫ (A ▷ cellW Y))
    (s, w) (s, (cellAppendEquiv Y B (cellWv Y ⊗ cellW Y)).symm kv) :
  Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y)))
    (Fine.wordTy (YB) ((CBaseY) B) × Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))) ℂ)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WL_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWT_LWX_etc

set_option hygiene false in
open scoped «FAlphY» LFX QFX in
/-- `CER x r` abbreviates `copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) r)`. -/
scoped notation "CER" x:max r:max => copyTransportE Y (letterCore (FAlphY) (LFX[x]) (QFX[x]) r)

set_option hygiene false in
open scoped «FAlphY» LFX in
/-- `LWX x` abbreviates `(FAlphY).word (LFX[x])`. -/
scoped notation "LWX" x:max => (FAlphY).word (LFX[x])

set_option hygiene false in
open scoped «FWAY» in
/-- `COLR x r e` abbreviates a term built from `Equiv.refl`. -/
scoped notation "COLR" x:max r:max e:max => ((Equiv.refl (Fin Y.O.k)).prodCongr ((e).symm.prodCongr
  (liftBaseEquiv Y x).symm)).trans ((Equiv.refl (Fin Y.O.k)).prodCongr ((FWAY) r (LWX x)).symm)

set_option hygiene false in
open scoped «FBWY» «FExtY» «YB» in
/-- `FWT r` abbreviates `Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj r))`. -/
scoped notation "FWT" r:max => Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj r))

set_option hygiene false in
open scoped «FWAY» in
/-- `ROWR x r e` abbreviates a term built from `Equiv.refl`. -/
scoped notation "ROWR" x:max r:max e:max => (Equiv.refl (Fin Y.O.k)).prodCongr
  (((liftBaseEquiv Y x).symm.prodCongr (e).symm).trans ((FWAY) (LWX x) r).symm)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWT_LWX_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Evc

set_option hygiene false in
/-- `Evc` abbreviates a term built from `cellJVacE`. -/
scoped notation "Evc" => cellJVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Evc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dWb

set_option hygiene false in
open scoped Rb_3 in
/-- `dWb` abbreviates a term built from `Rb`. -/
scoped notation "dWb" => ((Rb).dual (RecordDatum.wire (R := X.fusedDatum E)) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dWb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.U₀Y_2

set_option hygiene false in
open scoped ExtCY_2 FixY_2 HutY_2 LiftsY_2 URealY_2 «VacY» in
/-- `U₀Y` abbreviates a term built from `Detectors.Alpha.liftHostUnit₀`. -/
scoped notation "U₀Y" => Detectors.Alpha.liftHostUnit₀ (D := ExtCY) (S := (ExtCY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw (VacY) Y.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.U₀Y_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JFDY_OActY_etc

set_option hygiene false in
/-- `JFDY` abbreviates a term built from `jointFrameData`. -/
scoped notation "JFDY" => jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive
  Y.conj Y.keep Y.roots

set_option hygiene false in
/-- `OActY` abbreviates a term built from `cellOpenedAct`. -/
scoped notation "OActY" => cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite

set_option hygiene false in
open scoped «BBY» in
/-- `PRY` abbreviates a term built from `Fine.pairRead`. -/
scoped notation "PRY" => Fine.pairRead Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (BBY)

set_option hygiene false in
/-- `PassY` abbreviates a term built from `Fine.passesCarrier_word`. -/
scoped notation "PassY" => Fine.passesCarrier_word Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _
  (jointPass Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.O (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JFDY_OActY_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dRY_dLY

set_option hygiene false in
/-- `dLY` abbreviates `dLW Y`. -/
scoped notation "dLY" => dLW Y

set_option hygiene false in
/-- `dRY` abbreviates `dRW Y`. -/
scoped notation "dRY" => dRW Y

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dRY_dLY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NpD

set_option hygiene false in
/-- `NpD` abbreviates `cellPlacement cell (cellCodes cell Lc) L`. -/
scoped notation "NpD" => cellPlacement cell (cellCodes cell Lc) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NpD

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hcJ

set_option hygiene false in
/-- `hcJ` abbreviates `H.refinedSlotCounts_of_pieces HL hcnt`. -/
scoped notation "hcJ" => H.refinedSlotCounts_of_pieces HL hcnt

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hcJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.adjB_kL_etc

set_option hygiene false in
/-- `TwS` abbreviates `M.shoreTwist O hV hp pDL pDR`. -/
scoped notation "TwS" => M.shoreTwist O hV hp pDL pDR

set_option hygiene false in
/-- `adjB` abbreviates a term built from `BimCat.bimMonoidalDagger`. -/
scoped notation "adjB" => (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint

set_option hygiene false in
/-- `kL` abbreviates `(cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.k`. -/
scoped notation "kL" => (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.k

set_option hygiene false in
/-- `kR` abbreviates `(cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.k`. -/
scoped notation "kR" => (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.k

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.adjB_kL_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sZ

set_option hygiene false in
open scoped «Rn» WH_UH_etc ZW_cZ in
/-- `sZ` abbreviates a term built from `j`. -/
scoped notation "sZ" => fun j => (Rn).conj (X.ι (WH).b_field.choose * (X.ι (ZW).b_field.choose)⁻¹) •
  centreSupp E hK hO hF (cellBlockRoot Y X) j (hostDB Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.sZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB_3

set_option hygiene false in
/-- `WFPB` abbreviates a term built from `Np.bendAdjoinFramePlacement`. -/
scoped notation "WFPB" => Np.bendAdjoinFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFPB_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_3

set_option hygiene false in
/-- `NY` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L`. -/
scoped notation "NY" => openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd_3

set_option hygiene false in
open scoped «Eb» NY_3 in
/-- `cwd` abbreviates `cellWord Y (NY) R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y (NY) R' X (Eb)

set_option hygiene false in
open scoped «Eb» NY_3 in
/-- `cwe` abbreviates `cellWordEquiv Y (NY) R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y (NY) R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cwe_cwd_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_4

set_option hygiene false in
open scoped «CBaseY» NY_3 «YB» in
/-- `TAY` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd
  (fun t => (CBaseY) (sc t).U))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NCW

set_option hygiene false in
open scoped «CBaseY» in
/-- `NCW` abbreviates a term built from `FrameChain.newCellWord`. -/
scoped notation "NCW" => FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NCW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XB

set_option hygiene false in
open scoped «PassY» in
/-- `XB b` abbreviates `Chains.StrandPassages.X (PassY) b`. -/
scoped notation "XB" b:max => Chains.StrandPassages.X (PassY) b

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.B4

set_option hygiene false in
open scoped «Rn» «cw» in
/-- `B4` abbreviates `[cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]`. -/
scoped notation "B4" => [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.B4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₂n

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `O₂n` abbreviates `RecordDatum.OPairing.dualLetter (RLaws) snake (cw true) rfl`. -/
scoped notation "O₂n" => RecordDatum.OPairing.dualLetter (RLaws) snake (cw true) rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₂n

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsB_hbB

set_option hygiene false in
open scoped «Eb» in
/-- `hbB` abbreviates `X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL`. -/
scoped notation "hbB" => X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL

set_option hygiene false in
open scoped «Eb» in
/-- `hsB` abbreviates `X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL`. -/
scoped notation "hsB" => X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hsB_hbB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snk

set_option hygiene false in
/-- `snk` abbreviates `X.adjoinWireDatum_snake R' E`. -/
scoped notation "snk" => X.adjoinWireDatum_snake R' E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snk

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DW_EW_etc

set_option hygiene false in
open scoped «RLaws» «Rn» «cw» in
/-- `BW` abbreviates a term built from `cw`. -/
scoped notation "BW" => (⟨[cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `DW` abbreviates `(⟨[cw true]⟩ : RecordDatum.WordCat (RLaws))`. -/
scoped notation "DW" => (⟨[cw true]⟩ : RecordDatum.WordCat (RLaws))

set_option hygiene false in
open scoped «RLaws» «Rn» «cw» in
/-- `EW` abbreviates `(⟨[(Rn).dual (cw true)]⟩ : RecordDatum.WordCat (RLaws))`. -/
scoped notation "EW" => (⟨[(Rn).dual (cw true)]⟩ : RecordDatum.WordCat (RLaws))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.DW_EW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₂n_PBn

set_option hygiene false in
open scoped «RLaws» «cw» «snk» in
/-- `O₂n` abbreviates `RecordDatum.OPairing.dualLetter (RLaws) (snk) (cw true) rfl`. -/
scoped notation "O₂n" => RecordDatum.OPairing.dualLetter (RLaws) (snk) (cw true) rfl

set_option hygiene false in
open scoped «RLaws» «cw» «snk» in
/-- `PBn` abbreviates a term built from `RecordDatum.OPairing.block`. -/
scoped notation "PBn" => RecordDatum.OPairing.block (RecordDatum.OPairing.ofLetter (RLaws) (snk) (cw true))
  (RecordDatum.OPairing.dualLetter (RLaws) (snk) (cw true) rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₂n_PBn

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vJ1_YzJ1_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «DtD» «NN» «Rn» WHH_Hc0 in
/-- `EcJ1 p` abbreviates a term built from `Matrix.of`. -/
scoped notation "EcJ1" p:max => (Matrix.of fun (w : WordIdx (Rn).letterDim (WHH)) (_ : WordIdx (Rn).letterDim []) =>
  X.L.complexEmbedding root * (cellDiagCode (Dd 1)).cup p.1.2 p.2 *
    ((DtD) (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm (p.1.1,
      (cellKeptEquiv Y (H ⊗ H)).symm ((cellAppendEquiv Y H H).symm
        (cellWordEquiv Y (NN) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (NN) R' X E H)
          (cellWord Y (NN) R' X E H) w).1,
        cellWordEquiv Y (NN) R' X E H (appendEquiv (Rn).letterDim (cellWord Y (NN) R' X E H)
          (cellWord Y (NN) R' X E H) w).2)))) p.2)

set_option hygiene false in
open scoped Rb_3 in
/-- `vJ1 h` abbreviates `(fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)`. -/
scoped notation "vJ1" h:max => (fun t => (hF.image i h t).choose : (Rb).Reg → X.L.K)

set_option hygiene false in
open scoped Matrix Rb_3 in
/-- `YzJ1 h` abbreviates a term built from `Rb`. -/
scoped notation "YzJ1" h:max => ((Rb).rightMul ((Rb).prod z ((Rb).slotAction g *ᵥ vJ1 h))).map X.L.complexEmbedding

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vJ1_YzJ1_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Core

set_option hygiene false in
/-- `Core` abbreviates a term built from `cellChainCore`. -/
scoped notation "Core" => cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Core

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagC_jC

set_option hygiene false in
/-- `EDagC` abbreviates a term built from `cellEDag`. -/
scoped notation "EDagC" => cellEDag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀

set_option hygiene false in
open scoped «Rng» in
/-- `jC` abbreviates `fun a => ((Rng) a).j`. -/
scoped notation "jC" => fun a => ((Rng) a).j

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagC_jC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wab_2

set_option hygiene false in
open scoped «YB» YB_3 in
/-- `Wab` abbreviates `Fine.wordTy (YB) a × Fine.wordTy (YB) b`. -/
scoped notation "Wab" => Fine.wordTy (YB) a × Fine.wordTy (YB) b

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wab_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rw

set_option hygiene false in
open scoped «AlphY» in
/-- `rw` abbreviates `(AlphY).rword`. -/
scoped notation "rw" => (AlphY).rword

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.h₀c

set_option hygiene false in
/-- `h₀c` abbreviates `Fine.frameAct_finite O.res hV hp _ _ _`. -/
scoped notation "h₀c" => Fine.frameAct_finite O.res hV hp _ _ _

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.h₀c

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦL

set_option hygiene false in
/-- `ΦL` abbreviates a term built from `cellPDDΦL`. -/
scoped notation "ΦL" => cellPDDΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦL

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦR

set_option hygiene false in
/-- `ΦR` abbreviates a term built from `cellPDDΦR`. -/
scoped notation "ΦR" => cellPDDΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ΦR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_2

set_option hygiene false in
open scoped «Ab» «Eb» «KW» «Ob» «PW» Rb_2 «UL₀» «X₀» «c₀b» lawsb_2 «p₀» «s₀b» in
/-- `CuI` abbreviates a term built from `cellWireCell`. -/
scoped notation "CuI" => cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CuI_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBb

set_option hygiene false in
open scoped «cw» lawsb_3 in
/-- `PBb` abbreviates a term built from `RecordDatum.OPairing.block`. -/
scoped notation "PBb" => RecordDatum.OPairing.block
  (RecordDatum.OPairing.ofLetter (lawsb) (snake_bend N R' X E snake) (cw true))
  (RecordDatum.OPairing.dualLetter (lawsb) (snake_bend N R' X E snake) (cw true) rfl)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PBb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PTE

set_option hygiene false in
/-- `PTE` abbreviates a term built from `pairTupEquivAt`. -/
scoped notation "PTE" => pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
  Y.lastSlotR_spec)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PTE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NpR

set_option hygiene false in
open scoped «LcR» in
/-- `NpR` abbreviates `cellPlacement Y (cellCodes Y (LcR)) L`. -/
scoped notation "NpR" => cellPlacement Y (cellCodes Y (LcR)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NpR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eH_2

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `eH` abbreviates `cellHostE Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "eH" => cellHostE Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.eH_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH_3

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `mH` abbreviates `cellHostMul Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "mH" => cellHostMul Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.mH_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uH_2

set_option hygiene false in
open scoped «Eb» «KW» in
/-- `uH` abbreviates `cellHostUnit Y N R' X (Eb) hK hO (KW)`. -/
scoped notation "uH" => cellHostUnit Y N R' X (Eb) hK hO (KW)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uH_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X₀_2

set_option hygiene false in
open scoped «Eb» «KW» «PW» «UL₀» in
/-- `X₀` abbreviates `cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)`. -/
scoped notation "X₀" => cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.X₀_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_3

set_option hygiene false in
open scoped «AlphY» «HostY» in
/-- `W0` abbreviates `wireListWord Y ((AlphY).rword (HostY).obj)`. -/
scoped notation "W0" => wireListWord Y ((AlphY).rword (HostY).obj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.H_pV_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `H` abbreviates `(Y.jRealWord ⊗ Y.jRealWord)`. -/
scoped notation "H" => (Y.jRealWord ⊗ Y.jRealWord)

set_option hygiene false in
/-- `eZ` abbreviates `(zWordCode Y).eOf`. -/
scoped notation "eZ" => (zWordCode Y).eOf

set_option hygiene false in
open scoped «BraidedY» in
/-- `pH` abbreviates `(BraidedY).hostDetector.pass (H)`. -/
scoped notation "pH" => (BraidedY).hostDetector.pass (H)

set_option hygiene false in
open scoped «BraidedY» in
/-- `pV` abbreviates `(BraidedY).hostDetector.pass (cellWv Y)`. -/
scoped notation "pV" => (BraidedY).hostDetector.pass (cellWv Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.H_pV_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ScaleS

set_option hygiene false in
/-- `ScaleS` abbreviates a term built from `hadamardClassScale`. -/
scoped notation "ScaleS" => (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
  chartUnitScale (Fin q) pair.leftSupport)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ScaleS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.evW_lamW_etc

set_option hygiene false in
open scoped «AWY» in
/-- `TW` abbreviates `((AWY).adjoint Y.probeRealW)`. -/
scoped notation "TW" => ((AWY).adjoint Y.probeRealW)

set_option hygiene false in
/-- `evW` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "evW" => (InducedCategory.homMk (cellJVacE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) : Y.probeWord ⟶ Y.probeWord)

set_option hygiene false in
/-- `lamW` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "lamW" => (InducedCategory.homMk (cellLambda Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg'
    Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) :
      Y.probeWord ⟶ Y.probeWord)

set_option hygiene false in
open scoped «BraidedY» in
/-- `pL` abbreviates `(BraidedY).hostDetector.pass Y.probeWord`. -/
scoped notation "pL" => (BraidedY).hostDetector.pass Y.probeWord

set_option hygiene false in
open scoped «AWY» «ιP» in
/-- `tJ` abbreviates `((AWY).adjoint (ιP))`. -/
scoped notation "tJ" => ((AWY).adjoint (ιP))

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «MP» «ιP» in
/-- `cutW` abbreviates a term built from `rawEnd`. -/
scoped notation "cutW" => (rawEnd (MP) ((cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ)) • (Y.cellJCupL ≫ (((evW) ≫ (lamW))
  ⊗ₘ (evW)))) ((tJ) ▷ Y.probeWord ≫ (pL) ≫ (Y.probeWord ◁ (ιP))))

set_option hygiene false in
/-- `cwZ` abbreviates a term built from `cellLastCentreN`. -/
scoped notation "cwZ" => (cellLastCentreN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory in
/-- `vacPassW` abbreviates a term built from `InducedCategory.homMk`. -/
scoped notation "vacPassW" => (InducedCategory.homMk (cellJVacPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg'
  Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) : Y.probeWord ⊗ Y.probeWord ⟶ Y.probeWord ⊗
      Y.probeWord)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.evW_lamW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdS

set_option hygiene false in
open scoped «Wb» «lawsb» in
/-- `rdS` abbreviates `wireSlotReader (Wb) (lawsb)`. -/
scoped notation "rdS" => wireSlotReader (Wb) (lawsb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.rdS

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AY_BY

set_option hygiene false in
open scoped CCY_WdY «LxY» «RY» in
/-- `AY` abbreviates a term built from `RY`. -/
scoped notation "AY" => ((RY).tensorEquiv ((RY).evalTree (listPassive S (LxY)).tree)
  ((RY).wire (Y.sortRealized (CCY) hper).l)).trans (((listPassive S (LxY)).coord (RY)).prodCongr
    (wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word))

set_option hygiene false in
open scoped CCY_WdY «LxY» «RY» in
/-- `BY` abbreviates a term built from `RY`. -/
scoped notation "BY" => ((RY).tensorEquiv ((RY).wire (Y.sortRealized (CCY) hper).l)
  ((RY).evalTree (listPassive S (LxY)).tree)).trans
    ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word).prodCongr
      ((listPassive S (LxY)).coord (RY)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AY_BY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IA

set_option hygiene false in
/-- `IA` abbreviates a term built from `cellIncA`. -/
scoped notation "IA" => cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IA

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IB

set_option hygiene false in
/-- `IB` abbreviates a term built from `cellIncB`. -/
scoped notation "IB" => cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.IB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEDagY_2

set_option hygiene false in
open scoped FmY_2 in
/-- `FEDagY` abbreviates a term built from `ReadWords.dagger`. -/
scoped macro "FEDagY" : term => `(ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res
  Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite) ((FmY).toShores.read))
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEDagY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MuZ

set_option hygiene false in
open scoped «HostY» Mul₀Y_2 in
/-- `MuZ` abbreviates `(HostY).centreMul₀ (Mul₀Y)`. -/
scoped notation "MuZ" => (HostY).centreMul₀ (Mul₀Y)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.MuZ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsiY

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «AWY» «HostY» «MuZ» Unit₀Y_2 in
/-- `PsiY` abbreviates a term built from `α_`. -/
scoped notation "PsiY" => (α_ (HostY).obj (HostY).obj (cellWv Y)).inv ≫
  ((AWY).adjoint ((Unit₀Y) ≫ (AWY).adjoint (MuZ)) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PsiY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dzY

set_option hygiene false in
open scoped CategoryTheory «AWY» «MuZ» Unit₀Y_2 in
/-- `dzY` abbreviates `(AWY).adjoint ((Unit₀Y) ≫ (AWY).adjoint (MuZ))`. -/
scoped notation "dzY" => (AWY).adjoint ((Unit₀Y) ≫ (AWY).adjoint (MuZ))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dzY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtX

set_option hygiene false in
/-- `ExtX` abbreviates a term built from `cellExt`. -/
scoped notation "ExtX" => cellExt X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsX

set_option hygiene false in
/-- `LiftsX` abbreviates a term built from `cellVacLift`. -/
scoped notation "LiftsX" => cellVacLift X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LiftsX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealX

set_option hygiene false in
/-- `URealX` abbreviates a term built from `cellUnitReal`. -/
scoped notation "URealX" => cellUnitReal X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.URealX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixX

set_option hygiene false in
/-- `FixX` abbreviates a term built from `cellLastLift_fix`. -/
scoped notation "FixX" => cellLastLift_fix X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FixX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutX

set_option hygiene false in
/-- `HutX` abbreviates a term built from `cellHut`. -/
scoped notation "HutX" => cellHut X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.lastSlotL
  X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HutX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacX

set_option hygiene false in
/-- `VacX` abbreviates a term built from `cellLastVacuum`. -/
scoped notation "VacX" => cellLastVacuum X.M X.xfer X.O (corner_one X.O.res) (one_mem_refAlg' X.O.res)
  (cpass_whole X.O.res X.M.DL) (cpass_whole X.O.res X.M.AR) (cpass_whole X.O.res X.M.L1)
  (cpass_whole X.O.res X.M.Lv) (cpass_whole X.O.res X.M.AL) (cpass_whole X.O.res X.M.R1)
  (cpass_whole X.O.res X.M.Rv) (cpass_whole X.O.res X.M.DR) X.positive X.conj X.keep X.roots X.d
  X.lastSlotL X.lastSlotL_spec X.lastSlotR X.lastSlotR_spec X.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.VacX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostX

set_option hygiene false in
open scoped «ExtX» «FixX» «HutX» «LiftsX» «URealX» «VacX» in
/-- `HostX` abbreviates a term built from `Detectors.Alpha.liftHost`. -/
scoped notation "HostX" => Detectors.Alpha.liftHost (D := ExtX) (S := (ExtX).side) (side := id)
  (fun k => ((URealX) k).toReal) (fun k => ((URealX) k).retract) (LiftsX) (fun k => ((URealX) k).unit_retract) (FixX)
  (HutX) X.vacLaw (VacX) X.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HostX

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LCX_2

set_option hygiene false in
open scoped «ExtX» «FixX» «HutX» «LiftsX» «URealX» «VacX» in
/-- `LCX` abbreviates a term built from `Detectors.Alpha.LiftCentres`. -/
scoped notation "LCX" => Detectors.Alpha.LiftCentres (D := ExtX) (S := (ExtX).side) (side := id)
  (fun k => ((URealX) k).toReal) (fun k => ((URealX) k).retract) (LiftsX) (fun k => ((URealX) k).unit_retract) (FixX)
  (HutX) X.vacLaw (VacX) X.symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LCX_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GH

set_option hygiene false in
/-- `GH` abbreviates a term built from `cellGradeHost`. -/
scoped notation "GH" => cellGradeHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vW

set_option hygiene false in
open scoped «Rb» «baseW» «dW» in
/-- `vW a` abbreviates a term built from `RecordDatum.fusedX`. -/
scoped notation "vW" a:max => [RecordDatum.fusedX (Rb) dW (B.Fl.side dW (base := baseW) a),
  RecordDatum.fusedY (Rb) dW (B.Fl.side dW (base := baseW) a)]

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.vW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

set_option hygiene false in
open scoped «EbR» in
/-- `Eb` abbreviates `EbR`. -/
scoped notation "Eb" => EbR

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR_NR_etc

set_option hygiene false in
/-- `LcR` abbreviates `Y.ownLeftD hper Hg Hz comp kc Dd`. -/
scoped notation "LcR" => Y.ownLeftD hper Hg Hz comp kc Dd

set_option hygiene false in
/-- `NR` abbreviates `openedNewCodes (cellCodes Y (LcR)) L`. -/
scoped notation "NR" => openedNewCodes (cellCodes Y (LcR)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR_NR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

set_option hygiene false in
open scoped LcR_NR_etc «NR» in
/-- `NY` abbreviates `NR`. -/
scoped notation "NY" => NR

set_option hygiene false in
open scoped «EbR» in
/-- `Rn` abbreviates `X.adjoinWireDatum (EbR) false`. -/
scoped notation "Rn" => X.adjoinWireDatum (EbR) false

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR_NR_etc

set_option hygiene false in
/-- `NpR` abbreviates `cellPlacement Y (cellCodes Y (LcR)) L`. -/
scoped notation "NpR" => cellPlacement Y (cellCodes Y (LcR)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LcR_NR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

set_option hygiene false in
open scoped «EbR» LcR_NR_etc «NpR» in
/-- `WFPB` abbreviates a term built from `NpR`. -/
scoped notation "WFPB" => (NpR).bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X (EbR) false

set_option hygiene false in
open scoped «EbR» LcR_NR_etc «NR» in
/-- `cwd` abbreviates `cellWord Y (NR) R' X (EbR)`. -/
scoped notation "cwd" => cellWord Y (NR) R' X (EbR)

set_option hygiene false in
open scoped «EbR» LcR_NR_etc «NR» in
/-- `cwe` abbreviates `cellWordEquiv Y (NR) R' X (EbR)`. -/
scoped notation "cwe" => cellWordEquiv Y (NR) R' X (EbR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NY_Rn_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_Sw_etc

set_option hygiene false in
open scoped «scR» in
/-- `Sw` abbreviates `fun t => (scR t).U`. -/
scoped notation "Sw" => fun t => (scR t).U

set_option hygiene false in
open scoped «CBaseY» NY_Rn_etc «YB» «scR» in
/-- `TAY` abbreviates a term built from `Fine.wordTy`. -/
scoped notation "TAY" => Fine.wordTy (YB) (FrameChain.newCellWord S.outer (NY).G (NY).mixed Cd
  (fun t => (CBaseY) (scR t).U))

set_option hygiene false in
open scoped «LcR» in
/-- `emb` abbreviates `fun t => (cellCodes Y (LcR) t).emb`. -/
scoped notation "emb" => fun t => (cellCodes Y (LcR) t).emb

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TAY_Sw_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.fw

set_option hygiene false in
/-- `fw` abbreviates `RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)`. -/
scoped notation "fw" => RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.fw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRngY_2

set_option hygiene false in
/-- `FRngY` abbreviates a term built from `famRangeM`. -/
scoped macro "FRngY" : term => `(famRangeM Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FRngY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBWY_2

set_option hygiene false in
open scoped FRngY_2 in
/-- `FBWY` abbreviates a term built from `ReadWords.baseWord`. -/
scoped macro "FBWY" : term => `(ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FBWY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWAY_2

set_option hygiene false in
open scoped FExtY_2 FRngY_2 YB_2 in
/-- `FWAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped macro "FWAY" : term =>
  `(wireAppendEquiv (FExtY) (YB) (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FWAY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO

set_option hygiene false in
/-- `NO` abbreviates `openedNewCodes Dt L`. -/
scoped notation "NO" => openedNewCodes Dt L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_dW_etc

set_option hygiene false in
open scoped «NO» in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (NO).G (NO).mixed Cd Y.O R'

set_option hygiene false in
open scoped «NO» in
/-- `Ob` abbreviates `bentCellOrbit Y (NO) R' X E`. -/
scoped notation "Ob" => bentCellOrbit Y (NO) R' X E

set_option hygiene false in
open scoped Rb_3 in
/-- `dW` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "dW" => (RecordDatum.wireDual (R := X.fusedDatum E) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_dW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κc_2

set_option hygiene false in
open scoped «lawsb» in
/-- `κc` abbreviates a term built from `Chains.unitLeft`. -/
scoped notation "κc" => Chains.unitLeft (RecordDatum.wordCentral (lawsb) (B.cornerInc_letterCentral hc).1)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.κc_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.emb

set_option hygiene false in
open scoped LcR_NR_etc in
/-- `emb` abbreviates `fun t => (cellCodes Y (LcR) t).emb`. -/
scoped notation "emb" => fun t => (cellCodes Y (LcR) t).emb

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.emb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Host

set_option hygiene false in
/-- `Host` abbreviates a term built from `cellLastHost`. -/
scoped notation "Host" => cellLastHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw vacLaw hVe hpe hVz symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Host

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Centre

set_option hygiene false in
/-- `Centre` abbreviates a term built from `cellLastCentre`. -/
scoped notation "Centre" => cellLastCentre M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw hVe hpe hVz symm

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Centre

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FUnitY_2

set_option hygiene false in
/-- `FUnitY` abbreviates a term built from `Y.M.cellFineUnit`. -/
scoped notation "FUnitY" => Y.M.cellFineUnit Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FUnitY_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FYw_2

set_option hygiene false in
open scoped «YB» in
/-- `FYw[ U ]` abbreviates `Fine.wordTy (YB) (copyBase Y U)`. -/
scoped notation "FYw[" U "]" => Fine.wordTy (YB) (copyBase Y U)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FYw_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.fullc

set_option hygiene false in
open scoped Bc_2 «Pc» «passc» in
/-- `fullc` abbreviates `Fine.frameAct O.res hV hp (Pc) (passc) (Bc)`. -/
scoped notation "fullc" => Fine.frameAct O.res hV hp (Pc) (passc) (Bc)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.fullc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BDY

set_option hygiene false in
/-- `BDY` abbreviates a term built from `baseFrameData`. -/
scoped notation "BDY" => baseFrameData (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
  (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) Y.xfer C Y.positive Y.conj Y.keep Y.roots

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BDY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pck_2

set_option hygiene false in
open scoped CategoryTheory «Rb» «dW» «lawsb» «rdW» in
/-- `Pck a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "Pck" a:max => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Pck_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO_2

set_option hygiene false in
/-- `NO` abbreviates `openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L`. -/
scoped notation "NO" => openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snb

set_option hygiene false in
open scoped NO_2 in
/-- `snb` abbreviates `snake_bend (NO) R' X E (X.adjoinWireDatum_snake R' E)`. -/
scoped notation "snb" => snake_bend (NO) R' X E (X.adjoinWireDatum_snake R' E)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.snb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UGY

set_option hygiene false in
/-- `UGY p` abbreviates a term built from `cellProbeUnit_gram`. -/
scoped notation "UGY" p:max => cellProbeUnit_gram Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw p

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UGY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SXH_eH

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory «HRY» in
/-- `SXH` abbreviates a term built from `HRY`. -/
scoped notation "SXH" => ((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)

set_option hygiene false in
open scoped WH_UH_etc in
/-- `eH` abbreviates `cellHostE Y N R' X E hK hO (WH)`. -/
scoped notation "eH" => cellHostE Y N R' X E hK hO (WH)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SXH_eH

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hS'a

set_option hygiene false in
open scoped «EActY» WH_UH_etc in
/-- `hS'a` abbreviates a term built from `EActY`. -/
scoped notation "hS'a" => (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
  ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
    (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hS'a

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFP_2

set_option hygiene false in
open scoped «Eb» in
/-- `WFP` abbreviates a term built from `Np.familyRanges`. -/
scoped notation "WFP" => (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).adjoinWireFramePlacement
      (Np.familyRanges_full Y.xfer Y.roots C Y.conj Y.keep) (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep)
      Cd R' X (Eb) false C Y.positive

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WFP_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_3

set_option hygiene false in
open scoped «Eb» in
/-- `hW` abbreviates `cellHostWord Y N R' X (Eb) U`. -/
scoped notation "hW" => cellHostWord Y N R' X (Eb) U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hW_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RdB

set_option hygiene false in
open scoped «Pc» «passc» in
/-- `RdB` abbreviates `Words.real (Fine.letterRead O.res hV hp (Pc) (passc))`. -/
scoped notation "RdB" => Words.real (Fine.letterRead O.res hV hp (Pc) (passc))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RdB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW_baseW

set_option hygiene false in
open scoped «Ib» Ib_2 «Rb» Rb_4 in
/-- `baseW` abbreviates a term built from `RecordDatum.wemb`. -/
scoped notation "baseW" => (RecordDatum.wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
open scoped «Eb» «Rb» Rb_4 in
/-- `wW` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wW" => (RecordDatum.wire (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW_baseW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_4

set_option hygiene false in
open scoped «Rb» Rb_4 «wW» wW_baseW in
/-- `dW` abbreviates `((Rb).dual wW : Fin (Rb).letters)`. -/
scoped notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QvK

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» «PbS» Rb_2 «cw» dW_3 in
/-- `QvK` abbreviates a term built from `h'`. -/
scoped notation "QvK" => fun (h' : K.codeR.H) (s : oneSlotPt S) =>
  PbS s * RecordDatum.colExt [dW] (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      K.rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h')

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QvK

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_5

set_option hygiene false in
open scoped «ExtY» FixY_2 HutY_2 LiftsY_2 URealY_2 in
/-- `StrandY` abbreviates a term built from `Detectors.Alpha.liftStrand`. -/
scoped notation "StrandY" => Detectors.Alpha.liftStrand (D := ExtY) (S := (ExtY).side) (side := id)
  (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
  (FixY) (HutY) Y.vacLaw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.StrandY_5

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsJ

set_option hygiene false in
/-- `lawsJ` abbreviates a term built from `RecordDatum.adjoinWire_laws`. -/
scoped notation "lawsJ" => RecordDatum.adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
  (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
    (X.fusedWire_lawsSys E.srt E.rs E.readerL false))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsJ

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_4

set_option hygiene false in
/-- `YB` abbreviates `baseY _ (shoreFine M xfer (rightFine M xfer))`. -/
scoped notation "YB" => baseY _ (shoreFine M xfer (rightFine M xfer))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW_3

set_option hygiene false in
open scoped «EDagC» «LObj» in
/-- `AW` abbreviates `Detectors.Alpha.AWords.dagger (EDagC) (LObj)`. -/
scoped notation "AW" => Detectors.Alpha.AWords.dagger (EDagC) (LObj)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AW_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.csd

set_option hygiene false in
open scoped «Rb» «dW» in
/-- `csd` abbreviates a term built from `Equiv.cast`. -/
scoped notation "csd" => Equiv.cast (congrArg (fun b => WordIdx (Rb).letterDim
  [RecordDatum.fusedX (Rb) dW b, RecordDatum.fusedY (Rb) dW b]) hs)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.csd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK_MLk_etc

set_option hygiene false in
open scoped «rdW» in
/-- `tyK` abbreviates a term built from `B.Cw.vacua.cornerTy`. -/
scoped notation "tyK" => B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc)

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» in
/-- `MLk a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MLk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyK a).1 (tyK a).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
open scoped «baseW» «dW» «lawsb» in
/-- `MRk a` abbreviates a term built from `RecordDatum.wordRd`. -/
scoped notation "MRk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyK a).1 (tyK a).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.tyK_MLk_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.p₀_NatW

set_option hygiene false in
open scoped «KW» «PW» in
/-- `p₀` abbreviates `cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL`. -/
scoped notation "p₀" => cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL

set_option hygiene false in
open scoped «HostY» «KW» «RLaws» in
/-- `NatW f` abbreviates a term built from `RecordDatum.CabNat`. -/
scoped notation "NatW " f:max => RecordDatum.CabNat (laws := RLaws)
    (h := (⟨cellHostWord Y N R' X E (HostY).obj⟩ : RecordDatum.WordCat (RLaws)))
    (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO (KW))) (fun d => RecordDatum.wordRd (RLaws) ((p₀) d))
    (RecordDatum.wordRd (RLaws) f)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.p₀_NatW

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jL_2

set_option hygiene false in
/-- `jL` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "jL" => BimCat.cutι (M.leftSide.pos O hV (M.outerFamily.slotAt O.sort true r₀))
  (M.leftSide.pos_central O hV (M.outerFamily.slotAt O.sort true r₀)) (carrierData O.res M.L1 hV hp pL1).letter
  (M.leftSide.pos_idem O hV (M.outerFamily.slotAt O.sort true r₀))
  (M.leftSide.pos_star O hV (M.outerFamily.slotAt O.sort true r₀))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jL_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jRw

set_option hygiene false in
open scoped CategoryTheory in
/-- `jRw` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "jRw" => BimCat.cutι (M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false l₀))
  (M.rightSide.pos_central O hV (M.outerFamily.slotAt O.sort false l₀)) (carrierData O.res M.R1 hV hp pR1).letter
  (M.rightSide.pos_idem O hV (M.outerFamily.slotAt O.sort false l₀))
  (M.rightSide.pos_star O hV (M.outerFamily.slotAt O.sort false l₀)) ≫ M.toPair.srcWire O hV hp pR1 pL1

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.jRw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RMc

set_option hygiene false in
open scoped «Rb» in
/-- `RMc m` abbreviates a term built from `typed`. -/
scoped notation "RMc" m:max => typed% (Matrix (Rb).Reg (Rb).Reg ℂ) (rightMulM R'.toSlotFrame.mul m)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RMc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_BW_etc

set_option hygiene false in
open scoped «Eb» «Rb» in
/-- `dW` abbreviates a term built from `Rb`. -/
scoped notation "dW" => ((Rb).dual (RecordDatum.wire (R := X.fusedDatum (Eb))) : Fin (Rb).letters)

set_option hygiene false in
open scoped «Rb» «lawsb» in
/-- `BW` abbreviates a term built from `dW`. -/
scoped notation "BW" => (⟨[dW, (Rb).dual dW, dW, (Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))

set_option hygiene false in
/-- `HI v` abbreviates a term built from `RecordDatum.RecordVacua.hostBlocksIso`. -/
scoped notation "HI" v:max => RecordDatum.RecordVacua.hostBlocksIso (X := B.Cw.vacua) v B.hH

set_option hygiene false in
open scoped «lawsb» in
/-- `TL v` abbreviates a term built from `Chains.tensorAct`. -/
scoped notation "TL" v:max => Chains.tensorAct
  (Chains.turnLeftAct (wordRd (lawsb) (B.bp.passD v true)) (wordRd (lawsb) (B.bp.actD v true)))
  (Chains.turnLeftAct (wordRd (lawsb) (B.bp.passD v false)) (wordRd (lawsb) (B.bp.actD v false)))

set_option hygiene false in
open scoped «lawsb» in
/-- `TR v` abbreviates a term built from `Chains.tensorActR`. -/
scoped notation "TR" v:max => Chains.tensorActR
  (Chains.turnRightAct (wordRd (lawsb) (oadj (lawsb) (B.bp.passDv v true))) (wordRd (lawsb) (B.bp.actDv v true)))
  (Chains.turnRightAct (wordRd (lawsb) (oadj (lawsb) (B.bp.passDv v false))) (wordRd (lawsb) (B.bp.actDv v false)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_BW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JB

set_option hygiene false in
/-- `JB` abbreviates a term built from `jointBase_cellOpenedAct`. -/
scoped notation "JB" => jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  (C := C) (finite := finite)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.JB

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Dat

set_option hygiene false in
/-- `Dat` abbreviates a term built from `cellData`. -/
scoped notation "Dat" => cellData M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Dat

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lU

set_option hygiene false in
open scoped «AlphY» in
/-- `lU` abbreviates `(AlphY).rword U`. -/
scoped notation "lU" => (AlphY).rword U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lb

set_option hygiene false in
open scoped «AlphY» in
/-- `lb` abbreviates `(AlphY).rword (wireLetterWord Y b)`. -/
scoped notation "lb" => (AlphY).rword (wireLetterWord Y b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_3

set_option hygiene false in
open scoped «YB» «lb» in
/-- `Wb` abbreviates `Fine.wordTy (YB) (wireBase Y (lb))`. -/
scoped notation "Wb" => Fine.wordTy (YB) (wireBase Y (lb))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WU

set_option hygiene false in
open scoped «YB» «lU» in
/-- `WU` abbreviates `Fine.wordTy (YB) (wireBase Y (lU))`. -/
scoped notation "WU" => Fine.wordTy (YB) (wireBase Y (lU))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WU

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_4

set_option hygiene false in
open scoped «YB» in
/-- `W0` abbreviates `Fine.wordTy (YB) (wireBase Y [])`. -/
scoped notation "W0" => Fine.wordTy (YB) (wireBase Y [])

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.W0_4

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cutV

set_option hygiene false in
/-- `cutV p` abbreviates `passageBlock (cellPairPassMat Y (cellWv Y)) t₀ p`. -/
scoped notation "cutV" p:max => passageBlock (cellPairPassMat Y (cellWv Y)) t₀ p

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cutV

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Tc

set_option hygiene false in
/-- `Tc` abbreviates `Fine.conjTurn U U' Cap Cup`. -/
scoped notation "Tc" => Fine.conjTurn U U' Cap Cup

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Tc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BTw_BWd_etc

set_option hygiene false in
open scoped «PcY» «passcY» in
/-- `BTw` abbreviates a term built from `baseWordTwist`. -/
scoped notation "BTw" => baseWordTwist Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.h_vv g (PcY) (passcY)

set_option hygiene false in
open scoped «RngY» in
/-- `BWd` abbreviates a term built from `ReadWords.baseWord`. -/
scoped notation "BWd" => ReadWords.baseWord (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)

set_option hygiene false in
/-- `ERY` abbreviates a term built from `ReadWords.extRead`. -/
scoped notation "ERY" => ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.BTw_BWd_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLC_WTw

set_option hygiene false in
/-- `uLC` abbreviates `Y.cellLetterTwist g`. -/
scoped notation "uLC" => Y.cellLetterTwist g

set_option hygiene false in
open scoped ExtCY_2 in
/-- `WTw` abbreviates `BimCat.wordTwist (ExtCY) (ExtCY) (uLC)`. -/
scoped notation "WTw" => BimCat.wordTwist (ExtCY) (ExtCY) (uLC)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.uLC_WTw

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosE

set_option hygiene false in
/-- `PosE` abbreviates a term built from `cellPosE`. -/
scoped notation "PosE" => cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PosE

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY_3

set_option hygiene false in
open scoped «ExtCY» RngY_2 YB_2 in
/-- `WAY` abbreviates a term built from `wireAppendEquiv`. -/
scoped macro "WAY" : term =>
  `(wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_cwe_etc

set_option hygiene false in
open scoped NY_2 in
/-- `Cfc` abbreviates `FrameChain.frameChainOf S.outer (NY).G (NY).mixed Cd Y.O R'`. -/
scoped notation "Cfc" => FrameChain.frameChainOf S.outer (NY).G (NY).mixed Cd Y.O R'

set_option hygiene false in
open scoped «Eb» NY_2 in
/-- `cwd` abbreviates `cellWord Y (NY) R' X (Eb)`. -/
scoped notation "cwd" => cellWord Y (NY) R' X (Eb)

set_option hygiene false in
open scoped «Eb» NY_2 in
/-- `cwe` abbreviates `cellWordEquiv Y (NY) R' X (Eb)`. -/
scoped notation "cwe" => cellWordEquiv Y (NY) R' X (Eb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc_cwe_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_5

set_option hygiene false in
open scoped «BraidedY» «Eb» NY_2 in
/-- `hWY` abbreviates `cellHostWord Y (NY) R' X (Eb) (BraidedY).hostDetector.obj`. -/
scoped notation "hWY" => cellHostWord Y (NY) R' X (Eb) (BraidedY).hostDetector.obj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.hWY_5

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XY_DtY

set_option hygiene false in
/-- `DtY` abbreviates `cellCodes Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp))`. -/
scoped notation "DtY" => cellCodes Y (Y.sortsLeft hper (Y.cellSorts Hg Hz comp))

set_option hygiene false in
/-- `XY` abbreviates `Y.sortsRealized hper (Y.cellSorts Hg Hz comp)`. -/
scoped notation "XY" => Y.sortsRealized hper (Y.cellSorts Hg Hz comp)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.XY_DtY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KG_PG

set_option hygiene false in
/-- `KG` abbreviates `Y.gradeWordCode`. -/
scoped notation "KG" => Y.gradeWordCode

set_option hygiene false in
/-- `PG` abbreviates `Y.gradeLetterPasses`. -/
scoped notation "PG" => Y.gradeLetterPasses

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.KG_PG

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NC

set_option hygiene false in
/-- `NC` abbreviates `openedNewCodes (cellCodes Y Lc) L`. -/
scoped notation "NC" => openedNewCodes (cellCodes Y Lc) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NC

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CwY

set_option hygiene false in
/-- `CwY` abbreviates a term built from `cellWireCell`. -/
scoped notation "CwY" => cellWireCell Y N R' X E hK hO K hNe hNm hNu O A pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup
    hp hX hcd hQs
    z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CwY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₁n

set_option hygiene false in
open scoped «RLaws» «cw» in
/-- `O₁n` abbreviates `RecordDatum.OPairing.ofLetter (RLaws) snake (cw true)`. -/
scoped notation "O₁n" => RecordDatum.OPairing.ofLetter (RLaws) snake (cw true)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₁n

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₁b_O₂b

set_option hygiene false in
open scoped «cw» lawsb_3 in
/-- `O₁b` abbreviates a term built from `RecordDatum.OPairing.ofLetter`. -/
scoped notation "O₁b" => RecordDatum.OPairing.ofLetter (lawsb) (snake_bend N R' X E snake) (cw true)

set_option hygiene false in
open scoped «cw» lawsb_3 in
/-- `O₂b` abbreviates a term built from `RecordDatum.OPairing.dualLetter`. -/
scoped notation "O₂b" => RecordDatum.OPairing.dualLetter (lawsb) (snake_bend N R' X E snake) (cw true) rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.O₁b_O₂b

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HU_Qv

set_option hygiene false in
open scoped CuI_PhiV Rb_2 dW_3 in
/-- `HU` abbreviates a term built from `WordIdx`. -/
scoped notation "HU" => WordIdx (Rb).letterDim ((CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)))

set_option hygiene false in
open scoped «AlphY» «Eb» «HostY» «PbS» Rb_2 «cw» dW_3 in
/-- `Qv` abbreviates a term built from `h'`. -/
scoped notation "Qv" => fun (h' : (zWordCode Y).codeR.H) (s : oneSlotPt S) =>
  HMul.hMul (α := Matrix (WordIdx (Rb).letterDim [dW]) (HU) ℂ)
    (β := Matrix (HU) (WordIdx (Rb).letterDim [dW]) ℂ)
    (γ := Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (PbS s) (RecordDatum.colExt ([dW] : List (Fin (Rb).letters)) (Matrix.of fun
    (z : WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
    (_ : WordIdx (Rb).letterDim []) =>
      (zWordCode Y).rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X (Eb) ((AlphY).rword (HostY).obj) z) h'))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.HU_Qv

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW_dW_etc

set_option hygiene false in
open scoped «Ib» Rb_2 in
/-- `baseW` abbreviates a term built from `RecordDatum.wemb`. -/
scoped notation "baseW" => (RecordDatum.wemb ∘ (Ib).datum.smBase : Fin (Ib).datum.slotMatePieces → Fin (Rb).letters)

set_option hygiene false in
open scoped «Eb» Rb_2 in
/-- `wW` abbreviates a term built from `RecordDatum.wire`. -/
scoped notation "wW" => (RecordDatum.wire (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

set_option hygiene false in
open scoped Rb_2 in
/-- `dW` abbreviates `((Rb).dual wW : Fin (Rb).letters)`. -/
scoped notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.wW_dW_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_hWb

set_option hygiene false in
open scoped «Eb» in
/-- `Wb` abbreviates a term built from `RecordDatum.WireLetters.toBend`. -/
scoped notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL s)

set_option hygiene false in
open scoped «Eb» in
/-- `hWb` abbreviates a term built from `RecordDatum.WireLetters.Laws.toBend`. -/
scoped notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs (Eb).readerL)
  (X.fusedWire_lawsSys (Eb).srt (Eb).rs (Eb).readerL s)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wb_hWb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fb

set_option hygiene false in
open scoped «Eb» in
/-- `Fb` abbreviates a term built from `X.fusedSys`. -/
scoped notation "Fb" => (X.fusedSys (Eb).srt (Eb).rs (Eb).readerL).bendDatum (X.fused_dual_dualSys (Eb).srt (Eb).rs
    (Eb).readerL)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Fb

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsg_2

set_option hygiene false in
open scoped «Ib» Wb_hWb in
/-- `lawsg` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsg" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.lawsg_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD_2

set_option hygiene false in
open scoped TAY_4 in
/-- `AD` abbreviates a term built from `a`. -/
scoped notation "AD" => ({a // ¬ Cd.RankZero a} → S.outer.X false × S.outer.X true) × (TAY)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AD_2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPM

set_option hygiene false in
/-- `CPM` abbreviates a term built from `cellPresMat`. -/
scoped notation "CPM" => cellPresMat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPM

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO_3

set_option hygiene false in
/-- `NO` abbreviates `openedNewCodes (cellCodes cell Lc) L`. -/
scoped notation "NO" => openedNewCodes (cellCodes cell Lc) L

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.NO_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TSY

set_option hygiene false in
/-- `TSY` abbreviates a term built from `cellVacSupport`. -/
scoped notation "TSY" => ((cellVacSupport Y.M true : ℂ) * (cellVacSupport Y.M false : ℂ))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.TSY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPadT

set_option hygiene false in
open scoped «SPad» in
/-- `SPadT` abbreviates `PaddingPresentations.tensor (SPad b) (SPad b)`. -/
scoped notation "SPadT" => PaddingPresentations.tensor (SPad b) (SPad b)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SPadT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RP

set_option hygiene false in
/-- `RP` abbreviates a term built from `cellGradeReadPts`. -/
scoped notation "RP" => cellGradeReadPts M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RP

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EI

set_option hygiene false in
/-- `EI` abbreviates a term built from `cellGradeIdem`. -/
scoped notation "EI" => cellGradeIdem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw d

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EI

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SIL_SIR_etc

set_option hygiene false in
/-- `PadI` abbreviates a term built from `BimCat.cutPairIncl`. -/
scoped notation "PadI" => BimCat.cutPairIncl (M.cellPos O hV c) (M.cellPos_central O hV c)
  (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)

set_option hygiene false in
/-- `SIL` abbreviates a term built from `hb.leftSideInputs`. -/
scoped notation "SIL" => hb.leftSideInputs hw (M.outerFamily.slotAt O.sort true c.2)
  (M.outerFamily.sort_slotAt true c.2) posi

set_option hygiene false in
/-- `SIR` abbreviates a term built from `hb.rightSideInputs`. -/
scoped notation "SIR" => hb.rightSideInputs hw (M.outerFamily.slotAt O.sort false c.1)
  (M.outerFamily.sort_slotAt false c.1) posi'

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.SIL_SIR_etc

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob_3

set_option hygiene false in
open scoped NO_2 in
/-- `Ob` abbreviates `bentCellOrbit Y (NO) R' X E`. -/
scoped notation "Ob" => bentCellOrbit Y (NO) R' X E

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Ob_3

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_5

set_option hygiene false in
open scoped «Rb» Rb_4 wW_baseW in
/-- `dW` abbreviates `((Rb).dual wW : Fin (Rb).letters)`. -/
scoped notation "dW" => ((Rb).dual wW : Fin (Rb).letters)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.dW_5

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_lawsb

set_option hygiene false in
open scoped «Ib» Wb_hWb in
/-- `Rb` abbreviates `(Ib).datum.adjoinWire (Wb)`. -/
scoped notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
open scoped «Ib» Wb_hWb in
/-- `lawsb` abbreviates `RecordDatum.adjoinWire_laws (Ib).laws (hWb)`. -/
scoped notation "lawsb" => RecordDatum.adjoinWire_laws (Ib).laws (hWb)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rb_lawsb
