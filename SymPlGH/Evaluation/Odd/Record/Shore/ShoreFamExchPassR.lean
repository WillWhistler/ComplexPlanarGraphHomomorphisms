module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSiteR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchCompare
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The witnesses at the second position of the passages of a probe through a lift (Section 44)

Lemma 15.16 (the passage of the full `P` through `Y` exists, and that of `Y` through `P`
exists and is natural for the structure of `P`), Lemma 13.27: at the cell of the family, for the
probe of the mirror shore at `l₀` read in its realization word and the lift `y` of a mirror shore at a slot `l'`
before the
cell read at the second position (`famExchSite_hYR`), the two passages of the probe through the range of `y`
(through the realized `y`, and the inverse of the passage of `y` through the realized probe) have witnesses at the
second position (`ExchPass`): the same passages for the lift `x` at `l₀`, and the supported relative passages built
from the slot conjugates of the range projection and of the passage of `x`, read through the realization words.

* `fam_exch_probe_word_r`, `famExchPT_actualR`: the passage of the probe through a word in the wire is range-actual for the
  range letter of the realization of the probe (`RangeActual.swapLeft`), here read in the base word of the realization
  word of the lifts (`baseReadPassage`, `RangeActual.baseRead`);
* `famExchLift_toCellR`, `famExchLift_ofCellR`, `fam_exch_lift_word_r`, `famExchTU_actualR`: the passage of the lift at
  `l₀` through a word in the wire is range-actual for the range letter of its realization, here read in the base word
  of the realization word of the probe;
* `fam_exch_restrict_r`, `fam_exch_support_r`, `fam_exch_inverse_r` with `famExchRestrict_unitaryR`, `famExchRestrict_mulR`,
  `famExchRestrict_unitR`, `famExchInverse_unitaryR`, `famExchInverse_mulR`, `famExchInverse_unitR`: for a carrier in a
  generic position, the passages read through the range of an isometry into a word are the restrictions of the
  passages through the word (`restrict_baseRead`), with their unitarity and their product and unit relations;
* `famExchLetterR`: the passage of a lift through the probe in the lift detectors is the restriction of its passage
  through the realization word of the probe (`rLetters`);
* `famExchPass₁R`: **the witness of the passage of the probe through the realized `y`** (`exchR₁`,
  `exchR₁_related_cell`, `exchR₁_reads`);
* `famExchSite_hBYR`: **the slot conjugate of the passage of `x` through the realization word of the probe is the
  supported passage of `y`** (`LiftTwist.wordPassage_twist`, `exchCross_comm`);
* `famExchPass₂R`: **the witness of the inverse of the passage of `y` through the realized probe** (`exchR₂`,
  `exchR₂_related_cell`, `exchR₂_reads`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (g : SlotPerm (S.outer.slotCount O.sort))

without_info_trees
local notation "Fm" => (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

without_info_trees
local notation "Act" => (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => (SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read))

without_info_trees
set_option hygiene false in
local notation "EDag" => (ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))

without_info_trees
open scoped Notation.FReal

without_info_trees
open scoped Notation.Real_2

without_info_trees
open scoped Notation.Ru

without_info_trees
open scoped Notation.URet_2

without_info_trees
set_option hygiene false in
local notation "Lifts" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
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

without_info_trees
set_option hygiene false in
local notation "Lincl" => (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts))

without_info_trees
open scoped Notation.Fix

without_info_trees
open scoped Notation.Hut

without_info_trees
set_option hygiene false in
local notation "Fam" => (Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
  (Fix) (Hut))

without_info_trees
open scoped Notation.PR

without_info_trees
open scoped Notation.rL

without_info_trees
open scoped Notation.rW

without_info_trees
open scoped Notation.uL

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped RNatCell.Notation.RdB

without_info_trees
open scoped RNatCell.Notation.bwt

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.UW

without_info_trees
open scoped Notation.rPR

without_info_trees
set_option hygiene false in
local notation "rCR" => (famCellLiftDataR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw c₀ d)

without_info_trees
set_option hygiene false in
local notation "rUxR" =>
  (⟨((rW) (UW)).base, ((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j,
    famExchProbe_isoR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀,
    famExchProbe_projR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) (.inr l₀)).probe.obj))

without_info_trees
set_option hygiene false in
local notation "rTxR" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) =>
  (⟨((rW) (TW)).base, ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x,
    famExchLift_projR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) x).range))

without_info_trees
open scoped Notation.pjR

without_info_trees
set_option hygiene false in
local notation "hac" => (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "hunitc" =>
  (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).endUnit

/- The probe and the second position are written as constructors at each use (`ExchProbe.ofId`, `ExchSite.mk`), so
that their fields reduce by projection. -/

without_info_trees
set_option hygiene false in
local notation "UR" => (ExchProbe.ofId (hac) (hunitc) (rUxR)
  (famExchProbe_idR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀))

without_info_trees
open scoped Notation.hSc

without_info_trees
open scoped Notation.uP

/-! ### The passage of the probe through the realization word of the lifts -/

/- The projection rule of a lift `y` for the passages of the probe of the mirror shore at `l₀` (Lemma 15.16): the range
projection of the realization of `y` passes the passage of the probe through the realization word `pw (Wᵛ W Wᵛ W) 2`
of the lifts, the hypothesis of `Alpha.probeCrossPassage`. It is written out at each use. -/

without_info_trees
set_option hygiene false in
local notation "RuleR" => fun (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  ((PR) ◁ ((EDag).adjoint ((Lincl) (.inr (.inr y))) ≫ (Lincl) (.inr (.inr y)))) ≫
      ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)).map =
    ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)).map ≫
      (((EDag).adjoint ((Lincl) (.inr (.inr y))) ≫ (Lincl) (.inr (.inr y))) ▷ (PR))

/-- **The passage of the probe of the mirror shore at `l₀` through a word in the wire is range-actual for the range
letter of the realization of the probe** (`fam_cell_word_r`, `famExchProbe_idR`). -/
theorem fam_exch_probe_word_r (T : List Bool) :
    RangeActual (actc) (rangeTensor _ (rUxR) ((rW) T)) (rangeTensor _ ((rW) T) (rUxR))
      ((Ext).probeWordPassage ((Sides) (.inr l₀)) T).map.hom :=
  RangeActual.swapLeft ((rW) T)
    ((famExchProbe_idR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      c₀).adjoint.congr (BimCat.bimMonoidalDagger.adjoint_id _))
    (famExchProbe_idR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)
    (fam_cell_word_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inr l₀)
      rfl T)

/- The passage of the probe of the mirror shore at `l₀` through the realization word `pw (Wᵛ W Wᵛ W) 2` of the lifts,
read in its base word at the cell (`baseReadPassage`). -/
without_info_trees
set_option hygiene false in
local notation "cPTR" => (baseReadPassage ((rW) (TW)) ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)).map.hom)

/-- The passage of the probe of the mirror shore at `l₀` through the realization word of the lifts, read in its base
word, is range-actual (`fam_exch_probe_word_r`, `RangeActual.baseRead`). -/
theorem famExchPT_actualR :
    RangeActual (actc) (rangeTensor _ (rUxR) (rangeBase _ ((rW) (TW)).base))
      (rangeTensor _ (rangeBase _ ((rW) (TW)).base) (rUxR)) (cPTR) :=
  RangeActual.baseRead (rUxR) ((rW) (TW))
    (fam_exch_probe_word_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (TW))

/-! ### The passage of the lift at `l₀` through the realization word of the probe -/

/-- The identity of the lift of the mirror shore at `l₀` is range-actual from its range letter in its realization word
to its range in the square of the probe. -/
theorem famExchLift_toCellR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    RangeActual (actc) ((rTxR) x hx) ((rCR) (ofLex x) hx).1 (𝟙 _) :=
  ((famExchLift_inclR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
    hx).comp (fam_cell_lincl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
      d x hx).adjoint).congr
    (congrArg InducedCategory.Hom.hom
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x))

/-- The identity of the lift of the mirror shore at `l₀` is range-actual from its range in the square of the probe
to its
range letter in its realization word. -/
theorem famExchLift_ofCellR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    RangeActual (actc) ((rCR) (ofLex x) hx).1 ((rTxR) x hx) (𝟙 _) :=
  ((fam_cell_lincl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d x
    hx).comp (famExchLift_inclR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw c₀ x hx).adjoint).congr
    (congrArg InducedCategory.Hom.hom
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x))

/-- **The passage of the lift of the mirror shore at `l₀` through a word in the wire is range-actual for the range
letter
of its realization in `pw (Wᵛ W Wᵛ W) 2`** (`fam_cell_lift_word_r`). -/
theorem fam_exch_lift_word_r (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) (T : List Bool) :
    RangeActual (actc) (rangeTensor _ ((rTxR) x hx) ((rW) T)) (rangeTensor _ ((rW) T) ((rTxR) x hx))
      (((Lifts) x).wordPassage T).map.hom :=
  RangeActual.swapLeft ((rW) T)
    (famExchLift_toCellR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)
    (famExchLift_ofCellR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)
    (fam_cell_lift_word_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d
      (ofLex x) hx T)

/- The passage of a lift through the realization word `Wᵛ W Wᵛ W` of the probe, read in its base word at the cell
(`baseReadPassage`). -/
without_info_trees
set_option hygiene false in
local notation "cTU" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  baseReadPassage ((rW) (UW)) (((Lifts) x).wordPassage (UW)).map.hom

/-- The passage of the lift of the mirror shore at `l₀` through the realization word of the probe, read in its base
word, is range-actual (`fam_exch_lift_word_r`, `RangeActual.baseRead`). -/
theorem famExchTU_actualR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    RangeActual (actc) (rangeTensor _ ((rTxR) x hx) (rangeBase _ ((rW) (UW)).base))
      (rangeTensor _ (rangeBase _ ((rW) (UW)).base) ((rTxR) x hx)) ((cTU) x) :=
  RangeActual.baseRead ((rTxR) x hx) ((rW) (UW))
    (fam_exch_lift_word_r M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x hx
      (UW))


/-! ### The passages at a carrier in a generic position

The comparisons between the passages read at the cell and the passages of the family are made for a generic carrier
`A`; they are applied to the lifts by instantiation. -/

section Passing


/-- **The passage of the probe of the mirror shore at `l₀` through a carrier, read through the range letter
`(rV.base, ι ≫ j_W)` of an isometry `ι` into a word, is the passage of the probe through the word restricted through
`ι`** (`restrict_baseRead`). -/
theorem fam_exch_restrict_r {A W' : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rV : ReadWords.RangeLetterData (actc) ((EReal) W')) (ι : A ⟶ W')
    (iso : ι ≫ (EDag).adjoint ι = 𝟙 A)
    (iso' : (ι.hom ≫ rV.j) ≫ BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) = 𝟙 _)
    (proj' : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) ≫ ι.hom ≫ rV.j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ rV.base rV.base) ∈ (actc).actual)
    (p : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) W')
    (rule : ((PR) ◁ ((EDag).adjoint ι ≫ ι)) ≫ p.map = p.map ≫ (((EDag).adjoint ι ≫ ι) ▷ (PR))) :
    exchPass₁ (Sh := (Shc)) true
        (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
        (baseReadPassage rV p.map.hom) =
      (p.restrictCarrier ι iso rule).map.hom :=
  restrict_baseRead rV ι.hom p.map.hom

set_option maxHeartbeats 1600000 in
/-- The passage of the probe of the mirror shore at `l₀` through a carrier, read through the range of an isometry into a
word, is unitary (`fam_exch_restrict_r`). -/
theorem famExchRestrict_unitaryR {A W' : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rV : ReadWords.RangeLetterData (actc) ((EReal) W')) (ι : A ⟶ W')
    (iso : ι ≫ (EDag).adjoint ι = 𝟙 A)
    (iso' : (ι.hom ≫ rV.j) ≫ BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) = 𝟙 _)
    (proj' : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) ≫ ι.hom ≫ rV.j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ rV.base rV.base) ∈ (actc).actual)
    (p : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) W')
    (rule : ((PR) ◁ ((EDag).adjoint ι ≫ ι)) ≫ p.map = p.map ≫ (((EDag).adjoint ι ≫ ι) ▷ (PR))) :
    exchPass₁ (Sh := (Shc)) true
        (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
        (baseReadPassage rV p.map.hom) ≫
        BimCat.bimMonoidalDagger.adjoint (exchPass₁ (Sh := (Shc)) true
          (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
          (baseReadPassage rV p.map.hom)) = 𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint (exchPass₁ (Sh := (Shc)) true
          (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
          (baseReadPassage rV p.map.hom)) ≫
        exchPass₁ (Sh := (Shc)) true
          (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
          (baseReadPassage rV p.map.hom) = 𝟙 _ := by
  rw [fam_exch_restrict_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ rV ι
    iso iso' proj' p rule]
  exact (uP) (p.restrictCarrier ι iso rule)

/-- The passage of the probe of the mirror shore at `l₀` through a carrier, read through the range of an isometry into a
word, is natural for the product of the probe of the cell when the restricted passage is (`fam_cell_mul_rel_r`). -/
theorem famExchRestrict_mulR {A W' : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rV : ReadWords.RangeLetterData (actc) ((EReal) W')) (ι : A ⟶ W')
    (iso : ι ≫ (EDag).adjoint ι = 𝟙 A)
    (iso' : (ι.hom ≫ rV.j) ≫ BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) = 𝟙 _)
    (proj' : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) ≫ ι.hom ≫ rV.j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ rV.base rV.base) ∈ (actc).actual)
    (p : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) W')
    (rule : ((PR) ◁ ((EDag).adjoint ι ≫ ι)) ≫ p.map = p.map ≫ (((EDag).adjoint ι ≫ ι) ▷ (PR)))
    (h : MoritaDict.Rel (MoritaDict.tens (p.restrictCarrier ι iso rule).map (p.restrictCarrier ι iso rule).map)
      (p.restrictCarrier ι iso rule).map ((Sides) (.inr l₀)).probe.mul ((Sides) (.inr l₀)).probe.mul) :
    MoritaDict.Rel
      (MoritaDict.tens
        (exchPass₁ (Sh := (Shc)) true
          (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
          (baseReadPassage rV p.map.hom))
        (exchPass₁ (Sh := (Shc)) true
          (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
          (baseReadPassage rV p.map.hom)))
      (exchPass₁ (Sh := (Shc)) true
        (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
        (baseReadPassage rV p.map.hom))
      ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP := by
  rw [fam_exch_restrict_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ rV ι
    iso iso' proj' p rule]
  exact fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ _ h

/-- The passage of the probe of the mirror shore at `l₀` through a carrier, read through the range of an isometry into a
word, flips the unit of the probe of the cell when the restricted passage does (`fam_cell_unit_rel_r`). -/
theorem famExchRestrict_unitR {A W' : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rV : ReadWords.RangeLetterData (actc) ((EReal) W')) (ι : A ⟶ W')
    (iso : ι ≫ (EDag).adjoint ι = 𝟙 A)
    (iso' : (ι.hom ≫ rV.j) ≫ BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) = 𝟙 _)
    (proj' : (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) ≫ ι.hom ≫ rV.j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ rV.base rV.base) ∈ (actc).actual)
    (p : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) W')
    (rule : ((PR) ◁ ((EDag).adjoint ι ≫ ι)) ≫ p.map = p.map ≫ (((EDag).adjoint ι ≫ ι) ▷ (PR)))
    (h : MoritaDict.Rel (MoritaDict.unitDict A) (p.restrictCarrier ι iso rule).map ((Sides) (.inr l₀)).probe.unit
      ((Sides) (.inr l₀)).probe.unit) :
    MoritaDict.Rel (MoritaDict.unitDict ((EReal) A))
      (exchPass₁ (Sh := (Shc)) true
        (⟨rV.base, ι.hom ≫ rV.j, iso', proj'⟩ : ReadWords.RangeLetterData (actc) ((EReal) A))
        (baseReadPassage rV p.map.hom))
      ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP := by
  rw [fam_exch_restrict_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ rV ι
    iso iso' proj' p rule]
  exact fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ _ h

/-- **The passage of the probe of the mirror shore at `l₀` through a carrier at the second position**, read through an
isometry `jY = ι ≫ j_W` into a word, is the passage of the probe through the word restricted through `ι`
(`restrict_baseRead`; the supported form read by `exchR₁_reads`). -/
theorem fam_exch_support_r {A W' : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (rV : ReadWords.RangeLetterData (actc) ((EReal) W')) (ι : A ⟶ W')
    (iso : ι ≫ (EDag).adjoint ι = 𝟙 A) (p : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) (PR) W')
    (rule : ((PR) ◁ ((EDag).adjoint ι ≫ ι)) ≫ p.map = p.map ≫ (((EDag).adjoint ι ≫ ι) ▷ (PR))) :
    ((Shc).read (.P true) ◁ (ι.hom ≫ rV.j)) ≫ baseReadPassage rV p.map.hom ≫
        (BimCat.bimMonoidalDagger.adjoint (ι.hom ≫ rV.j) ▷ (Shc).read (.P true)) =
      (p.restrictCarrier ι iso rule).map.hom :=
  restrict_baseRead rV ι.hom p.map.hom

/-- **The inverse of the passage of a carrier through the probe of the mirror shore at `l₀`, read in the base word of
the realization word of the probe, is the inverse of a passage `c` of the carrier through the probe whose map is the
restriction `(A ◁ i_P) q (i_Pᴴ ▷ A)` of the passage `q` of the carrier through the word** (`restrict_baseRead`). -/
theorem fam_exch_inverse_r {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (q : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A ((Ext).wordObj (UW)))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A (PR))
    (hc : c.map = (A ◁ ((FReal) (.inr l₀)).toReal.incl) ≫ q.map ≫
      ((EDag).adjoint ((FReal) (.inr l₀)).toReal.incl ▷ A)) :
    exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom) =
      (Detectors.Passage.inverse c).map.hom :=
  (congrArg (fun t => BimCat.bimMonoidalDagger.adjoint t)
    (restrict_baseRead ((rW) (UW)) ((FReal) (.inr l₀)).toReal.incl.hom q.map.hom)).trans
    (congrArg (fun t => BimCat.bimMonoidalDagger.adjoint (InducedCategory.Hom.hom t)) hc.symm)

set_option maxHeartbeats 1600000 in
/-- The inverse of the passage of a carrier through the probe of the mirror shore at `l₀`, read in the base word of the
realization word of the probe, is unitary (`fam_exch_inverse_r`). -/
theorem famExchInverse_unitaryR {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (q : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A ((Ext).wordObj (UW)))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A (PR))
    (hc : c.map = (A ◁ ((FReal) (.inr l₀)).toReal.incl) ≫ q.map ≫
      ((EDag).adjoint ((FReal) (.inr l₀)).toReal.incl ▷ A)) :
    exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom) ≫
        BimCat.bimMonoidalDagger.adjoint (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom)) =
        𝟙 _ ∧
      BimCat.bimMonoidalDagger.adjoint (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom)) ≫
        exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom) = 𝟙 _ := by
  rw [fam_exch_inverse_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ q c
    hc]
  exact (uP) (Detectors.Passage.inverse c)

/-- The inverse of the passage of a carrier through the probe of the mirror shore at `l₀`, read in the base word of the
realization word of the probe, is natural for the product of the probe of the cell when the inverse of `c` is
(`fam_cell_mul_rel_r`). -/
theorem famExchInverse_mulR {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (q : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A ((Ext).wordObj (UW)))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A (PR))
    (hc : c.map = (A ◁ ((FReal) (.inr l₀)).toReal.incl) ≫ q.map ≫
      ((EDag).adjoint ((FReal) (.inr l₀)).toReal.incl ▷ A))
    (h : MoritaDict.Rel (MoritaDict.tens (Detectors.Passage.inverse c).map (Detectors.Passage.inverse c).map)
      (Detectors.Passage.inverse c).map ((Sides) (.inr l₀)).probe.mul ((Sides) (.inr l₀)).probe.mul) :
    MoritaDict.Rel
      (MoritaDict.tens (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom))
        (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom)))
      (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom))
      ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP := by
  rw [fam_exch_inverse_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ q c
    hc]
  exact fam_cell_mul_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ _ h

/-- The inverse of the passage of a carrier through the probe of the mirror shore at `l₀`, read in the base word of the
realization word of the probe, flips the unit of the probe of the cell when the inverse of `c` does
(`fam_cell_unit_rel_r`). -/
theorem famExchInverse_unitR {A : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    (q : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A ((Ext).wordObj (UW)))
    (c : SymPlGH.Evaluation.Odd.Structure.Passage (EDag) A (PR))
    (hc : c.map = (A ◁ ((FReal) (.inr l₀)).toReal.incl) ≫ q.map ≫
      ((EDag).adjoint ((FReal) (.inr l₀)).toReal.incl ▷ A))
    (h : MoritaDict.Rel (MoritaDict.unitDict A) (Detectors.Passage.inverse c).map ((Sides) (.inr l₀)).probe.unit
      ((Sides) (.inr l₀)).probe.unit) :
    MoritaDict.Rel (MoritaDict.unitDict ((EReal) A))
      (exchPass₂ (Sh := (Shc)) true (rUxR) (baseReadPassage ((rW) (UW)) q.map.hom))
      ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP := by
  rw [fam_exch_inverse_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ q c
    hc]
  exact fam_cell_unit_rel_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ _ h

end Passing

set_option maxHeartbeats 2000000 in
/-- **The passage of a lift through the probe of the mirror shore at `l₀` in the lift detectors is the restriction of
its passage through the realization word of the probe** (Lemma 15.16: `rLetters`, the cable of the letter passages
restricted through the realized probe). -/
theorem famExchLetterR (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage)
    (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    (((Fam) law).letters x (.inr (.inl (.inr l₀)))).map =
      (((Lifts) x).range ◁ ((FReal) (.inr l₀)).toReal.incl) ≫ (((Lifts) x).wordPassage (UW)).map ≫
        ((EDag).adjoint ((FReal) (.inr l₀)).toReal.incl ▷ ((Lifts) x).range) :=
  rfl

/-! ### The witnesses -/

without_info_trees
variable (l' : Fin (M.outerFamily.slotCount O.sort false))
  (hgl : slotPerm O.sort g (M.outerFamily.slotAt O.sort false l₀) = M.outerFamily.slotAt O.sort false l')

without_info_trees
open scoped Notation.TwR_3

without_info_trees
set_option hygiene false in
local notation "WR" => fun (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀)
    (hy : ofLex y = .inr l') =>
  (⟨(EReal) ((Lifts) x).range, (rTxR) x hx, ((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ y,
    (Fine.fullMember_spec ((pjR) x hx)).2.2.fst,
    famExchSite_hYR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      l' hgl x y hx hy⟩ : ExchSite (hp := hp) (pass := passc) (Bc) g ((EReal) ((Lifts) y).range))

set_option maxHeartbeats 1300000 in
/-- **The witness at the second position of the passage of the probe of the mirror shore at `l₀` through the lift `y`
at `l'`** (Lemma 15.16, the first passage), read through `jY = lincl y ≫ J_T` (`famExchSite_hYR`): the passage of the
probe through the lift `x` at `l₀` read in its realization word, and the supported passage
`(e_Y ⊗ e_P) B_P(T) (e_P ⊗ e_Y)` of the probe through the realization word of the lifts, related to it with the
exchange erased and reading `(P ◁ jY) B_P(T) (jYᴴ ▷ P)` (`exchR₁_related_cell`, `exchR₁_reads`). -/
theorem famExchPass₁R (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) (hy : ofLex y = .inr l')
    (rule₀ : (RuleR) x) :
    Nonempty (ExchPass (Bc) g (rlc) true (UR) ((WR) x y hx hy)
      (((Shc).read (.P true) ◁ ((WR) x y hx hy).jY) ≫ (cPTR) ≫
        (BimCat.bimMonoidalDagger.adjoint ((WR) x y hx hy).jY ▷ (Shc).read (.P true)))) :=
  exchPass_nonempty₁ (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (hSc) (UR) _
    (famExchPT_actualR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)
    (famExchRestrict_unitaryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀
      hw c₀ ((rW) (TW)) ((Lincl) (.inr (.inr x)))
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x)
      (famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        x) ((pjR) x hx) ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)) rule₀)
    (famExchRestrict_mulR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw
      c₀ ((rW) (TW)) ((Lincl) (.inr (.inr x)))
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x)
      (famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        x) ((pjR) x hx) ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)) rule₀
      ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inr l₀) x rule₀)))
    (famExchRestrict_unitR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀
      hw c₀ ((rW) (TW)) ((Lincl) (.inr (.inr x)))
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x)
      (famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        x) ((pjR) x hx) ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)) rule₀
      ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := Ext) (S := Sides)
        (side := ofLex) (Real) (Lifts) (.inr l₀) x rule₀)))

set_option maxHeartbeats 4600000 in
include h_vv hgl in
/-- **The slot conjugate of the passage of the lift at `l₀` through the realization word of the probe is the supported
passage of the lift `y` at `l'`** (Lemma 13.27: the cable of the slot actions on the passages through the letters,
`LiftTwist.wordPassage_twist`, `exchCross_comm`, `Fine.mat_slotConjHom`). -/
theorem famExchSite_hBYR (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) (hy : ofLex y = .inr l') :
    (Fine.slotConjHom hV hp (Pc) (passc) g
        (Fine.fullMember_spec (famExchTU_actualR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
          roots l₀ hl₀ r₀ hr₀ hw c₀ x hx)).2.2.fst).hom =
      BimCat.bimMonoidalDagger.adjoint ((((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j) ⊗ₘ
          𝟙 ((RdB) ((rW) (UW)).base)) ≫ (cTU) y ≫
        (𝟙 ((RdB) ((rW) (UW)).base) ⊗ₘ (((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j)) := by
  apply BimCat.mat_injective
  have h₁ := Fine.mat_slotConjHom h_vv g _ (Fine.fullMember_spec (famExchTU_actualR M xfer d O hV hp pDL pAR pL1 pLv pAL
    pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x hx)).2.2.snd
  have h₃ := ((TwR) x y hx hy).wordPassage_twist ((Lifts) x).incl_iso ((Lifts) y).incl_iso ?p₁ ?p₂ (UW)
  case p₁ => kernel_exact ((Lifts) x).passes
  case p₂ => kernel_exact ((Lifts) y).passes
  have h₂ := BimCat.TwistIso.conj_of_comm (((bwt) ((rW) (TW)).base).tensor ((bwt) ((rW) (UW)).base))
    (((bwt) ((rW) (UW)).base).tensor ((bwt) ((rW) (TW)).base))
    (BimCat.TwistIso.exchCross_comm (((TwR) x y hx hy).range ((Lifts) x).incl_iso ((Lifts) y).incl_iso)
      ((bwt) ((rW) (TW)).base) ((bwt) ((rW) (UW)).base) (BimCat.wordTwist (Ext) (Ext) (uL) (UW))
      (famExchLift_twistR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ g l' hgl x y hx hy)
      (famCellWord_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ g (UW))
      h₃)
  kernel_exact Eq.trans h₁ (Eq.trans (by kernel_refl) h₂)

set_option maxHeartbeats 1000000 in
/-- **The witness at the second position of the inverse of the passage of the lift `y` at `l'` through the probe of the
mirror shore at `l₀`** (Lemma 15.16, the second passage), read in the realization word of the probe: the same inverse
for the lift `x` at `l₀`, and the supported inverse `(e_Y ⊗ e_P) B_Y(U)ᴴ (e_P ⊗ e_Y)` with `B_Y(U)` the slot conjugate
of the passage of `x` through the realization word of the probe, related to it with the exchange erased and reading the
inverse for `y` (`exchR₂_related_cell`, `exchR₂_reads`, `famExchSite_hBYR`). -/
theorem famExchPass₂R (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage)
    (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) (hy : ofLex y = .inr l') :
    Nonempty (ExchPass (Bc) g (rlc) true (UR) ((WR) x y hx hy) (exchPass₂ (Sh := (Shc)) true (rUxR) ((cTU) y))) :=
  exchPass_nonempty₂ (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (hSc) (UR) ((WR) x y hx hy)
    (famExchTU_actualR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)
    (famExchInverse_unitaryR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw c₀ (((Lifts) x).wordPassage (UW)) (((Fam) law).letters x (.inr (.inl (.inr l₀))))
      (famExchLetterR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ law x))
    (famExchInverse_mulR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw c₀ (((Lifts) x).wordPassage (UW)) (((Fam) law).letters x (.inr (.inl (.inr l₀))))
      (famExchLetterR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ law x)
      (Detectors.Alpha.inverse_rel_mul (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
        law x (.inr l₀)))
    (famExchInverse_unitR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw c₀ (((Lifts) x).wordPassage (UW)) (((Fam) law).letters x (.inr (.inl (.inr l₀))))
      (famExchLetterR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ law x)
      (Detectors.Alpha.inverse_rel_unit (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)
        (Hut) law x (.inr l₀)))
    (Fine.fullMember_spec (famExchTU_actualR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw c₀ x hx)).2.2.fst
    (famExchSite_hBYR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ g l' hgl x y hx hy)

end SymPlGH.Evaluation.Odd.Record
