module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellCompare
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellCompareR
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The symmetry of the crossings of the total-zero lifts at the slots of the cell (Section 15)

Lemma 15.16, at an outer opening whose last two slots carry the
cell (the argument of Lemma 15.16 works for one slot of each sort kept last together): for the
total-zero lifts of the family at the slots of the cell (the left shore `inl r₀`, the mirror shore `inr l₀`), the
passage of a lift through another followed by the passage back is the identity.

The ranges of the two lifts carry range letters at the cell (`famCellLiftDataL`, `famCellLiftDataR`), the passage of a
probe through a realized lift and the inverse of the passage of a lift through a realized probe are range-actual at the
cell (`rangeActual_probeCross`, `rangeActual_inverseLetters`), so (Lemma 15.16) on the powers holds at the frame of the
cell (`famCellCompareL`, `famCellCompareR`), and `liftCross_pair_of_powers` gives the symmetry.

* `famCellSymm_inl_inl`, `famCellSymm_inl_inr`, `famCellSymm_inr_inl`, `famCellSymm_inr_inr`: **`c_(Y,X) c_(X,Y) = 1`
  for the total-zero lifts at the slots of the cell.**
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

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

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
open scoped Notation.Fix

without_info_trees
open scoped Notation.Hut


without_info_trees
open scoped Notation.rTL

without_info_trees
open scoped Notation.rTR

without_info_trees
set_option hygiene false in
local notation "CmpL" => famCellCompareL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw h_vv c₀

without_info_trees
set_option hygiene false in
local notation "CmpR" => famCellCompareR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw h_vv c₀

without_info_trees
set_option hygiene false in
local notation "WordL" => fam_cell_word_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "WordR" => fam_cell_word_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "RealL" => fam_cell_real_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "RealR" => fam_cell_real_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "LiftWordL" => fam_cell_lift_word_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw c₀ d

without_info_trees
set_option hygiene false in
local notation "LiftWordR" => fam_cell_lift_word_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw c₀ d

without_info_trees
set_option hygiene false in
local notation "LinclL" => fam_cell_lincl_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw c₀ d

without_info_trees
set_option hygiene false in
local notation "LinclR" => fam_cell_lincl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw c₀ d

without_info_trees
set_option hygiene false in
local notation "xL" => (toLex (.inl r₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

without_info_trees
set_option hygiene false in
local notation "xR" => (toLex (.inr l₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

set_option maxHeartbeats 1600000 in
include h_vv l₀ hl₀ hr₀ in
/-- **`c_(X,X) c_(X,X) = 1` for the total-zero lift at the left shore `inl r₀` of the cell** (Section 15). -/
theorem famCellSymm_inl_inl (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL) (xL) ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL) (xL) = 𝟙 _ :=
  Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ ((CmpL) (ofLex (xL)) rfl lxfer law (xL) ((rTL) (ofLex (xL)) rfl).1
      (rangeActual_probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (ofLex (xL)) (xL)
        ((LinclL) (xL) rfl) ((WordL) (ofLex (xL)) rfl _))
      (rangeActual_inverseLetters (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Ru) (URet) (Fix) (Hut)
        law (xL) (ofLex (xL)) ((RealL) (ofLex (xL)) rfl) ((LiftWordL) (ofLex (xL)) rfl _)))

set_option maxHeartbeats 1600000 in
include h_vv l₀ hl₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for the total-zero lifts at the left shore `inl r₀` and the mirror shore `inr l₀` of the
cell** (Section 15). -/
theorem famCellSymm_inl_inr (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL) (xR) ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR) (xL) = 𝟙 _ :=
  Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ ((CmpL) (ofLex (xL)) rfl lxfer law (xR) ((rTR) (ofLex (xR)) rfl).1
      (rangeActual_probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (ofLex (xL)) (xR)
        ((LinclR) (xR) rfl) ((WordL) (ofLex (xL)) rfl _))
      (rangeActual_inverseLetters (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Ru) (URet) (Fix) (Hut)
        law (xR) (ofLex (xL)) ((RealL) (ofLex (xL)) rfl) ((LiftWordR) (ofLex (xR)) rfl _)))

set_option maxHeartbeats 1600000 in
include h_vv l₀ hl₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for the total-zero lifts at the mirror shore `inr l₀` and the left shore `inl r₀` of the
cell** (Section 15). -/
theorem famCellSymm_inr_inl (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR) (xL) ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL) (xR) = 𝟙 _ :=
  Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ ((CmpR) (ofLex (xR)) rfl lxfer law (xL) ((rTL) (ofLex (xL)) rfl).1
      (rangeActual_probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (ofLex (xR)) (xL)
        ((LinclL) (xL) rfl) ((WordR) (ofLex (xR)) rfl _))
      (rangeActual_inverseLetters (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Ru) (URet) (Fix) (Hut)
        law (xL) (ofLex (xR)) ((RealR) (ofLex (xR)) rfl) ((LiftWordL) (ofLex (xL)) rfl _)))

set_option maxHeartbeats 1600000 in
include h_vv l₀ hl₀ hr₀ in
/-- **`c_(X,X) c_(X,X) = 1` for the total-zero lift at the mirror shore `inr l₀` of the cell** (Section 15). -/
theorem famCellSymm_inr_inr (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR) (xR) ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR) (xR) = 𝟙 _ :=
  Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ ((CmpR) (ofLex (xR)) rfl lxfer law (xR) ((rTR) (ofLex (xR)) rfl).1
      (rangeActual_probeCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (ofLex (xR)) (xR)
        ((LinclR) (xR) rfl) ((WordR) (ofLex (xR)) rfl _))
      (rangeActual_inverseLetters (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Ru) (URet) (Fix) (Hut)
        law (xR) (ofLex (xR)) ((RealR) (ofLex (xR)) rfl) ((LiftWordR) (ofLex (xR)) rfl _)))

end SymPlGH.Evaluation.Odd.Record
