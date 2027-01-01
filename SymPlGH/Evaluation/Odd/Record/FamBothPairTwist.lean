module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacRetract
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftAlphabet
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwist
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRealized
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairTwistWords
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The realized words of two lifts of the joint family under the slot action (Section 15)

See Section 15.

For the detector family of the total-zero lifts and the vacuum lifts of all the shores (`Both`, `inl k` the total-zero
lift, `inr k` the vacuum lift of the shore `k`), the slot action at two pairs of lifts (`BimCat.LiftTwist`) carries the
realized range and the realized passages of the word of the first pair to those of the second, by the twisted unitaries
of the words: `famBothRange_twistZ`, `famBothPass_twistZ` for two total-zero lifts, `famBothRange_twistV`,
`famBothPass_twistV` for two vacuum lifts. These are `LiftTwist.pairRange_twist` and `LiftTwist.pairPass_twist` read
through `Alpha.liftPair_range` and `Alpha.liftPair_realPass`.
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
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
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

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

without_info_trees
local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
open scoped Notation.VacLift

without_info_trees
open scoped Notation.VacE

without_info_trees
open scoped Notation.VacPow

without_info_trees
open scoped Notation.UReal

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

/- `Both`: the total-zero lifts and the vacuum lifts of all the shores in one family, `inl k` the total-zero lift and
`inr k` the vacuum lift of the shore `k` (a recursor on the sum, so that it reduces on constructors). -/
without_info_trees
set_option hygiene false in
local notation "Both" => fun (x : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((Sides) (Sum.elim id id x))) (fun k => (Lift) k)
    (fun k => (VacLift) k) x


without_info_trees
variable (lxfer : LocalToFine D period M.X hl hr) (g : SlotPerm (S.outer.slotCount O.sort))

without_info_trees
open scoped Notation.uL

without_info_trees
set_option hygiene false in
local notation "FixB" => famBoth_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
  (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)

without_info_trees
set_option hygiene false in
local notation "HutB" => famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

without_info_trees
set_option hygiene false in
local notation "LawB" => famBoth_law M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw h_vv c₀ lxfer

without_info_trees
set_option hygiene false in
local notation "FB" => Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Both) (fun k => ((UReal) k).unit_retract) (FixB)
  (HutB) (LawB)

without_info_trees
set_option hygiene false in
local notation "LPR" => fun (a b : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  congrArg InducedCategory.Hom.hom (Detectors.Alpha.liftPair_range (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Both) (fun k => ((UReal) k).unit_retract) (FixB)
    (HutB) (LawB) a b)

without_info_trees
set_option hygiene false in
local notation "LPP" => fun (a b : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) (T : List Bool) =>
  congrArg InducedCategory.Hom.hom (Detectors.Alpha.liftPair_realPass (D := Ext) (S := Sides)
    (side := Sum.elim id id) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Both)
    (fun k => ((UReal) k).unit_retract) (FixB) (HutB) (LawB) a b T)

without_info_trees
set_option hygiene false in
local notation "PW" m:max => Detectors.Alpha.pw [true, false, true, false] m

without_info_trees
set_option hygiene false in
local notation "RW" T:max => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)
  ((Ext).wordObj T)

section
include l₀ hl₀ r₀ hr₀ h_vv lxfer

set_option maxHeartbeats 400000 in
/-- **The realized range of two total-zero lifts of the family is carried by the slot action** to that of the image
lifts Lemmas 13.27 and 15.16: the lifts of a mirror shore and of a left shore. -/
theorem famBothRange_twistZ (l l' : Fin (Fm).hL) (j j' : Fin (Fm).hR)
    (T : BimCat.LiftTwist (Ext) (uL) (UReal) 2 (.inr l) (.inr l')
      ((Lift) (.inr l)).incl ((Lift) (.inr l')).incl)
    (U : BimCat.LiftTwist (Ext) (uL) (UReal) 2 (.inl j) (.inl j')
      ((Lift) (.inl j)).incl ((Lift) (.inl j')).incl) :
    (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 2) ++ (PW 2))).U *
        BimCat.mat (M := RW ((PW 2) ++ (PW 2))) (N := RW ((PW 2) ++ (PW 2)))
          ((FB).pairRange (.inl (.inr l)) (.inl (.inl j))).hom =
      BimCat.mat (M := RW ((PW 2) ++ (PW 2))) (N := RW ((PW 2) ++ (PW 2)))
          ((FB).pairRange (.inl (.inr l')) (.inl (.inl j'))).hom *
        (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 2) ++ (PW 2))).U := by
  exact BimCat.mat_comm_of_eq ((LPR) (.inl (.inr l)) (.inl (.inl j)))
    ((LPR) (.inl (.inr l')) (.inl (.inl j'))) (BimCat.LiftTwist.pairRange_twist_words T U)

set_option maxHeartbeats 400000 in
/-- **The realized passages of two total-zero lifts of the family through a word are carried by the slot action** to
those of the image lifts. -/
theorem famBothPass_twistZ (l l' : Fin (Fm).hL) (j j' : Fin (Fm).hR)
    (T : BimCat.LiftTwist (Ext) (uL) (UReal) 2 (.inr l) (.inr l')
      ((Lift) (.inr l)).incl ((Lift) (.inr l')).incl)
    (U : BimCat.LiftTwist (Ext) (uL) (UReal) 2 (.inl j) (.inl j')
      ((Lift) (.inl j)).incl ((Lift) (.inl j')).incl)
    (W : List Bool) :
    ((BimCat.wordTwist (Ext) (Ext) (uL) W).tensor
        (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 2) ++ (PW 2)))).U *
        BimCat.mat (M := RW ((PW 2) ++ (PW 2)) ⊗ RW W) (N := RW W ⊗ RW ((PW 2) ++ (PW 2)))
          ((FB).pairRealPass (.inl (.inr l)) (.inl (.inl j)) W).hom =
      BimCat.mat (M := RW ((PW 2) ++ (PW 2)) ⊗ RW W) (N := RW W ⊗ RW ((PW 2) ++ (PW 2)))
          ((FB).pairRealPass (.inl (.inr l')) (.inl (.inl j')) W).hom *
        ((BimCat.wordTwist (Ext) (Ext) (uL) ((PW 2) ++ (PW 2))).tensor
          (BimCat.wordTwist (Ext) (Ext) (uL) W)).U := by
  exact BimCat.mat_comm_of_eq ((LPP) (.inl (.inr l)) (.inl (.inl j)) W)
    ((LPP) (.inl (.inr l')) (.inl (.inl j')) W) (BimCat.LiftTwist.pairPass_twist_words T U W)

set_option maxHeartbeats 400000 in
/-- **The realized range of two vacuum lifts of the family is carried by the slot action** to that of the image
lifts Lemmas 13.27 and 15.16: the lifts of a mirror shore and of a left shore. -/
theorem famBothRange_twistV (l l' : Fin (Fm).hL) (j j' : Fin (Fm).hR)
    (T : BimCat.LiftTwist (Ext) (uL) (UReal) 1 (.inr l) (.inr l')
      ((VacLift) (.inr l)).incl ((VacLift) (.inr l')).incl)
    (U : BimCat.LiftTwist (Ext) (uL) (UReal) 1 (.inl j) (.inl j')
      ((VacLift) (.inl j)).incl ((VacLift) (.inl j')).incl) :
    (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 1) ++ (PW 1))).U *
        BimCat.mat (M := RW ((PW 1) ++ (PW 1))) (N := RW ((PW 1) ++ (PW 1)))
          ((FB).pairRange (.inr (.inr l)) (.inr (.inl j))).hom =
      BimCat.mat (M := RW ((PW 1) ++ (PW 1))) (N := RW ((PW 1) ++ (PW 1)))
          ((FB).pairRange (.inr (.inr l')) (.inr (.inl j'))).hom *
        (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 1) ++ (PW 1))).U := by
  exact BimCat.mat_comm_of_eq ((LPR) (.inr (.inr l)) (.inr (.inl j)))
    ((LPR) (.inr (.inr l')) (.inr (.inl j'))) (BimCat.LiftTwist.pairRange_twist_words T U)

set_option maxHeartbeats 400000 in
/-- **The realized passages of two vacuum lifts of the family through a word are carried by the slot action** to
those of the image lifts. -/
theorem famBothPass_twistV (l l' : Fin (Fm).hL) (j j' : Fin (Fm).hR)
    (T : BimCat.LiftTwist (Ext) (uL) (UReal) 1 (.inr l) (.inr l')
      ((VacLift) (.inr l)).incl ((VacLift) (.inr l')).incl)
    (U : BimCat.LiftTwist (Ext) (uL) (UReal) 1 (.inl j) (.inl j')
      ((VacLift) (.inl j)).incl ((VacLift) (.inl j')).incl)
    (W : List Bool) :
    ((BimCat.wordTwist (Ext) (Ext) (uL) W).tensor
        (BimCat.wordTwist (Ext) (Ext) (uL) ((PW 1) ++ (PW 1)))).U *
        BimCat.mat (M := RW ((PW 1) ++ (PW 1)) ⊗ RW W) (N := RW W ⊗ RW ((PW 1) ++ (PW 1)))
          ((FB).pairRealPass (.inr (.inr l)) (.inr (.inl j)) W).hom =
      BimCat.mat (M := RW ((PW 1) ++ (PW 1)) ⊗ RW W) (N := RW W ⊗ RW ((PW 1) ++ (PW 1)))
          ((FB).pairRealPass (.inr (.inr l')) (.inr (.inl j')) W).hom *
        ((BimCat.wordTwist (Ext) (Ext) (uL) ((PW 1) ++ (PW 1))).tensor
          (BimCat.wordTwist (Ext) (Ext) (uL) W)).U := by
  exact BimCat.mat_comm_of_eq ((LPP) (.inr (.inr l)) (.inr (.inl j)) W)
    ((LPP) (.inr (.inr l')) (.inr (.inl j')) W) (BimCat.LiftTwist.pairPass_twist_words T U W)

end

end SymPlGH.Evaluation.Odd.Record
