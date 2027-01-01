module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftPairs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightPairs
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreTwistRealize
public import SymPlGH.Evaluation.Odd.Record.R.RNatLines
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The crossings of the total-zero lifts of the family under the slot action (Lemmas 13.27 and 15.16)

Lemma 13.27 and Lemma 15.16: a slot permutation carries the
probe of a shore of the family, its passages through the letters, its realized unit and its total-zero lift to those
of the shore at the image slot, so it carries the crossing of two lifts to the crossing of their images, and the
symmetry `c_(Y,X) c_(X,Y) = 1` passes from the images to the lifts.

On the chain datum of a cell `c₀` with the projection letters, at a full corner (`V Vᴴ = 1`), for a slot permutation
`g`, with the twisted unitaries of the letters `famLetterTwist`:

* `famLiftTwist_symm`: for the slot action at two pairs of lifts of the family (`LiftTwist` at the lifts: a twisted
  unitary of their probes intertwining the passages of the probes through the letters, the realized units and the
  projections of the lifts), **the crossings of the lifts are intertwined** (`LiftTwist.cross_twist`), so the
  symmetry of the crossings of the images gives that of the lifts.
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
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

without_info_trees
open scoped Notation.FReal

without_info_trees
open scoped Notation.Real_2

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
open scoped Notation.uL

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

set_option maxHeartbeats 2300000 in
/-- **The symmetry of the crossings passes from the images to the lifts** (Lemmas 15.16 and 13.27): the slot action at
the lifts `x, x'` and at `y, y'` (a twisted unitary of their probes intertwining the passages of the probes through
the letters, the realized units of the probes and the projections of the lifts, `LiftTwist` at the lifts) carries the
symmetry of the crossings of `x'` and `y'` to that of `x` and `y`. -/
theorem famLiftTwist_symm {x x' y y' : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)}
    (T : BimCat.LiftTwist (Ext) (uL) (FReal) 2 (ofLex x) (ofLex x') ((Lift) (ofLex x)).incl
      ((Lift) (ofLex x')).incl)
    (U : BimCat.LiftTwist (Ext) (uL) (FReal) 2 (ofLex y) (ofLex y') ((Lift) (ofLex y)).incl
      ((Lift) (ofLex y')).incl)
    (h : Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x' y' ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y' x' = 𝟙 _) :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y x = 𝟙 _ :=
  BimCat.LiftTwist.symm_of_twist T ((Lift) (ofLex x)).incl_iso ((Lift) (ofLex x')).incl_iso U
    ((Lift) (ofLex y)).incl_iso ((Lift) (ofLex y')).incl_iso ((Lift) (ofLex x)).passes ((Lift) (ofLex x')).passes
    ((Lift) (ofLex y)).passes ((Lift) (ofLex y')).passes h

end SymPlGH.Evaluation.Odd.Record
