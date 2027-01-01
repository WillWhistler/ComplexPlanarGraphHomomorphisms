module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchPassL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchPassR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftSymm
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBridge
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The symmetry of the crossings of two total-zero lifts of shores of one sort (Section 44)

Lemmas 15.16 and 13.27: for the total-zero lifts of
the family at two different slots of one sort, the passage of one lift through the other followed by the passage back
is the identity. The lift `y` at a slot `j' ≠ r₀` is read at the second position of the lift at the slot `r₀` of the
cell (`famExchSite_hYL`), the passages of the probe at `r₀` through `y` have witnesses there (`famExchPass₁L`,
`famExchPass₂L`), so (Lemma 15.16) on the powers holds (`famExchSquareL`), and `liftCross_pair_of_powers` gives the
symmetry; a slot permutation within the sort carries any pair of lifts of the sort to such a pair
(`famLiftTwist_symm`).

* `exchPass_nonempty_congr`: **a witness of a passage at the second position is a witness of every equal passage**;
* `famExchCompareL`, `famExchCompareR`: **(Section 44) on the powers for the probe at the slot of the cell and a lift
  of the same sort at another slot**;
* `famExchSymmL`, `famExchSymmR`: **`c_(Y,X) c_(X,Y) = 1` for the lift at the slot of the cell and a lift of the same
  sort at another slot**;
* `famLiftSymm_sameL`, `famLiftSymm_sameR`: **`c_(Y,X) c_(X,Y) = 1` for two lifts of one sort at different slots**;
* `famLifts_symm`: **the symmetry of Lemma 15.16 on all total-zero lifts of the family** (`LiftSymm`), the hypothesis
  `symm` of `pairOddSupplyAt`.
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

section Congr

without_info_trees
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : SymPlGH.Decision.Spaces.Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {g : SlotPerm (F.slotCount sort)}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)} {s : τ}

/-- **A witness of a passage at the second position is a witness of every equal passage.** -/
theorem exchPass_nonempty_congr {U : ExchProbe B rl s} {Yb : BimCat (Fine.cornerRefFrobenius hV)}
    {W : ExchSite B g Yb} {F₀ F₁ : Sh.read (.P s) ⊗ Yb ⟶ Yb ⊗ Sh.read (.P s)} (h : F₀ = F₁)
    (X : Nonempty (ExchPass B g rl s U W F₀)) : Nonempty (ExchPass B g rl s U W F₁) :=
  h ▸ X

end Congr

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
local notation "Fm" => (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

without_info_trees
local notation "Act" => (pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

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
local notation "Lift" => (M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀))

without_info_trees
open scoped Notation.Fix

without_info_trees
open scoped Notation.Hut

without_info_trees
set_option hygiene false in
local notation "Cut" => (famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)

without_info_trees
set_option hygiene false in
local notation "CutPass" => (famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)

without_info_trees
set_option hygiene false in
local notation "Cutι" => (famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR)

without_info_trees
open scoped Notation.hsdL

without_info_trees
open scoped Notation.hsdR

without_info_trees
set_option hygiene false in
local notation "Fam" => (Detectors.Alpha.liftFamily (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
  (Fix) (Hut))

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
set_option hygiene false in
local notation "EReal" => (SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read))

without_info_trees
set_option hygiene false in
local notation "Lincl" => (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts))

without_info_trees
open scoped Notation.rL

without_info_trees
open scoped Notation.rW

without_info_trees
open scoped RNatCell.Notation.Bc_2

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.UW

without_info_trees
open scoped Notation.Bridge

without_info_trees
set_option hygiene false in
local notation "xL" => (toLex (.inl r₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

without_info_trees
set_option hygiene false in
local notation "xR" => (toLex (.inr l₀) : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))

without_info_trees
open scoped Notation.TwL

without_info_trees
open scoped Notation.TwR_2

without_info_trees
open scoped Notation.Sym

without_info_trees
open scoped RNatCell.Notation.Pc

without_info_trees
open scoped RNatCell.Notation.passc

without_info_trees
set_option hygiene false in
local notation "rUx" =>
  (⟨((rW) (UW)).base, ((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j,
    famExchProbe_isoL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀,
    famExchProbe_projL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) (.inl r₀)).probe.obj))

without_info_trees
set_option hygiene false in
local notation "rUxR" =>
  (⟨((rW) (UW)).base, ((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j,
    famExchProbe_isoR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀,
    famExchProbe_projR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) (.inr l₀)).probe.obj))

without_info_trees
open scoped Notation.pjL

without_info_trees
open scoped Notation.pjR

without_info_trees
set_option hygiene false in
local notation "rTx" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) =>
  (⟨((rW) (TW)).base, ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x,
    (pjL) x hx⟩ : ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) x).range))

without_info_trees
set_option hygiene false in
local notation "rTxR" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) =>
  (⟨((rW) (TW)).base, ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x,
    (pjR) x hx⟩ : ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) x).range))

without_info_trees
set_option hygiene false in
local notation "UL" => (ExchProbe.ofId
  (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).endUnit (rUx)
  (famExchProbe_idL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀))

without_info_trees
set_option hygiene false in
local notation "UR" => (ExchProbe.ofId
  (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).endUnit (rUxR)
  (famExchProbe_idR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀))

/- The second position at the exchange of `r₀` with `j'` (resp. of `l₀` with `l'`), as in `ShoreFamExchPassL`
(resp. `ShoreFamExchPassR`). -/

without_info_trees
set_option hygiene false in
local notation "WL" => fun (j' : Fin (M.outerFamily.slotCount O.sort true)) (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    (hx : ofLex x = .inl r₀) (hy : ofLex y = .inl j') =>
  (⟨(EReal) ((Lifts) x).range, (rTx) x hx, ((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ y,
    (Fine.fullMember_spec ((pjL) x hx)).2.2.fst,
    famExchSite_hYL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      (cellSwap M O r₀ j') j' (cellSwap_slot_cell M O r₀ j') x y hx hy⟩ :
    ExchSite (hp := hp) (pass := passc) (Bc) (cellSwap M O r₀ j') ((EReal) ((Lifts) y).range))

without_info_trees
set_option hygiene false in
local notation "WR" => fun (l' : Fin (M.outerFamily.slotCount O.sort false)) (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    (hx : ofLex x = .inr l₀) (hy : ofLex y = .inr l') =>
  (⟨(EReal) ((Lifts) x).range, (rTxR) x hx, ((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ y,
    (Fine.fullMember_spec ((pjR) x hx)).2.2.fst,
    famExchSite_hYR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      (cellSwapR M O l₀ l') l' (cellSwapR_slot_cell M O l₀ l') x y hx hy⟩ :
    ExchSite (hp := hp) (pass := passc) (Bc) (cellSwapR M O l₀ l') ((EReal) ((Lifts) y).range))

/-! ### The left shore -/

set_option maxHeartbeats 2000000 in
include h_vv l₀ hl₀ hr₀ in
/-- **(Section 15) on the powers for the probe of the left shore at the slot `r₀` and a lift `y` of a left shore at a
slot `j' ≠ r₀`** (Lemma 15.16 at the frame of the cell, the lift `y` at the second position): the two compressions of
`liftSymm_of_powers` agree (`famExchSquareL` with the witnesses `famExchPass₁L`, `famExchPass₂L`). -/
theorem famExchCompareL (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl r₀) (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (j' : Fin (M.outerFamily.slotCount O.sort true))
    (hj' : j' ≠ r₀) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inl j') :
    (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) k ((Lift) k).n y ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) =
      (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerInverse (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
          law y k ((Lift) k).n ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) := by
  subst hk
  by_cases h0 : Detectors.Alpha.lstate (Lifts) (.inr (.inr y)) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := Ext) (S := Sides) (side := ofLex) (Ru) (Lifts) (URet) (Fix) y h0)
  by_cases h0x : Detectors.Alpha.lstate (Lifts) (.inr (.inr (xL))) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := Ext) (S := Sides) (side := ofLex) (Ru) (Lifts) (URet) (Fix) (xL)
        h0x)
  have rule := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inl r₀) ((Sides) (.inl r₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inl r₀))
    ((Cut) (.inl r₀)) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (hsdL)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y)))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr y)))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inl r₀) y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) y h0)
  have rule₀ := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inl r₀) ((Sides) (.inl r₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inl r₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inl r₀))
    ((Cut) (.inl r₀)) ((CutPass) (.inl r₀)) ((Cutι) (.inl r₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀)) (hsdL)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inl r₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr (xL))))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr (xL))))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL))
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr (xL))))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inl r₀) (xL))
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (xL) h0x)
  exact (exchPass_nonempty_congr
      (fam_exch_support_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ ((rW) (TW))
        ((Lincl) (.inr (.inr y)))
        (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
        ((Ext).probeWordPassage ((Sides) (.inl r₀)) (TW)) rule)
      (famExchPass₁L M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwap M O r₀ j') j' (cellSwap_slot_cell M O r₀ j') (xL) y rfl hy rule₀)).elim fun X₁ =>
    (exchPass_nonempty_congr
      (fam_exch_inverse_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        (((Lifts) y).wordPassage (UW)) (((Fam) law).letters y (.inr (.inl (.inl r₀))))
        (famExchLetterL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hw c₀ law y))
      (famExchPass₂L M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwap M O r₀ j') j' (cellSwap_slot_cell M O r₀ j') law (xL) y rfl hy)).elim fun X₂ =>
    (congrArg (fun t => (((Lift) (.inl r₀)).incl ▷ ((Lifts) y).range) ≫ t ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) (.inl r₀)).incl))
      (Detectors.Alpha.powerCross_eq (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inl r₀) _ y rule)).trans
      (famExchSquareL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (cellSwap M O r₀ j') (cellSlot_ge M O r₀ hr₀) (cellSlot_lt M O l₀ hl₀ r₀ hr₀ hj') (cellSwap_eq M O r₀ j')
        lxfer _ _
        (Detectors.Alpha.probeCrossPassage (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inl r₀) y rule)
        (Detectors.Passage.inverse (((Fam) law).letters y (.inr (.inl (.inl r₀)))))
        (Detectors.Alpha.lstate (Lifts) (.inr (.inr y))) h0
        (Detectors.Alpha.probeCrossPassage_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix)
          (Hut) (.inl r₀) y rule)
        (Detectors.Alpha.inverse_letters_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts)
          (URet) (Fix) (Hut) law y (.inr (.inl (.inl r₀))))
        X₁ X₂
        ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := Ext) (S := Sides)
          (side := ofLex) (Real) (Lifts) (.inl r₀) y rule))
        ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := Ext) (S := Sides)
          (side := ofLex) (Real) (Lifts) (.inl r₀) y rule))
        (Detectors.Alpha.inverse_rel_mul (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)
          (Hut) law y (.inl r₀))
        (Detectors.Alpha.inverse_rel_unit (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)
          (Hut) law y (.inl r₀)))

set_option maxHeartbeats 250000 in
include h_vv l₀ hl₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for the total-zero lift at the slot `r₀` of the cell and a lift `y` of a left shore at a
slot `j' ≠ r₀`** (Lemma 15.16; `liftCross_pair_of_powers` at `famExchCompareL`). -/
theorem famExchSymmL (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (j' : Fin (M.outerFamily.slotCount O.sort true))
    (hj' : j' ≠ r₀) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inl j') :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xL) y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y (xL) = 𝟙 _ := by
  exact Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ (famExchCompareL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ (ofLex (xL)) rfl lxfer law j' hj' y hy)

include h_vv l₀ hl₀ r₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for two total-zero lifts of left shores at different slots** (Lemmas 15.16 and 13.27): the
exchange of the slot of `x` with `r₀` carries `x` to the lift at the cell and `y` to a lift at a slot other than `r₀`,
where `famExchSymmL` holds (`famLiftTwist_symm`). -/
theorem famLiftSymm_sameL (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    {j j'' : Fin (M.outerFamily.slotCount O.sort true)} (hx : ofLex x = .inl j) (hy : ofLex y = .inl j'')
    (hjj : j ≠ j'') :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y x = 𝟙 _ := by
  have e : (cellSwap M O r₀ j) true j'' = Equiv.swap j r₀ j'' := by simp [cellSwap]
  have hne : (cellSwap M O r₀ j) true j'' ≠ r₀ := fun h =>
    hjj ((Equiv.swap_apply_eq_iff.mp (e.symm.trans h)).trans (Equiv.swap_apply_right j r₀)).symm
  exact (Sym) (cellSwap M O r₀ j) (x := x) (x' := xL) (y := y)
    (y' := toLex (.inl ((cellSwap M O r₀ j) true j'')))
    ((TwL) (cellSwap M O r₀ j) j r₀ (cellSwap_slot M O r₀ j) x (xL) hx rfl)
    ((TwL) (cellSwap M O r₀ j) j'' ((cellSwap M O r₀ j) true j'') (by rw [CodeFamily.slotPerm_slotAt]) y
      (toLex (.inl ((cellSwap M O r₀ j) true j''))) hy rfl)
    (famExchSymmL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer law ((cellSwap M O r₀ j) true j'') hne (toLex (.inl ((cellSwap M O r₀ j) true j''))) rfl)

/-! ### The mirror shore -/

set_option maxHeartbeats 2000000 in
include h_vv hl₀ r₀ hr₀ in
/-- **(Section 15) on the powers for the probe of the mirror shore at the slot `l₀` and a lift `y` of a mirror shore at
a slot `l' ≠ l₀`** (the mirror of `famExchCompareL`). -/
theorem famExchCompareR (k : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l₀) (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (l' : Fin (M.outerFamily.slotCount O.sort false))
    (hl' : l' ≠ l₀) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inr l') :
    (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) k ((Lift) k).n y ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) =
      (((Lift) k).incl ▷ ((Lifts) y).range) ≫
        Detectors.Alpha.powerInverse (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix) (Hut)
          law y k ((Lift) k).n ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) k).incl) := by
  subst hk
  by_cases h0 : Detectors.Alpha.lstate (Lifts) (.inr (.inr y)) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := Ext) (S := Sides) (side := ofLex) (Ru) (Lifts) (URet) (Fix) y h0)
  by_cases h0x : Detectors.Alpha.lstate (Lifts) (.inr (.inr (xR))) = 0
  · exact Detectors.Alpha.eq_of_unit_id_zero _ _
      (Detectors.Alpha.unit_id_zero_of_lstate (D := Ext) (S := Sides) (side := ofLex) (Ru) (Lifts) (URet) (Fix) (xR)
        h0x)
  have rule := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inr l₀) ((Sides) (.inr l₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inr l₀))
    ((Cut) (.inr l₀)) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (hsdR)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr y)))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr y)))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr y)))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inr l₀) y)
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) y h0)
  have rule₀ := (Fm).toShores.isoRule O.res hV hp (Act) (Ext) (.inr l₀) ((Sides) (.inr l₀)) rfl
    (ChainData.FamilyLaws.laws (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.mul_actual (D := Ext) (S := Sides) (.inr l₀))
    (ChainData.FamilyLaws.unit_actual (D := Ext) (S := Sides) (.inr l₀))
    ((Cut) (.inr l₀)) ((CutPass) (.inr l₀)) ((Cutι) (.inr l₀))
    (famCutι_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCutι_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (famCut_commutes M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀)) (hsdR)
    (fam_cut_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (fam_cut_cup M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (.inr l₀))
    (Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr (.inr (xR))))
    ((Detectors.Alpha.liftAlphabet (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)).ι_actual
      (.inr (.inr (xR))))
    (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR))
    (Detectors.Alpha.lstate (Lifts) (.inr (.inr (xR))))
    (Detectors.Alpha.lstate_lincl_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (Hut)
      (.inr l₀) (xR))
    (Detectors.Alpha.lstate_lincl_ne_zero (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix) (xR) h0x)
  exact (exchPass_nonempty_congr
      (fam_exch_support_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ hw c₀ ((rW) (TW))
        ((Lincl) (.inr (.inr y)))
        (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y)
        ((Ext).probeWordPassage ((Sides) (.inr l₀)) (TW)) rule)
      (famExchPass₁R M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwapR M O l₀ l') l' (cellSwapR_slot_cell M O l₀ l') (xR) y rfl hy rule₀)).elim fun X₁ =>
    (exchPass_nonempty_congr
      (fam_exch_inverse_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        (((Lifts) y).wordPassage (UW)) (((Fam) law).letters y (.inr (.inl (.inr l₀))))
        (famExchLetterR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hw c₀ law y))
      (famExchPass₂R M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ (cellSwapR M O l₀ l') l' (cellSwapR_slot_cell M O l₀ l') law (xR) y rfl hy)).elim fun X₂ =>
    (congrArg (fun t => (((Lift) (.inr l₀)).incl ▷ ((Lifts) y).range) ≫ t ≫
        (((Lifts) y).range ◁ (EDag).adjoint ((Lift) (.inr l₀)).incl))
      (Detectors.Alpha.powerCross_eq (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr l₀) _ y rule)).trans
      (famExchSquareR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
        (cellSwapR M O l₀ l') (cellSlotR_ge M O l₀ hl₀) (cellSlotR_lt M O l₀ hl₀ r₀ hr₀ hl') (cellSwapR_eq M O l₀ l')
        lxfer _ _
        (Detectors.Alpha.probeCrossPassage (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (.inr l₀) y rule)
        (Detectors.Passage.inverse (((Fam) law).letters y (.inr (.inl (.inr l₀)))))
        (Detectors.Alpha.lstate (Lifts) (.inr (.inr y))) h0
        (Detectors.Alpha.probeCrossPassage_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (Fix)
          (Hut) (.inr l₀) y rule)
        (Detectors.Alpha.inverse_letters_transparent (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts)
          (URet) (Fix) (Hut) law y (.inr (.inl (.inr l₀))))
        X₁ X₂
        ((mulNatural_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_mulNatural (D := Ext) (S := Sides)
          (side := ofLex) (Real) (Lifts) (.inr l₀) y rule))
        ((unitFlip_iff_rel _ _).mp (Detectors.Alpha.probeCrossPassage_unitFlip (D := Ext) (S := Sides)
          (side := ofLex) (Real) (Lifts) (.inr l₀) y rule))
        (Detectors.Alpha.inverse_rel_mul (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)
          (Hut) law y (.inr l₀))
        (Detectors.Alpha.inverse_rel_unit (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet) (Fix)
          (Hut) law y (.inr l₀)))

set_option maxHeartbeats 250000 in
include h_vv hl₀ r₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for the total-zero lift at the slot `l₀` of the cell and a lift `y` of a mirror shore at a
slot `l' ≠ l₀`** (Lemma 15.16; `liftCross_pair_of_powers` at `famExchCompareR`). -/
theorem famExchSymmR (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (l' : Fin (M.outerFamily.slotCount O.sort false))
    (hl' : l' ≠ l₀) (y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hy : ofLex y = .inr l') :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) (xR) y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y (xR) = 𝟙 _ := by
  exact Detectors.Alpha.liftCross_pair_of_powers (D := Ext) (S := Sides) (side := ofLex) (Real) (Ru) (Lifts) (URet)
    (Fix) (Hut) law _ _ (famExchCompareR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ (ofLex (xR)) rfl lxfer law l' hl' y hy)

include h_vv l₀ hl₀ r₀ hr₀ in
/-- **`c_(Y,X) c_(X,Y) = 1` for two total-zero lifts of mirror shores at different slots** (Lemmas 15.16 and 13.27): the
mirror of `famLiftSymm_sameL`. -/
theorem famLiftSymm_sameR (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL))
    {l l'' : Fin (M.outerFamily.slotCount O.sort false)} (hx : ofLex x = .inr l) (hy : ofLex y = .inr l'')
    (hll : l ≠ l'') :
    Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x y ≫
      Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) y x = 𝟙 _ := by
  have e : (cellSwapR M O l₀ l) false l'' = Equiv.swap l l₀ l'' := by simp [cellSwapR]
  have hne : (cellSwapR M O l₀ l) false l'' ≠ l₀ := fun h =>
    hll ((Equiv.swap_apply_eq_iff.mp (e.symm.trans h)).trans (Equiv.swap_apply_right l l₀)).symm
  exact (Sym) (cellSwapR M O l₀ l) (x := x) (x' := xR) (y := y)
    (y' := toLex (.inr ((cellSwapR M O l₀ l) false l'')))
    ((TwR) (cellSwapR M O l₀ l) l l₀ (cellSwapR_slot M O l₀ l) x (xR) hx rfl)
    ((TwR) (cellSwapR M O l₀ l) l'' ((cellSwapR M O l₀ l) false l'') (by rw [CodeFamily.slotPerm_slotAt]) y
      (toLex (.inr ((cellSwapR M O l₀ l) false l''))) hy rfl)
    (famExchSymmR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      lxfer law ((cellSwapR M O l₀ l) false l'') hne (toLex (.inr ((cellSwapR M O l₀ l) false l''))) rfl)

/-! ### All the lifts -/

set_option maxHeartbeats 500000 in
include h_vv l₀ hl₀ r₀ hr₀ in
/-- **The symmetry of Lemma 15.16 on all total-zero lifts of the family** (`LiftSymm`, the hypothesis `symm` of
`pairOddSupplyAt`): a lift with itself (`famLiftSymm_same`), two lifts of shores of different sorts
(`famLiftSymm_mixed`), and two lifts of one sort at different slots (`famLiftSymm_sameL`, `famLiftSymm_sameR`). -/
theorem famLifts_symm (lxfer : LocalToFine D period M.X hl hr)
    (law : ∀ x, Detectors.Alpha.AnchorLaw ((Lifts) x).wordPassage) :
    Detectors.Alpha.LiftSymm (Bridge).real (Lifts) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact famLiftSymm_same M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer law x
  exact (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex x)).elim
    (fun hx' => hx'.elim fun _ hx => (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex y)).elim
      (fun hy' => hy'.elim fun _ hy => famLiftSymm_sameL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer law x y hx hy
        (fun h => hxy (ofLex.injective (by rw [hx, hy, h]))))
      (fun hy' => hy'.elim fun _ hy => famLiftSymm_mixed M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer law x y (by simp [hx, hy])))
    (fun hx' => hx'.elim fun _ hx => (shore_cases M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (ofLex y)).elim
      (fun hy' => hy'.elim fun _ hy => famLiftSymm_mixed M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer law x y (by simp [hx, hy]))
      (fun hy' => hy'.elim fun _ hy => famLiftSymm_sameR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ lxfer law x y hx hy
        (fun h => hxy (ofLex.injective (by rw [hx, hy, h])))))

end SymPlGH.Evaluation.Odd.Record
