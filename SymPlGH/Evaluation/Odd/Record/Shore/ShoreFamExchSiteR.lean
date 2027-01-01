module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSite
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistR
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightPairs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The second position of a lift of a mirror shore of the family (Section 44)

Lemmas 15.16 and 13.27: the mirror of `ShoreFamExchSite`. At the cell of the
family, the lift `y` of a mirror shore at a slot `l'` of sort `false` before the cell is read at the second position
of the lift of the mirror shore at the slot `l₀` of the cell, through its realization in the word `pw (Wᵛ W Wᵛ W) 2`:
the range projection of this realization is the slot conjugate of that of the lift at `l₀`, by a slot permutation `g`
carrying `l₀` to `l'`.

* `cellSwapR_slot_cell`, `cellSwapR_eq`, `cellSlotR_ge`, `cellSlotR_lt`: the exchange of a slot `l'` of sort `false`
  with `l₀` carries `l₀` to `l'` and is the transposition of the two slots; `l₀` lies at the cell and every other slot
  of sort `false` before it;
* `famExchProbe_isoR`, `famExchProbe_rangeR`, `famExchProbe_projR`, `famExchProbe_inclR`, `famExchProbe_idR`: the
  probe of the mirror shore at `l₀` read in its realization word, joined to the probe letter of the cell by a
  range-actual identity (`ExchProbe.ofId`);
* `famExchLift_rangeR`, `famExchLift_projR`, `famExchLift_inclR`: the lift at `l₀` read in its realization word;
* `famExchLift_twistR`: **the slot action carries the realization of the lift at `l₀` to that of `y`**;
* `famExchSite_hYR`: **the second position of the lift `y`** (the field `hY` of `ExchSite`).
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
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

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
set_option hygiene false in
local notation "Lincl" => Detectors.Alpha.lincl (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts)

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
open scoped RNatCell.Notation.bwt

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.UW

/-! ### The slots of sort `false` -/

/-- The exchange of a slot `l'` of sort `false` with `l₀` carries `l₀` to `l'`. -/
theorem cellSwapR_slot_cell (l' : Fin (M.outerFamily.slotCount O.sort false)) :
    slotPerm O.sort (cellSwapR M O l₀ l') (M.outerFamily.slotAt O.sort false l₀) =
      M.outerFamily.slotAt O.sort false l' := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellSwapR]

/-- The exchange of a slot `l'` of sort `false` with `l₀` is the transposition of the two slots. -/
theorem cellSwapR_eq (l' : Fin (M.outerFamily.slotCount O.sort false)) :
    cellSwapR M O l₀ l' = Fine.slotTransposition (F := S.outer) O.sort false l₀ l' := by
  unfold cellSwapR Fine.slotTransposition
  rw [Equiv.swap_comm]

include hl₀ in
/-- The slot `l₀` lies at the cell. -/
theorem cellSlotR_ge : O.n ≤ (S.outer.slotAt O.sort false l₀ : ℕ) := by
  show O.n ≤ ((M.outerFamily.slotAt O.sort false l₀ : Fin (O.n + 2)) : ℕ)
  rw [hl₀]
  simp

include hl₀ hr₀ in
/-- Every slot of sort `false` other than `l₀` lies before the cell. -/
theorem cellSlotR_lt {l' : Fin (M.outerFamily.slotCount O.sort false)} (hl' : l' ≠ l₀) :
    (S.outer.slotAt O.sort false l' : ℕ) < O.n := by
  show ((M.outerFamily.slotAt O.sort false l' : Fin (O.n + 2)) : ℕ) < O.n
  have h₁ : M.outerFamily.slotAt O.sort false l' ≠ Fin.castSucc (Fin.last O.n) := fun h =>
    hl' (M.outerFamily.slotAt_injective (sort := O.sort) false (h.trans hl₀.symm))
  have h₂ : M.outerFamily.slotAt O.sort false l' ≠ Fin.last (O.n + 1) := fun h => by
    have e₁ := M.outerFamily.sort_slotAt (sort := O.sort) false l'
    have e₂ := M.outerFamily.sort_slotAt (sort := O.sort) true r₀
    rw [h] at e₁
    rw [hr₀] at e₂
    exact Bool.noConfusion (e₁.symm.trans e₂)
  have v₁ : ((M.outerFamily.slotAt O.sort false l' : Fin (O.n + 2)) : ℕ) ≠ O.n := fun h => h₁ (Fin.ext h)
  have v₂ : ((M.outerFamily.slotAt O.sort false l' : Fin (O.n + 2)) : ℕ) ≠ O.n + 1 := fun h => h₂ (Fin.ext h)
  have v₃ := (M.outerFamily.slotAt O.sort false l').isLt
  omega

/-! ### The probe at `l₀` in its realization word -/

/-- The realization of the probe of the mirror shore at `l₀` followed by the range of its realization word at the
cell is an isometry. -/
theorem famExchProbe_isoR :
    (((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j) ≫
        BimCat.bimMonoidalDagger.adjoint (((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j) = 𝟙 _ :=
  isometry_comp BimCat.bimMonoidalDagger _ _
    (congrArg InducedCategory.Hom.hom ((FReal) (.inr l₀)).toReal.incl_iso) ((rW) (UW)).iso

/-- The range projection of the realization of the probe of the mirror shore at `l₀` is range-actual on the range of
its realization word at the cell (`fam_cell_real_r`). -/
theorem famExchProbe_rangeR :
    RangeActual (actc) ((rW) (UW)) ((rW) (UW))
      (BimCat.bimMonoidalDagger.adjoint ((FReal) (.inr l₀)).toReal.incl.hom ≫
        ((FReal) (.inr l₀)).toReal.incl.hom) :=
  (fam_cell_real_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inr l₀)
    rfl).adjoint.comp
    (fam_cell_real_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inr l₀)
      rfl)

/-- **The range projection of the realization of the probe of the mirror shore at `l₀` in its realization word is
actual on the base word** (`rangeLetter_proj`). -/
theorem famExchProbe_projR :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j) ≫
        ((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ ((rW) (UW)).base
        ((rW) (UW)).base) ∈ (actc).actual :=
  rangeLetter_proj ((rW) (UW)) ((FReal) (.inr l₀)).toReal.incl.hom
    (famExchProbe_rangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)

without_info_trees
set_option hygiene false in
local notation "rUxR" =>
  (⟨((rW) (UW)).base, ((FReal) (.inr l₀)).toReal.incl.hom ≫ ((rW) (UW)).j,
    famExchProbe_isoR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀,
    famExchProbe_projR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) (.inr l₀)).probe.obj))

/-- **The realization of the probe of the mirror shore at `l₀` is range-actual from its range letter in the
realization word.** -/
theorem famExchProbe_inclR : RangeActual (actc) (rUxR) ((rW) (UW)) ((FReal) (.inr l₀)).toReal.incl.hom :=
  RangeActual.ofIncl ((rW) (UW)) ((FReal) (.inr l₀)).toReal.incl.hom
    (famExchProbe_isoR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)
    (famExchProbe_projR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)

without_info_trees
open scoped Notation.rPR

/-- The identity of the probe of the mirror shore at `l₀` is range-actual from the probe letter to its range letter in
the realization word (`fam_cell_real_r`). -/
theorem famExchProbe_idR : RangeActual (actc) ((rPR) (.inr l₀) rfl) (rUxR) (𝟙 _) :=
  ((fam_cell_real_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inr l₀)
    rfl).comp
    (famExchProbe_inclR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      c₀).adjoint).congr
    (congrArg InducedCategory.Hom.hom ((FReal) (.inr l₀)).toReal.incl_iso)

/-! ### The lift at `l₀` in its realization word -/

/-- The range projection of the realization of the lift of the mirror shore at `l₀` is range-actual on the range of
its realization word at the cell (`fam_cell_lincl_r`). -/
theorem famExchLift_rangeR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    RangeActual (actc) ((rW) (TW)) ((rW) (TW))
      (BimCat.bimMonoidalDagger.adjoint ((Lincl) (.inr (.inr x))).hom ≫ ((Lincl) (.inr (.inr x))).hom) :=
  (fam_cell_lincl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d x
    hx).adjoint.comp
    (fam_cell_lincl_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d x hx)

/-- **The range projection of the realization of the lift of the mirror shore at `l₀` in its realization word is
actual on the base word** (`rangeLetter_proj`). -/
theorem famExchLift_projR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) ≫
        ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ ((rW) (TW)).base
        ((rW) (TW)).base) ∈ (actc).actual :=
  rangeLetter_proj ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom
    (famExchLift_rangeR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)

without_info_trees
open scoped Notation.pjR

without_info_trees
set_option hygiene false in
local notation "rTxR" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) =>
  (⟨((rW) (TW)).base, ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x,
    famExchLift_projR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) x).range))

/-- **The realization of the lift of the mirror shore at `l₀` is range-actual from its range letter in the realization
word.** -/
theorem famExchLift_inclR (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) :
    RangeActual (actc) ((rTxR) x hx) ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom :=
  RangeActual.ofIncl ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom
    (famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x)
    (famExchLift_projR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)

/-! ### The second position -/

without_info_trees
variable (l' : Fin (M.outerFamily.slotCount O.sort false))
  (hgl : slotPerm O.sort g (M.outerFamily.slotAt O.sort false l₀) = M.outerFamily.slotAt O.sort false l')

without_info_trees
open scoped Notation.TwR_3

/-- **The slot action carries the realization of the lift at `l₀` to that of the lift `y` at `l'`**, read through the
range of the realization word at the cell (`LiftTwist.lincl_twist`, `famCellWord_twist`). -/
theorem famExchLift_twistR (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀)
    (hy : ofLex y = .inr l') :
    BimCat.TwistIso.Intertwines (((TwR) x y hx hy).range ((Lifts) x).incl_iso ((Lifts) y).incl_iso)
      ((bwt) ((rW) (TW)).base)
      (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) x).range ⟶ _)
      (((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _) :=
  BimCat.TwistIso.comp_incl_comm _ _ _
    (famCellWord_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      (TW))
    (((TwR) x y hx hy).lincl_twist ((Lifts) x).incl_iso ((Lifts) y).incl_iso)

include h_vv hgl in
/-- **The slot conjugate of the range projection of the lift at `l₀` is the range projection of the realization of
the lift `y` at `l'`** (`Fine.mat_slotConjHom`, `rangeProj_conj`). -/
theorem famExchSite_hYR (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l₀) (hy : ofLex y = .inr l') :
    (Fine.slotConjHom hV hp (Pc) (passc) g (Fine.fullMember_spec ((pjR) x hx)).2.2.fst).hom =
      BimCat.bimMonoidalDagger.adjoint
          ((((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _)) ≫
        (((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _) := by
  apply BimCat.mat_injective
  have h₁ := Fine.mat_slotConjHom h_vv g _ (Fine.fullMember_spec ((pjR) x hx)).2.2.snd
  have h₂ := BimCat.TwistIso.rangeProj_conj (((TwR) x y hx hy).range ((Lifts) x).incl_iso ((Lifts) y).incl_iso)
    ((bwt) ((rW) (TW)).base)
    (famExchLift_twistR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ g l' hgl x y hx hy)
  exact h₁.trans h₂

end SymPlGH.Evaluation.Odd.Record
