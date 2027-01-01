module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLeftActual
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwistL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Record.ExchangeTwistChase
public import SymPlGH.Evaluation.Odd.Record.ExchangeShoreCarrier
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The second position of a lift of a left shore of the family (Section 44)

Lemmas 15.16 and 13.27: at the cell of the family, the
lift `y` of a left shore at a slot `j'` before the cell is read at the second position of the lift of the left shore
at the slot `r₀` of the cell, through its realization in the word `pw (Wᵛ W Wᵛ W) 2`: the range projection of this
realization is the slot conjugate of that of the lift at `r₀`, by a slot permutation `g` carrying `r₀` to `j'`.

* `famCellLetter_twist`, `famCellWord_twist`: **the slot action on the base word of a word in the wire, through the
  range of the word at the cell, is the twisted unitary of the word** (`cellLetter_J`);
* `cellSwap_slot_cell`, `cellSwap_eq`, `cellSlot_ge`, `cellSlot_lt`: the exchange of a slot `j'` of sort `true` with
  `r₀` carries `r₀` to `j'` and is the transposition of the two slots; `r₀` lies at the cell and every other slot of
  sort `true` before it;
* `famExchProbe_isoL`, `famExchProbe_rangeL`, `famExchProbe_inclL`, `famExchProbe_idL`: the probe of the left shore
  at `r₀` read in its realization word `Wᵛ W Wᵛ W` (the range letter of its realization), joined to the probe letter
  of the cell by a range-actual identity, so that the Morita factor of the shore and its mate are range-actual for it
  (`ExchProbe.ofId`);
* `famExchLift_isoL`, `famExchLift_rangeL`, `famExchLift_inclL`: the lift at `r₀` read in its realization word
  `pw (Wᵛ W Wᵛ W) 2`;
* `famExchLift_twistL`: **the slot action carries the realization of the lift at `r₀` to that of `y`**
  (`LiftTwist.lincl_twist`, `famCellWord_twist`);
* `famExchSite_hYL`: **the second position of the lift `y`** (the field `hY` of `ExchSite`): the slot conjugate of the
  range projection of the lift at `r₀` is the range projection of the realization of `y` (`Fine.mat_slotConjHom`,
  `rangeProj_conj`).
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

/-! ### The wire -/

/-- **The slot action on the base word of a letter `W`, `Wᵛ` of the wire, through the range of the letter at the
cell, is the twisted unitary of the letter** (`cellLetter_J`). -/
theorem famCellLetter_twist (b : Bool) :
    ((bwt) ((rL) b).base).U * BimCat.mat ((rL) b).j = BimCat.mat ((rL) b).j * ((uL) b).U := by
  cases b
  · exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  · exact cellLetter_J M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀
      g true

/-- **The slot action on the base word of a word in the wire, through the range of the word at the cell, is the
twisted unitary of the word**: the balanced products of those of its letters (`famCellLetter_twist`). -/
theorem famCellWord_twist (T : List Bool) :
    ((bwt) ((rW) T).base).U * BimCat.mat ((rW) T).j =
      BimCat.mat ((rW) T).j * (BimCat.wordTwist (Ext) (Ext) (uL) T).U := by
  induction T with
  | nil => exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | cons b T ih =>
    exact BimCat.TwistIso.tensorHom_comm ((uL) b) ((bwt) ((rL) b).base) (BimCat.wordTwist (Ext) (Ext) (uL) T)
      ((bwt) ((rW) T).base)
      (famCellLetter_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
        c₀ g b) ih

/-! ### The slots -/

/-- The exchange of a slot `j'` of sort `true` with `r₀` carries `r₀` to `j'`. -/
theorem cellSwap_slot_cell (j' : Fin (M.outerFamily.slotCount O.sort true)) :
    slotPerm O.sort (cellSwap M O r₀ j') (M.outerFamily.slotAt O.sort true r₀) =
      M.outerFamily.slotAt O.sort true j' := by
  rw [CodeFamily.slotPerm_slotAt]
  simp [cellSwap]

/-- The exchange of a slot `j'` of sort `true` with `r₀` is the transposition of the two slots. -/
theorem cellSwap_eq (j' : Fin (M.outerFamily.slotCount O.sort true)) :
    cellSwap M O r₀ j' = Fine.slotTransposition (F := S.outer) O.sort true r₀ j' := by
  unfold cellSwap Fine.slotTransposition
  rw [Equiv.swap_comm]

include hr₀ in
/-- The slot `r₀` lies at the cell. -/
theorem cellSlot_ge : O.n ≤ (S.outer.slotAt O.sort true r₀ : ℕ) := by
  show O.n ≤ ((M.outerFamily.slotAt O.sort true r₀ : Fin (O.n + 2)) : ℕ)
  rw [hr₀, Fin.val_last]
  exact Nat.le_succ _

include hl₀ hr₀ in
/-- Every slot of sort `true` other than `r₀` lies before the cell. -/
theorem cellSlot_lt {j' : Fin (M.outerFamily.slotCount O.sort true)} (hj' : j' ≠ r₀) :
    (S.outer.slotAt O.sort true j' : ℕ) < O.n := by
  show ((M.outerFamily.slotAt O.sort true j' : Fin (O.n + 2)) : ℕ) < O.n
  have h₁ : M.outerFamily.slotAt O.sort true j' ≠ Fin.last (O.n + 1) := fun h =>
    hj' (M.outerFamily.slotAt_injective (sort := O.sort) true (h.trans hr₀.symm))
  have h₂ : M.outerFamily.slotAt O.sort true j' ≠ Fin.castSucc (Fin.last O.n) := fun h => by
    have e₁ := M.outerFamily.sort_slotAt (sort := O.sort) true j'
    have e₂ := M.outerFamily.sort_slotAt (sort := O.sort) false l₀
    rw [h] at e₁
    rw [hl₀] at e₂
    exact Bool.noConfusion (e₁.symm.trans e₂)
  have v₁ : ((M.outerFamily.slotAt O.sort true j' : Fin (O.n + 2)) : ℕ) ≠ O.n + 1 := fun h => h₁ (Fin.ext h)
  have v₂ : ((M.outerFamily.slotAt O.sort true j' : Fin (O.n + 2)) : ℕ) ≠ O.n := fun h => h₂ (Fin.ext h)
  have v₃ := (M.outerFamily.slotAt O.sort true j').isLt
  omega

/-! ### The probe at `r₀` in its realization word -/

without_info_trees
open scoped Notation.UW

/-- The realization of the probe of the left shore at `r₀` followed by the range of its realization word at the cell
is an isometry. -/
theorem famExchProbe_isoL :
    (((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j) ≫
        BimCat.bimMonoidalDagger.adjoint (((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j) = 𝟙 _ :=
  isometry_comp BimCat.bimMonoidalDagger _ _
    (congrArg InducedCategory.Hom.hom ((FReal) (.inl r₀)).toReal.incl_iso) ((rW) (UW)).iso

/-- The range projection of the realization of the probe of the left shore at `r₀` is range-actual on the range of
its realization word at the cell (`fam_cell_real_l`). -/
theorem famExchProbe_rangeL :
    RangeActual (actc) ((rW) (UW)) ((rW) (UW))
      (BimCat.bimMonoidalDagger.adjoint ((FReal) (.inl r₀)).toReal.incl.hom ≫
        ((FReal) (.inl r₀)).toReal.incl.hom) :=
  (fam_cell_real_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inl r₀)
    rfl).adjoint.comp
    (fam_cell_real_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inl r₀)
      rfl)

/-- **The range projection of the realization of the probe of the left shore at `r₀` in its realization word is
actual on the base word** (`rangeLetter_proj`). -/
theorem famExchProbe_projL :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j) ≫
        ((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ ((rW) (UW)).base
        ((rW) (UW)).base) ∈ (actc).actual :=
  rangeLetter_proj ((rW) (UW)) ((FReal) (.inl r₀)).toReal.incl.hom
    (famExchProbe_rangeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)

without_info_trees
set_option hygiene false in
local notation "rUx" =>
  (⟨((rW) (UW)).base, ((FReal) (.inl r₀)).toReal.incl.hom ≫ ((rW) (UW)).j,
    famExchProbe_isoL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀,
    famExchProbe_projL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Sides) (.inl r₀)).probe.obj))

/-- **The realization of the probe of the left shore at `r₀` is range-actual from its range letter in the realization
word.** -/
theorem famExchProbe_inclL : RangeActual (actc) (rUx) ((rW) (UW)) ((FReal) (.inl r₀)).toReal.incl.hom :=
  RangeActual.ofIncl ((rW) (UW)) ((FReal) (.inl r₀)).toReal.incl.hom
    (famExchProbe_isoL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)
    (famExchProbe_projL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀)

without_info_trees
open scoped Notation.rPL

/-- The identity of the probe of the left shore at `r₀` is range-actual from the probe letter to its range letter in
the realization word (`fam_cell_real_l`). -/
theorem famExchProbe_idL : RangeActual (actc) ((rPL) (.inl r₀) rfl) (rUx) (𝟙 _) :=
  ((fam_cell_real_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ (.inl r₀)
    rfl).comp
    (famExchProbe_inclL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      c₀).adjoint).congr
    (congrArg InducedCategory.Hom.hom ((FReal) (.inl r₀)).toReal.incl_iso)

/-! ### The lift at `r₀` in its realization word -/

/-- The realization of a lift followed by the range of the realization word `pw (Wᵛ W Wᵛ W) 2` at the cell is an
isometry. -/
theorem famExchLift_isoL (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) :
    (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) ≫
        BimCat.bimMonoidalDagger.adjoint (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) = 𝟙 _ :=
  isometry_comp BimCat.bimMonoidalDagger _ _
    (congrArg InducedCategory.Hom.hom
      (Detectors.Alpha.lincl_lift_iso (D := Ext) (S := Sides) (side := ofLex) (Real) (Lifts) x)) ((rW) (TW)).iso

/-- The range projection of the realization of the lift of the left shore at `r₀` is range-actual on the range of its
realization word at the cell (`fam_cell_lincl_l`). -/
theorem famExchLift_rangeL (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) :
    RangeActual (actc) ((rW) (TW)) ((rW) (TW))
      (BimCat.bimMonoidalDagger.adjoint ((Lincl) (.inr (.inr x))).hom ≫ ((Lincl) (.inr (.inr x))).hom) :=
  (fam_cell_lincl_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d x
    hx).adjoint.comp
    (fam_cell_lincl_l M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d x hx)

/-- **The range projection of the realization of the lift of the left shore at `r₀` in its realization word is
actual on the base word** (`rangeLetter_proj`). -/
theorem famExchLift_projL (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) :
    (InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) ≫
        ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead O.res hV hp (Pc) (passc))) _ ((rW) (TW)).base
        ((rW) (TW)).base) ∈ (actc).actual :=
  rangeLetter_proj ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom
    (famExchLift_rangeL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)

without_info_trees
open scoped Notation.pjL

without_info_trees
set_option hygiene false in
local notation "rTx" => fun (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) =>
  (⟨((rW) (TW)).base, ((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j,
    famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x,
    famExchLift_projL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx⟩ :
    ReadWords.RangeLetterData (actc) ((EReal) ((Lifts) x).range))

/-- **The realization of the lift of the left shore at `r₀` is range-actual from its range letter in the realization
word.** -/
theorem famExchLift_inclL (x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) :
    RangeActual (actc) ((rTx) x hx) ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom :=
  RangeActual.ofIncl ((rW) (TW)) ((Lincl) (.inr (.inr x))).hom
    (famExchLift_isoL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x)
    (famExchLift_projL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ x
      hx)

/-! ### The second position -/

without_info_trees
variable (j' : Fin (M.outerFamily.slotCount O.sort true))
  (hgj : slotPerm O.sort g (M.outerFamily.slotAt O.sort true r₀) = M.outerFamily.slotAt O.sort true j')

without_info_trees
open scoped Notation.TwL_2

/-- **The slot action carries the realization of the lift at `r₀` to that of the lift `y` at `j'`**, read through the
range of the realization word at the cell (`LiftTwist.lincl_twist`, `famCellWord_twist`). -/
theorem famExchLift_twistL (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀)
    (hy : ofLex y = .inl j') :
    BimCat.TwistIso.Intertwines (((TwL) x y hx hy).range ((Lifts) x).incl_iso ((Lifts) y).incl_iso)
      ((bwt) ((rW) (TW)).base)
      (((Lincl) (.inr (.inr x))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) x).range ⟶ _)
      (((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _) :=
  BimCat.TwistIso.comp_incl_comm _ _ _
    (famCellWord_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv c₀ g
      (TW))
    (((TwL) x y hx hy).lincl_twist ((Lifts) x).incl_iso ((Lifts) y).incl_iso)

include h_vv hgj in
/-- **The slot conjugate of the range projection of the lift at `r₀` is the range projection of the realization of
the lift `y` at `j'`** (`Fine.mat_slotConjHom`, `rangeProj_conj`). -/
theorem famExchSite_hYL (x y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl r₀) (hy : ofLex y = .inl j') :
    (Fine.slotConjHom hV hp (Pc) (passc) g (Fine.fullMember_spec ((pjL) x hx)).2.2.fst).hom =
      BimCat.bimMonoidalDagger.adjoint
          ((((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _)) ≫
        (((Lincl) (.inr (.inr y))).hom ≫ ((rW) (TW)).j : (EReal) ((Lifts) y).range ⟶ _) := by
  apply BimCat.mat_injective
  have h₁ := Fine.mat_slotConjHom h_vv g _ (Fine.fullMember_spec ((pjL) x hx)).2.2.snd
  have h₂ := BimCat.TwistIso.rangeProj_conj (((TwL) x y hx hy).range ((Lifts) x).incl_iso ((Lifts) y).incl_iso)
    ((bwt) ((rW) (TW)).base)
    (famExchLift_twistL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ g j' hgj x y hx hy)
  exact h₁.trans h₂

end SymPlGH.Evaluation.Odd.Record
