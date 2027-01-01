module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCableBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cable of a code through a word on the range of the code, read on the realization lists (Lemma 15.17)

Lemma 15.17 (the passage of a code through a word; the passage through a supported range by the
inclusion and its adjoint), for an arbitrary word `A` over the alphabet of the cell in place of the letter of a
vacuum lift.

* `RNatCell.strandSortG1`: the host cable of a code through the word of the realization list of `A`, carried along
  the realization of the word of the code;
* `RNatCell.strandSortOwnPass`: the passage of a code through `A`, the cable of its half-passages through the letters
  of the realization list of `A`;
* `RNatCell.strandSortReadG`, `RNatCell.strandSortPinG`, `RNatCell.strandSortPinOldG`: the reading of
  `strandSortG1` beside `A`, at the pins, and after `A` passing the pins;
* `RNatCell.strandSort_cableBridge`: **the passage of the code through `A` on the range of the code is the reading of
  `strandSortG1` after the pins of `A`**;
* `RNatCell.strandSortG1_actual`, `RNatCell.strandSort_mergeReadG`: `strandSortG1` is actual, and the step merge at
  the pair of the cell carries its reading at the pins to its transport.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.TUPY

variable (A : Detectors.Alpha.AWords (LObjY))

set_option hygiene false in
local notation "LA" => (AlphY).rword A

set_option hygiene false in
local notation "TA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

set_option hygiene false in
local notation "BA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "CarA" => Fine.wordCar (PcY) ((CBaseY) A)

/-! ### The pins passing a word -/

/-- **A word passing the pins**: the adjoint of the passage of the frame of the last two slots through the carrier
of the base word of the word. -/
def strandPinFramePass : Matrix (TUPY × BA) (BA × TUPY) ℂ :=
  (S.outer.framePassage (CarA) (Fine.lastTwo Y.O.sort))ᴴ

/-- **The frame of the pins passing a word is the pair of points passing it** (`pinEquiv`). -/
theorem strandPinFrame_pair :
    (S.outer.framePassage (CarA) (Fine.lastTwo Y.O.sort)).submatrix (Prod.map id (pinEquiv Y).symm)
        (Prod.map (pinEquiv Y).symm id) =
      slotPairPass (CarA) :=
  framePassage_pair (CarA) (Fine.lastTwo Y.O.sort) ((Fine.lastTwo_zero Y.O.sort).trans Y.cellLast.1)
    ((Fine.lastTwo_one Y.O.sort).trans Y.cellLast.2)

/-- The word of the realization list of a word in the reading at the pair has the realization list as its
realization list. -/
theorem strandWire_rword :
    (AlphY).rword ((RY).wire ((AlphY).rword A)).obj = (AlphY).rword A :=
  (congrArg (AlphY).rword (wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _)).trans
    (Record.rword_wire _ _ _ _ _ _)

set_option maxHeartbeats 1100000 in
/-- **The pins passing back across a word are the inverse passage of the pair of points past the letters of charge
`±1` of its realization list.** -/
theorem strandCentre_framePass :
    ∀ (b : BA) (t t' : S.outer.Tup (Fine.lastTwo Y.O.sort)) (b₂ : BA),
      S.outer.framePassage (CarA) (Fine.lastTwo Y.O.sort) (b, t) (t', b₂) =
        pairPassage (oldWordCarrier S (wireKept period (LA))) ((wireCoordEquiv Y (LA)).symm b, pinEquiv Y t)
          (pinEquiv Y t', (wireCoordEquiv Y (LA)).symm b₂) := by
  intro b t t' b₂
  have h1 := congrFun (congrFun (strandPinFrame_pair Y A) (b, pinEquiv Y t)) (pinEquiv Y t', b₂)
  simp only [Matrix.submatrix_apply, Prod.map, id, Equiv.symm_apply_apply] at h1
  rw [h1, oldWordCarrier_wireKept Y (LA), pairPassage_ofEquiv S (wireCoordEquiv Y (LA))]
  simp only [Matrix.submatrix_apply, Prod.map, id, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
/-- The coordinates of the tree of the realization list of a word are those of its base word. -/
theorem strandCentre_treeCoords :
    ∀ b : BA, treeWordEquiv (q := q) (period := period) (LA) rfl
      (wireTreeEquiv Y (LA) ((Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LA)).symm)).symm b)) =
      (wireCoordEquiv Y (LA)).symm b := by
  intro b
  have h := (Y.wireTree_heq (LA) ((wireCoordEquiv Y (LA)).symm b)).trans
    (heq_of_eq (Equiv.apply_symm_apply (wireCoordEquiv Y (LA)) b))
  have hk : (wireTreeEquiv Y (LA)).symm
      ((ofListEquiv (q := q) period (LA)).symm ((wireCoordEquiv Y (LA)).symm b)) =
      (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LA)).symm)).symm b :=
    eq_of_heq (h.trans (cast_heq (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LA)).symm).symm b).symm)
  rw [← hk, Equiv.apply_symm_apply]
  show (ofListEquiv (q := q) period (LA)) ((ofListEquiv (q := q) period (LA)).symm ((wireCoordEquiv Y (LA)).symm b))
    = _
  exact Equiv.apply_symm_apply _ _

/-! ### The host cable of a code through a word -/

variable (c : CellSortCode Y)

open scoped Notation.CCY_WdY_etc Notation.WAY

set_option hygiene false in
local notation "ΨA" => (((κY).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (cellAppendEquiv Y c.U A).symm))

set_option hygiene false in
local notation "AA" => ((RY).tensorEquiv ((RY).evalTree (listPassive S (LA)).tree)
  ((RY).wire (Y.sortRealized (CCY) hper).l)).trans (((listPassive S (LA)).coord (RY)).prodCongr
    (wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word))

set_option hygiene false in
local notation "BAt" => ((RY).tensorEquiv ((RY).wire (Y.sortRealized (CCY) hper).l)
  ((RY).evalTree (listPassive S (LA)).tree)).trans
    ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l (Y.sortRealized (CCY) hper).word).prodCongr
      ((listPassive S (LA)).coord (RY)))

/-- The realization list of the word of the code beside a word is that of the words of their realization lists. -/
theorem strandRword_sortL :
    (AlphY).rword ((CCY).U ⊗ A) = (AlphY).rword ((WdY) ⊗ (TA)) :=
  (congrArg (· ++ (AlphY).rword A) (Y.sortList_rword (CCY)).symm).trans
    (congrArg ((AlphY).rword (WdY) ++ ·) (Y.strandWire_rword A).symm)

/-- The realization list of a word beside the word of the code is that of the words of their realization lists. -/
theorem strandRword_sortR :
    (AlphY).rword (A ⊗ (CCY).U) = (AlphY).rword ((TA) ⊗ (WdY)) :=
  (congrArg (· ++ (AlphY).rword (CCY).U) (Y.strandWire_rword A).symm).trans
    (congrArg ((AlphY).rword (TA) ++ ·) (Y.sortList_rword (CCY)).symm)

/-- **The host cable of the code through the word of the realization list of a word `A`**, carried along the
realization of the word of the code to the word of its realization list. -/
def strandSortG1 : (WdY) ⊗ (TA) ⟶ (TA) ⊗ (WdY) :=
  ((AWY).adjoint (Y.sortIota (CCY)) ▷ (TA)) ≫
    treeHostCab Y (CCY).Pw (WireTree.ofList ((AlphY).rword A)) ≫
    ((TA) ◁ Y.sortIota (CCY))

/-- **The passage of a code of the cell through a word `A`**: its half-passages through the letters of the
realization list of `A`, cabled along the tree of the list, on the coordinates of the base word of `A`. -/
def strandSortOwnPass :
    Matrix (BA × openedIdx S (keptWord Y (CCY).U)) (openedIdx S (keptWord Y (CCY).U) × BA) ℂ :=
  SymPlGH.CopyPartition.reindexCarrierPassage
    (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LA)).symm)).symm
    ((treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y (CCY).U) (letterTq Y (CCY).Pw b))
      (WireTree.ofList (LA))).submatrix (Prod.map (wireTreeEquiv Y (LA)) id) (Prod.map id (wireTreeEquiv Y (LA))))

set_option maxHeartbeats 900000 in
/-- The rows of the reading of the square at the words of the realization lists are those of the reading of the host
cable at the pair. -/
theorem strandSort_rowCoords (hper : 2 < period) :
    ∀ (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) (b : BA) (u : Fine.wordTy (YB) ((CBaseY) (CCY).U)),
      ((Equiv.refl _).prodCongr (Equiv.cast
        (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))).symm).symm
          (t, (cellAppendEquiv Y A (CCY).U).symm (b, u)) =
        (((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr (AA).symm).trans (cellPairEquivW Y _))
          (pinEquiv Y t, ((wireCoordEquiv Y (LA)).symm b, (cellKeptEquiv Y (CCY).U).symm u)) := by
  have hpin := Y.cellPair_pinEquiv
  have hb : ∀ b : BA, HEq b (((listPassive S (LA)).coord (RY)).symm ((wireCoordEquiv Y (LA)).symm b)) :=
    fun b => (heq_of_eq (Equiv.apply_symm_apply _ b).symm).trans
      (Y.sortCoords_heq (LA) ((wireCoordEquiv Y (LA)).symm b)).symm
  have hu : ∀ u : Fine.wordTy (YB) ((CBaseY) (CCY).U), HEq u ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l
      (Y.sortRealized (CCY) hper).word).symm ((cellKeptEquiv Y (CCY).U).symm u)) :=
    fun u => (heq_of_eq (Equiv.apply_symm_apply _ u).symm).trans
      (Y.sortCoords_heq (Y.sortList (CCY)) ((cellKeptEquiv Y (CCY).U).symm u)).symm
  intro t b u
  refine Prod.ext (hpin t).symm ?_
  exact eq_of_heq ((cast_heq (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))
    ((cellAppendEquiv Y A (CCY).U).symm (b, u))).trans
    (Y.wireAppend_heq (Y.strandWire_rword A).symm (Y.sortList_rword (CCY)).symm b _ u _ (hb b) (hu u)))

set_option maxHeartbeats 300000 in
/-- The columns of the reading of the square at the words of the realization lists are those of the reading of the
host cable at the pair. -/
theorem strandSort_colCoords (hper : 2 < period) :
    ∀ (t : S.outer.Tup (Fine.lastTwo Y.O.sort)) (u : Fine.wordTy (YB) ((CBaseY) (CCY).U)) (b : BA),
      ((Equiv.refl _).prodCongr (Equiv.cast
        (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))).symm).symm
          (t, (cellAppendEquiv Y (CCY).U A).symm (u, b)) =
        (((Equiv.refl (S.outer.X false × S.outer.X true)).prodCongr (BAt).symm).trans (cellPairEquivW Y _))
          (pinEquiv Y t, ((cellKeptEquiv Y (CCY).U).symm u, (wireCoordEquiv Y (LA)).symm b)) := by
  have hpin := Y.cellPair_pinEquiv
  have hb : ∀ b : BA, HEq b (((listPassive S (LA)).coord (RY)).symm ((wireCoordEquiv Y (LA)).symm b)) :=
    fun b => (heq_of_eq (Equiv.apply_symm_apply _ b).symm).trans
      (Y.sortCoords_heq (LA) ((wireCoordEquiv Y (LA)).symm b)).symm
  have hu : ∀ u : Fine.wordTy (YB) ((CBaseY) (CCY).U), HEq u ((wireWordCoords (RY) (Y.sortRealized (CCY) hper).l
      (Y.sortRealized (CCY) hper).word).symm ((cellKeptEquiv Y (CCY).U).symm u)) :=
    fun u => (heq_of_eq (Equiv.apply_symm_apply _ u).symm).trans
      (Y.sortCoords_heq (Y.sortList (CCY)) ((cellKeptEquiv Y (CCY).U).symm u)).symm
  intro t u b
  refine Prod.ext (hpin t).symm ?_
  exact eq_of_heq ((cast_heq (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))
    ((cellAppendEquiv Y (CCY).U A).symm (u, b))).trans
    (Y.wireAppend_heq (Y.sortList_rword (CCY)).symm (Y.strandWire_rword A).symm u _ b _ (hu u) (hb b)))

/-! ### The readings of the host cable at the pins -/

/-- **The reading of `strandSortG1` on the coordinates of `A` beside the code word and the code word beside `A`.** -/
def strandSortReadG :
    Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (A ⊗ (CCY).U)))
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ A))) ℂ :=
  ((CRY) (Y.strandSortG1 A c)).submatrix
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.strandRword_sortR A c)))).symm).symm
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.strandRword_sortL A c)))).symm).symm

/-- **The adjoint reading of `strandSortG1` at the pins**, in the coordinates of the pin reading. -/
def strandSortPinG :
    Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U)) × BA)
      (S.outer.Tup (Fine.lastTwo Y.O.sort) × (BA × Fine.wordTy (YB) ((CBaseY) (CCY).U))) ℂ :=
  (Y.strandSortReadG A c)ᴴ.submatrix
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (cellAppendEquiv Y (CCY).U A).symm))
    ((Equiv.refl _).prodCongr (cellAppendEquiv Y A (CCY).U).symm)

/-- **The pin cable of `strandSortG1`**: `A` passing the pins, then the adjoint reading of `strandSortG1` at the
pins. -/
def strandSortPinOldG :
    Matrix ((S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U)) × BA)
      (BA × (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) (CCY).U))) ℂ :=
  Y.strandSortPinG A c * (strandPinFramePass Y A ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (CCY).U)) (Fine.wordTy (YB) ((CBaseY) (CCY).U)) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

set_option maxHeartbeats 1000000 in
/-- **The passage of a code through a word `A` on the range of the code is the pin cable of `strandSortG1`**
(Lemma 15.17): the cable of the half-passages of the code through the letters of the realization list of `A`, on the
range of the code, is the adjoint of the reading of the host cable `strandSortG1` after `A` passing the pins. -/
theorem strandSort_cableBridge (hper : 2 < period) :
    Y.strandSortOwnPass A c * ((((CCY).K.embR * (CCY).K.embRᴴ) ⊗ₖ (1 : Matrix (BA) (BA) ℂ)) *
        (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ A)))
          (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ A))) ℂ).submatrix
          (ΨA) (ΨA) * ((CCY).K.embR ⊗ₖ (1 : Matrix (BA) (BA) ℂ))) =
      ((Y.strandSortPinOldG A c)ᴴ.submatrix ((Equiv.refl _).prodCongr ((κY).trans ((pinEquiv Y).symm.prodCongr
          (Equiv.refl _)))) (((κY).trans ((pinEquiv Y).symm.prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))) *
        ((CCY).K.embR ⊗ₖ (1 : Matrix (BA) (BA) ℂ)) := by
  have h57 := Y.sortHostCab_read (CCY) hper (LA)
  have hPP := (slotPairPass_unitary (oldWordCarrier S (wireKept period (LA)))).2
  have hFP := Y.strandCentre_framePass A
  have hcoh := Y.strandCentre_treeCoords A
  have hσr := Y.strandSort_rowCoords A c hper
  have hσc := Y.strandSort_colCoords A c hper
  have hE : HMul.hMul (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      A))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ A))) ℂ)
      (((CCY).K.embR ⊗ₖ (1 : Matrix (BA) (BA) ℂ)).submatrix (ΨA).symm id) =
      HMul.hMul (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗
      A))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) ((CCY).U ⊗ A))) ℂ)
      (((CCY).K.embR ⊗ₖ (1 : Matrix (BA) (BA) ℂ)).submatrix (ΨA).symm id) := rfl
  have hread : HMul.hMul (Y.strandSortReadG A c) (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
      ((CBaseY) ((CCY).U ⊗ A))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
      ((CBaseY) ((CCY).U ⊗ A))) ℂ) =
      HMul.hMul (((CRY) (Y.strandSortG1 A c)).submatrix
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
          (Y.strandRword_sortR A c)))).symm).symm
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
          (Y.strandRword_sortL A c)))).symm).symm)
        (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
          ((CBaseY) ((CCY).U ⊗ A))) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB)
          ((CBaseY) ((CCY).U ⊗ A))) ℂ) := rfl
  have h := centre_bridge_algebra (Bx := BA) (Bu := Fine.wordTy (YB) ((CBaseY) (CCY).U))
    (Wl := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period (LA)))
    (Wu := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (CCY).U))
    (Y.strandSortReadG A c)ᴴ (Y.strandSortReadG A c) (conjTranspose_conjTranspose _) 1 1
    ((CRY) (Y.strandSortG1 A c))
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.strandRword_sortR A c)))).symm).symm
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj
      (Y.strandRword_sortL A c)))).symm).symm hread (Matrix.mul_one _)
    (cellAppendEquiv Y (CCY).U A) (cellAppendEquiv Y A (CCY).U)
    (S.outer.framePassage (CarA) (Fine.lastTwo Y.O.sort)) (pinEquiv Y) (cellKeptEquiv Y (CCY).U)
    (wireCoordEquiv Y (LA)) _ _ hσr hσc (pairPassage (oldWordCarrier S (wireKept period (LA)))) hPP hFP
    (treeCable (fun b => reindexMatrixPassage (keptIdxEquiv Y (CCY).U) (letterTq Y (CCY).Pw b))
      (WireTree.ofList (LA))) (treeWordEquiv (q := q) (period := period) (LA) rfl) (wireTreeEquiv Y (LA))
    (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y (LA)).symm)).symm hcoh
    ((CCY).K.embR * (CCY).K.embRᴴ) h57 (κY) (fun _ _ => rfl) (CCY).K.embR hE
  exact h

/-- The host cable of the code through the realization list of a word, carried to the realization list of the
code, is actual. -/
theorem strandSortG1_actual : (Y.strandSortG1 A c).hom ∈ (EActY).actual := by
  have hι := Y.sortIota_actual (CCY)
  exact (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem hι)) ((EActY).comp_mem
    (hostCable_actual Y (CCY).K (CCY).Pw ((AlphY).rword A)) ((EActY).whiskerLeft_mem _ hι))

set_option maxHeartbeats 1000000 in
/-- **The step merge at the pair of the cell carries the reading of `strandSortG1` at the pins to its transport**
(Lemma 15.17). -/
theorem strandSort_mergeReadG :
    ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (BA × Fine.wordTy (YB) ((CBaseY) (CCY).U))
        (BA × Fine.wordTy (YB) ((CBaseY) (CCY).U)) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (Y.strandSortPinG A c)ᴴ.submatrix
          (fun r => ((pinEquiv Y).symm r.1.1, (r.1.2, r.2)))
          (fun c => (((pinEquiv Y).symm c.1.1, c.1.2), c.2))).submatrix
          (fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2))) (fun c => (c.1.1, ((c.1.2, c.2.1), c.2.2))) =
      (((CTY) (Y.strandSortG1 A c))ᴴ.submatrix
          ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
            (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))).symm.trans
              (cellAppendEquiv Y (CCY).U A)).symm))
          ((Equiv.refl _).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
            (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))).symm.trans
              (cellAppendEquiv Y A (CCY).U)).symm))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
        ((stepOne S.outer Y.O (cellPair₀ Y))ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (CCY).U) × BA)
          (Fine.wordTy (YB) ((CBaseY) (CCY).U) × BA) ℂ)) := by
  have h := stepOne_cellPair_read Y (Y.strandSortG1_actual A c)
  exact merge_read_reindex (stepOne S.outer Y.O (cellPair₀ Y))ᴴ (pinEquiv Y)
    ((Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))).symm.trans
      (cellAppendEquiv Y A (CCY).U))
    ((Equiv.cast (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))).symm.trans
      (cellAppendEquiv Y (CCY).U A))
    ((CRY) (Y.strandSortG1 A c))ᴴ ((CTY) (Y.strandSortG1 A c))ᴴ _ _ (conjTranspose_conjTranspose _).symm
    (conjTranspose_conjTranspose _).symm (Y.strandSortPinG A c) (by ext ⟨⟨t, u⟩, b⟩ ⟨t', b', u'⟩; rfl) _ rfl h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
